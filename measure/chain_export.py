"""Branch only (Lead, 2027-01-01): the export job of a check chain again, from a stored build pack, with a time series of memory and swap.
run: chain.export() in this process, with a sampler thread. BOS_MEASURE_RESERVE=false: the units without verifier.host_reserve, as on
main 63a3fdab. wait MINUTES: returns when `run` has ended or after MINUTES since its start; the workflow then uploads the series, so that a
lost machine leaves the last one. It changes no check and posts nothing."""
import json, os, shutil, sys, threading, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import chain, verifier as v
OUT, SNAP = ROOT / 'measure-out', ROOT / 'measure-snap'
SERIES, EXIT, START = OUT / 'series.tsv', OUT / 'exit', OUT / 'start'
COLUMNS = ['s', 'mem_available_mb', 'swap_used_mb', 'load1', 'psi_mem_full10', 'psi_io_full10', 'disk_free_mb', 'scratch_mb', 'unit', 'unit_mb', 'anon_mb',
           'file_mb', 'unit_swap_mb', 'top_process', 'top_rss_mb', 'top_swap_mb']


def read(path):
    try: return Path(path).read_text()
    except (OSError, ValueError): return ''


def fields(text, sep=None):
    return {line.split(sep)[0].rstrip(':'): line.split(sep)[1] for line in text.splitlines() if len(line.split(sep)) > 1}


def psi(name):
    for line in read(f'/proc/pressure/{name}').splitlines():
        if line.startswith('full'): return line.split()[1].split('=')[1]
    return '-'


def scratch_bytes():
    total = 0
    for base, _, files in os.walk(v.WORK / 'scratch'):
        for name in files:
            try: total += os.lstat(os.path.join(base, name)).st_size
            except OSError: pass
    return total


def sample(start):
    mem = {k: int(x) // 1024 for k, x in fields(read('/proc/meminfo')).items() if x.isdigit()}
    row = [round(time.monotonic() - start), mem.get('MemAvailable'), mem.get('SwapTotal', 0) - mem.get('SwapFree', 0), read('/proc/loadavg').split()[0],
           psi('memory'), psi('io'), shutil.disk_usage(v.WORK).free >> 20, scratch_bytes() >> 20]
    for name in ['export', 'audit', 'check']:
        group = Path(f'/sys/fs/cgroup/system.slice/bos-verifier-{name}.service')
        if not group.is_dir(): continue
        stat = fields(read(group / 'memory.stat'))
        mb = lambda x: int(x) >> 20 if str(x).strip().isdigit() else '-'
        top = ('-', 0, 0)
        for pid in read(group / 'cgroup.procs').split():
            status = fields(read(f'/proc/{pid}/status'))
            rss, swap = int(status.get('VmRSS', 0)) >> 10, int(status.get('VmSwap', 0)) >> 10
            if rss + swap > top[1] + top[2]: top = (status.get('Name', '?'), rss, swap)
        return row + [name, mb(read(group / 'memory.current')), mb(stat.get('anon', '')), mb(stat.get('file', '')), mb(read(group / 'memory.swap.current')), *top]
    return row + ['-'] * 8


def run():
    OUT.mkdir(); start = time.monotonic(); START.write_text(str(time.time()))
    if os.environ.get('BOS_MEASURE_RESERVE') == 'false':
        v.host_reserve = lambda kernel: False
    stop = threading.Event()

    def loop():
        with SERIES.open('w') as out:
            out.write('\t'.join(COLUMNS) + '\n')
            while not stop.wait(5):
                try: out.write('\t'.join(map(str, sample(start))) + '\n')
                except Exception as exc: out.write(f'# {type(exc).__name__}\n')
                out.flush()
    thread = threading.Thread(target=loop); thread.start()
    code = 1
    try:
        chain.export(); code = 0
    except Exception as exc:
        (OUT / 'error').write_text(str(exc)[:2000])
    finally:
        stop.set(); thread.join(); EXIT.write_text(str(code))


def wait(minutes):
    began = time.time()
    while not START.exists():
        if time.time() - began > 60: raise SystemExit('the measurement did not start')
        time.sleep(1)
    started = float(START.read_text())
    while not EXIT.exists() and time.time() < started + 60 * minutes: time.sleep(3)
    shutil.copytree(OUT, SNAP, dirs_exist_ok=True)
    print(f'{round(time.time() - started)} s, ended: {EXIT.exists()}')
    print('\n'.join(SERIES.read_text().splitlines()[:1] + SERIES.read_text().splitlines()[1:][::24][-40:]) if SERIES.exists() else 'no series', flush=True)
    if minutes >= LAST and not EXIT.exists(): raise SystemExit('the export did not end')


LAST = 180
if __name__ == '__main__':
    run() if sys.argv[1] == 'run' else wait(int(sys.argv[2]))
