"""Receipt admission policy, separate from process or workflow completion."""
import re

from statement_form import UNREDUCED

AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def compile_diagnostics(output):
    return re.findall(r"^error: ((?!(?:VerifierChallenge|VerifierAudit)\.lean:)[A-Za-z_][A-Za-z0-9_]*(?:/[A-Za-z_][A-Za-z0-9_]*)*\.lean:\d+:\d+: (?:Type mismatch|Application type mismatch|unsolved goals|Unknown identifier|Unknown constant|unknown identifier|unknown constant|unexpected token|unexpected end of input|Tactic|tactic|failed to synthesize|failed to compile definition|Invalid field)[^\n]*)", output, re.M)


NANODA_NO_SECOND_REPLAY = 'BOS nanoda unit: no second Lean kernel replay (the Lean unit runs it)'


def kernel_outcome(kernel, code, output, systemd_result='', guard_stop=None):
    required = ['Lean default kernel accepts the solution', 'Your solution is okay!']
    if kernel == 'nanoda':
        required += ['nanoda kernel accepts the solution']
        # Task bf4c5245 (patches/comparator-3927ad3-nanoda.patch, anthropic-tools.json): that Comparator runs no second
        # Lean replay in the nanoda unit and prints NANODA_NO_SECOND_REPLAY instead. The Lean unit still needs the Lean
        # line above (its config has enable_nanoda false, so its Comparator always replays).
        if NANODA_NO_SECOND_REPLAY.lower() in output.lower():
            required.remove('Lean default kernel accepts the solution')
    if kernel in ['challenge', 'export']:
        # A chain's export units (chain.py): Comparator built and exported the challenge, or the solution; it ran no
        # comparison and no kernel. Their failures read like those of the Lean check.
        required = ['BOS export: wrote ' + ('challenge' if kernel == 'challenge' else 'solution')]
    if code == 0 and all(line.lower() in output.lower() for line in required):
        return {'status': 'passed', 'reason': 'comparator_acceptance'}
    # Resource evidence comes from the host service manager, never proof output.
    if guard_stop:
        return {'status': 'incomplete', 'reason': 'disk_limit'}
    if systemd_result in ['oom-kill', 'timeout']:
        return {'status': 'incomplete', 'reason': 'out_of_memory' if systemd_result == 'oom-kill' else 'timeout'}
    # A nonzero Lean build with a located elaboration/parser diagnostic is a
    # source failure. Host resource evidence above always takes precedence.
    diagnostics = compile_diagnostics(output)
    if kernel in ['lean', 'challenge', 'export'] and code != 0 and 'error: build failed' in output and diagnostics:
        return {'status': 'rejected', 'reason': 'lean_compile_error',
                'diagnostic': diagnostics[0][:500]}
    if kernel == 'nanoda' and code != 0 and 'Nanoda kernel rejected the solution' in output and 'assertion failed: self.def_eq(u, v)' in output:
        return {'status': 'rejected', 'reason': 'nanoda_type_equality_rejection'}
    if kernel == 'lean' and code != 0 and 'Lean default kernel rejects the solution' in output:
        return {'status': 'rejected', 'reason': 'lean_kernel_rejection'}
    # Comparator refuses a solution whose theorem states something else than the trusted challenge, for example
    # 37615398/10000000 against the reduced 18807699/5000000 the challenge states (issue #61, 2026-10-24). The status
    # stays pending_review as before; the reason only lets the result comment say why.
    mismatch = re.search(r"^uncaught exception: Challenge and solution theorem statement do not match: '([A-Za-z_][A-Za-z0-9_.]{0,99})'$", output, re.M)
    if kernel == 'lean' and code != 0 and mismatch:
        return {'status': 'pending_review', 'reason': 'statement_mismatch', 'theorem': mismatch.group(1)}
    # The same compare step refuses a definition that the theorem uses when it differs from the challenge's (Lead,
    # 2026-11-02: Snaky test run 41544953483 moved one cell of OAI.SnakyPrototype.snaky in the statement copy).
    changed = re.search(r"^uncaught exception: Const does not match between challenge and target '([A-Za-z_][A-Za-z0-9_.]{0,99})'$", output, re.M)
    if kernel == 'lean' and code != 0 and changed:
        return {'status': 'pending_review', 'reason': 'statement_mismatch', 'theorem': changed.group(1), 'mismatch': 'definition'}
    return {'status': 'pending_review', 'reason': 'ambiguous_failure' if code else 'missing_acceptance'}



# The units of the in-core check (verifier.verify_incore, docs/execution.md, In-core check), in their run order.
INCORE_UNITS = ['incore-challenge', 'incore-solution', 'compare', 'lean']


def incore_outcome(units, texts, exports_unchanged):
    """The outcome of the in-core check from its units' records (in run order) and logs. It passes only when all four
    units ran, in order, each with exit 0 and systemd result success, and both exports kept their sha256 from the
    export units to the end (exports_unchanged). A unit that is missing or failed fails the whole check: never a skip.
    Only the compare unit's log (bos-compare: no submission code runs in that unit) can give statement_mismatch or
    illegal_axiom (naming the axiom), and only
    the solution export unit's log a compile error. A failed Lean kernel unit stays pending_review: a leanchecker crash
    must not read as a final rejection."""
    names = [u.get('unit') for u in units]
    for u in units:
        if u.get('guard_stop'):
            return {'status': 'incomplete', 'reason': 'disk_limit'}
        if u.get('systemd_result') in ['oom-kill', 'timeout']:
            return {'status': 'incomplete', 'reason': 'out_of_memory' if u['systemd_result'] == 'oom-kill' else 'timeout'}
    if not exports_unchanged:
        return {'status': 'pending_review', 'reason': 'export_changed'}
    if (names == INCORE_UNITS and all(u.get('exit_code') == 0 and u.get('systemd_result') == 'success' for u in units)):
        return {'status': 'passed', 'reason': 'incore_acceptance'}
    failed = next((u for u in units if u.get('exit_code') != 0 or u.get('systemd_result') != 'success'), None)
    if failed is None:
        return {'status': 'pending_review', 'reason': 'missing_unit'}
    text = texts.get(failed.get('unit'), '')
    if failed.get('unit') == 'incore-solution' and 'error: build failed' in text:
        diagnostics = compile_diagnostics(text)
        if diagnostics:
            return {'status': 'rejected', 'reason': 'lean_compile_error', 'diagnostic': diagnostics[0][:500]}
    if failed.get('unit') == 'compare':
        mismatch = re.search(r"^error: Challenge and solution theorem statement do not match: '([A-Za-z_][A-Za-z0-9_.]{0,99})'$", text, re.M)
        if mismatch:
            return {'status': 'pending_review', 'reason': 'statement_mismatch', 'theorem': mismatch.group(1)}
        changed = re.search(r"^error: Const does not match between challenge and target '([A-Za-z_][A-Za-z0-9_.]{0,99})'$", text, re.M)
        if changed:
            return {'status': 'pending_review', 'reason': 'statement_mismatch', 'theorem': changed.group(1), 'mismatch': 'definition'}
        # Lead, 2026-12-20: upstream's axiom check is a definite result, not an ambiguous one. Same status class as the
        # standalone path (pending_review); the axiom audit then decides the final result, as before.
        axiom = re.search(r"^error: Illegal axiom detected: '([A-Za-z_][A-Za-z0-9_.]{0,99})'$", text, re.M)
        if axiom:
            return {'status': 'pending_review', 'reason': 'illegal_axiom', 'axiom': axiom.group(1)}
    return {'status': 'pending_review', 'reason': 'ambiguous_failure'}

def admission(receipt, names):
    audit = receipt.get('axiom_audit', {})
    reported = audit.get('reported_axioms', {})
    if audit.get('status') != 'passed' or set(reported) != set(names):
        return 'not_verified', 'axiom_audit_incomplete'
    if any(not isinstance(items, list) or any(not isinstance(x, str) or x not in AXIOMS for x in items) for items in reported.values()):
        return 'blocked', 'unpermitted_axiom'
    theorems = receipt.get('theorems', {})
    if set(theorems) != set(names) or any(theorems[n].get('reported_axioms') != reported[n] for n in names):
        return 'not_verified', 'theorem_axiom_mismatch'
    if receipt.get('kernels', {}).get('lean', {}).get('status') != 'passed':
        return 'not_verified', 'lean_not_passed'
    if any(receipt.get('theorems', {}).get(n, {}).get('lean_kernel') != 'passed' for n in names):
        return 'not_verified', 'theorem_lean_not_passed'
    nanoda = receipt.get('kernels', {}).get('nanoda', {})
    if nanoda.get('status') == 'rejected' or any(theorems[n].get('nanoda_kernel') == 'rejected' for n in names):
        return 'blocked', 'nanoda_rejected'
    if any(theorems[n].get('nanoda_kernel') != nanoda.get('status') for n in names):
        return 'pending_review', 'nanoda_theorem_mismatch'
    if receipt.get('verification_stage') == 'lean' and nanoda.get('status') == 'pending' and nanoda.get('reason') == 'advisory_queued':
        return 'passed', 'lean_and_axiom_passed_nanoda_pending'
    if nanoda.get('status') == 'passed':
        return 'passed', 'lean_and_axiom_passed'
    # not_run_chain: a chain (runner github-chain) runs no nanoda pass (chain.py); the Lead's design keeps nanoda advisory.
    # not_run_profile: a profile with "nanoda": false runs none either (verifier.NANODA_OFF, task 8a7e3fa9).
    if nanoda.get('status') == 'incomplete' and nanoda.get('reason') in ['out_of_memory', 'timeout', 'disk_limit', 'total_deadline', 'not_run_chain', 'not_run_profile']:
        return 'passed', 'lean_and_axiom_passed_nanoda_incomplete'
    return 'pending_review', 'nanoda_ambiguous'


def written_form(receipt):
    """How the theorem must write the bound, with the two numbers of this submission when its bound is one plain fraction."""
    request = receipt.get('request') if isinstance(receipt.get('request'), dict) else {}
    submission = request.get('direct_submission') if isinstance(request.get('direct_submission'), dict) else {}
    plain = re.fullmatch(r'([0-9]{1,60})/([0-9]{1,60})', str(submission.get('bound', '')))
    return ('write each fraction of the bound in the theorem with the same reduced numbers as in this submission'
            + (f' (here `{plain[1]} / {plain[2]}`)' if plain else '') + ', not with a multiple of them, a power or a decimal.')


def compile_error_comment(receipt):
    lean = receipt.get('kernels', {}).get('lean', {})
    if lean.get('reason') == 'statement_mismatch':
        # The name was matched by kernel_outcome's pattern; check it again, as the receipt is read back from disk.
        name = str(lean.get('theorem', ''))
        name = name if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]{0,99}', name) else 'the theorem'
        if lean.get('mismatch') == 'definition':
            return (f"\n\nA definition that the theorem statement uses does not match the challenge: `{name}`. Copy the"
                    ' statement file of the challenge byte for byte, and do not change its definitions.')
        # Contingency tables (verifier #371): the target names the exponent too (Bound p A; a bare A means p = 17).
        exponent = (' For contingency-tables, the theorem is `Bound p A` with the exponent of this submission (17 when the'
                    ' bound is a bare A).') if (receipt.get('profile') or {}).get('challenge_file', '').endswith(
                        'other-contingency-tables/Statement.lean') else ''
        return (f"\n\nThe proof's theorem statement does not match the challenge: `{name}`. The statements are compared as"
                ' written: ' + written_form(receipt) + exponent)
    if lean.get('status') != 'rejected' or lean.get('reason') != 'lean_compile_error':
        return ''
    # A diagnostic is untrusted text: one bounded line in a code span, so GitHub renders no mention, link or markup in it.
    # The fence is longer than any backtick run in the text, so the text cannot close it (verifier#225: entities such as
    # &#96; read badly in the raw comment text).
    text = ' '.join(str(lean.get('diagnostic', 'Lean compilation failed')).split())[:500]
    # Defense in depth (Lead, 2026-11-26): the bot never pings anyone, even if the span fails. An entity shows as
    # written inside a code span, so @ becomes the full-width sign.
    text = text.replace('@', '\uff20')
    fence = '`' * (max((len(run) for run in re.findall(r'`+', text)), default=0) + 1)
    return f'\n\nCompile error:\n\n> {fence} {text} {fence}'


# Prepare errors that come from the submission itself (scripts/verifier.py): the same source fails the same way
# on every run, so its issue closes and the author opens a new one (verifier#89, 2026-10-30: a zip-only
# repository was left open as setup_failed with no reason). Any other setup failure can be temporary: it stays open.
SETUP_ERRORS = {
    UNREDUCED: 'the theorem `Race.bound` has the right value of the bound, but in another form. The statements are compared as written, so no build started',
    'solution module is missing': 'the submission has no Submission.lean at the root of its source. The verifier reads Lean files only, not an archive',
    'unclosed block comment in source': 'a Lean file of the submission has a block comment that is not closed',
    'cyclic submission imports': 'the Lean files of the submission import each other in a cycle',
    'unsupported import header': 'a Lean file of the submission has an import header that the verifier does not accept',
    'submission imports a reserved verifier module': 'the submission imports a module name that the verifier reserves (VerifierChallenge or VerifierAudit)',
    'build order has an unmet local dependency': 'a Lean file of the submission imports a submission module that is not in it',
    'only regular Lean source files with ordinary module names are admitted': 'a Lean file of the submission is not a regular file or has no ordinary module name',
    'individual Lean source exceeds 20 MB': 'a Lean file of the submission is larger than 20 MB',
    'Lean source input exceeds 160 MB': 'the Lean source of the submission is larger than 160 MB in total',
}

KERNEL_REASONS = {
    'lean_compile_error': 'Lean did not compile the proof',
    'lean_kernel_rejection': "Lean's kernel rejected the proof",
    'statement_mismatch': "the proof's theorem statement does not match the challenge",
    'out_of_memory': 'the Lean check ran out of memory',
    'timeout': 'the Lean check ran out of time',
    'disk_limit': 'the Lean check reached its disk limit',
    'build_chain_cap': 'the Lean build did not finish within the job and hour limits of the check chain',
    'build_swap_deadline': 'the Lean build ran out of memory with one Lake worker, and its one more try with swap reached the time limit of the job',
    'check_chain_cap': 'the kernel check did not finish within the job and hour limits of the check chain',
    'chain_coverage': 'the segments of the kernel check do not cover the proof once, in order',
    'no_segment_record': 'the kernel check of the check chain did not start. This is a verifier problem; a maintainer looks at it',
}

VERDICT_REASONS = {
    'statement_or_request_mismatch': 'the receipt does not match the request or the trusted statement',
    'axiom_audit_incomplete': 'the axiom audit did not complete',
    'theorem_axiom_mismatch': 'the axiom audit does not match the theorems',
}


def deterministic_setup_failure(receipt):
    return receipt.get('status') == 'setup_failed' and receipt.get('error') in SETUP_ERRORS


# A check chain whose job has no outputs (chain.lost_job): said in place of its reason code, which stays chain_coverage.
LOST_JOB = ('a GitHub machine stopped during our check, so there is no verdict. This is a problem on our side, not in the proof. '
            'The issue stays open, and a maintainer starts the check again')


def reason_line(receipt, reason):
    """One line that says why a result is Not verified, from fixed text only: a receipt can hold untrusted text."""
    if receipt.get('status') == 'setup_failed':
        text = SETUP_ERRORS.get(receipt.get('error'), 'the verifier setup failed before the proof check. This can be a temporary problem; a maintainer looks at it')
    elif receipt.get('status') == 'timeout':
        text = 'the proof check ran out of time'
    elif chain_receipt(receipt) and _dict(_dict(receipt.get('kernels')).get('lean')).get('lost_job'):
        text = LOST_JOB
    else:
        text = KERNEL_REASONS.get(receipt.get('kernels', {}).get('lean', {}).get('reason')) or VERDICT_REASONS.get(reason)
        if text is None:
            code = reason if isinstance(reason, str) and re.fullmatch(r'[a-z_]{1,60}', reason) else 'unknown'
            text = f'verifier code {code}'
    line = f'Reason: {text}.'
    if receipt.get('status') == 'setup_failed' and receipt.get('error') == UNREDUCED:
        form = written_form(receipt)
        line += ' ' + form[0].upper() + form[1:]
    return line


# The receipts that end WITHOUT a verdict on the proof (no_verdict): the rule of the site importer (data/direct_import.py of the site
# repository: setup_failed, timed_out, chain_stopped, which give its decisions 'setup', 'timeout' and 'chain'), copied here because the
# verifier cannot import the site. A requeue (queue_lease.py requeue, task 8b170a8c) is allowed only for these receipts. Keep both copies
# equal: the tests pin this one on real receipts (tests/fixtures/receipts), and the site's own tests pin the importer's on its fixtures.
CHAIN_CAP_REASONS = ('build_chain_cap', 'check_chain_cap')
CHAIN_FAULT_REASONS = ('chain_coverage', 'no_segment_record', 'no_segment_receipt', 'export_not_run')


def _dict(value):
    return value if isinstance(value, dict) else {}


def chain_receipt(receipt):
    return _dict(receipt.get('profile')).get('runner') == 'github-chain'


def proof_verdict(receipt):
    """A kernel rejected the proof, or the audit reported a forbidden axiom: a verdict, never a time or chain stop."""
    kernels = _dict(receipt.get('kernels'))
    reported = _dict(_dict(receipt.get('axiom_audit')).get('reported_axioms'))
    theorems = _dict(receipt.get('theorems'))
    rejected = (_dict(kernels.get('lean')).get('status') == 'rejected' or _dict(kernels.get('nanoda')).get('status') == 'rejected'
                or any(isinstance(t, dict) and 'rejected' in (t.get('lean_kernel'), t.get('nanoda_kernel')) for t in theorems.values()))
    forbidden = any(not isinstance(axioms, list) or any(not isinstance(a, str) or a not in AXIOMS for a in axioms) for axioms in reported.values())
    return rejected or forbidden


def chain_lean_stop(receipt, reasons):
    lean = _dict(_dict(receipt.get('kernels')).get('lean'))
    audit = _dict(receipt.get('axiom_audit'))
    return (chain_receipt(receipt) and lean.get('status') == 'incomplete' and lean.get('reason') in reasons
            and audit.get('status', 'not_started') in ('passed', 'not_started'))


def chain_stopped(receipt):
    """A check chain stopped for a verifier problem before a verdict."""
    return chain_lean_stop(receipt, CHAIN_FAULT_REASONS) and not proof_verdict(receipt)


def timed_out(receipt):
    """The verifier stopped the check for time: the receipt status is 'timeout' (the total deadline), or the Lean kernel is incomplete
    with the reason 'timeout'; after Lean passed, when the audit stopped for time; in a check chain, a cap reason or an audit stop."""
    kernels = _dict(receipt.get('kernels'))
    lean = _dict(kernels.get('lean'))
    audit = _dict(receipt.get('axiom_audit'))
    if lean.get('status') == 'passed':
        stopped = ((audit.get('status') == 'not_completed_or_rejected' and audit.get('systemd_result') == 'timeout' and not audit.get('guard_stop'))
                   or (audit.get('status') == 'not_started' and receipt.get('status') == 'timeout'))
    else:
        stopped = receipt.get('status') == 'timeout' or (lean.get('status') == 'incomplete' and lean.get('reason') == 'timeout')
        if chain_receipt(receipt) and lean.get('status') == 'incomplete' and lean.get('reason') in CHAIN_CAP_REASONS:
            stopped = chain_lean_stop(receipt, CHAIN_CAP_REASONS)
        export = _dict(receipt.get('chain_export'))
        if chain_receipt(receipt) and lean.get('status') == 'not_started' and export.get('status') == 'passed':
            stopped = ((audit.get('status') == 'not_completed_or_rejected' and audit.get('systemd_result') == 'timeout'
                        and not audit.get('guard_stop')) or audit.get('status') == 'not_started')
    return stopped and not proof_verdict(receipt)


# The check used all the memory or disk that it can have. It is not a verdict on the proof, but the limits are fixed, so the result is final for
# this version: no requeue (no_verdict is None), no row on the site, and the issue closes (submissions.report; task c510dd88).
RESOURCE_REASONS = ('out_of_memory', 'disk_limit', 'build_swap_deadline')


def resource_stop(receipt):
    lean = _dict(_dict(receipt.get('kernels')).get('lean'))
    return (lean.get('status') == 'incomplete' and lean.get('reason') in RESOURCE_REASONS
            and no_verdict(receipt) is None and not proof_verdict(receipt))


def setup_failed(receipt):
    """The verifier failed before any proof check, and not for a fault of the submission (SETUP_ERRORS): our failure, not a verdict."""
    kernels = _dict(receipt.get('kernels'))
    return (receipt.get('status') == 'setup_failed' and receipt.get('error') not in SETUP_ERRORS
            and _dict(kernels.get('lean')).get('status', 'not_started') == 'not_started'
            and _dict(receipt.get('axiom_audit')).get('status', 'not_started') == 'not_started'
            and _dict(kernels.get('nanoda')).get('status', 'not_started') in ('not_started', 'pending'))


# nanoda stack (verifier#226, Lead 2026-11-26): nanoda runs each checking worker with stack_size_bytes from its config (32 MiB
# by default; nanoda_lib src/tc.rs check_all_declars), so RUST_MIN_STACK and ulimit -s do not change it. On #226 the Lean
# kernel and the axiom audit passed, and nanoda aborted after "thread 'thread_1' has overflowed its stack" (exit 134). The
# verifier starts every nanoda check at the first size and, after a stack overflow, again with the next one. A stack is
# virtual memory: only the pages a deep term touches count against the unit's memory cap.
NANODA_STACK_MIB = (256, 1024, 4096)


def nanoda_stack_overflow(systemd_result, text):
    """True when a nanoda attempt ended with Rust's stack-overflow abort. The text is the attempt's log, which also holds proof
    output: a forged line only starts one more attempt with a larger stack (or allows one requeue), never a result
    (kernel_outcome reads no such line)."""
    return (systemd_result == 'exit-code' and re.search(r"^thread '[^'\n]*' \(\d+\) has overflowed its stack$", text, re.M) is not None
            and re.search(r'^uncaught exception: (?:nanoda|Child) exited with 134$', text, re.M) is not None)



def incore_nanoda_stack_overflow(systemd_result, text):
    """The in-core nanoda unit (verifier.verify_incore_nanoda) runs nanoda_bin itself, with no Comparator around it: Rust's
    stack-overflow line alone, on a failed unit, starts one more attempt with a larger stack. No submission code runs in
    that unit; a forged line could only start one more attempt, never give a result."""
    return (systemd_result in ['exit-code', 'signal', 'core-dump']
            and re.search(r"^thread '[^'\n]*' \(\d+\) has overflowed its stack$", text, re.M) is not None)


def incore_nanoda_outcome(code, systemd_result, guard_stop, text, export_unchanged):
    """The outcome of the in-core nanoda unit (advisory, as before): exit 0 is acceptance; nanoda's own type-equality
    assertion is a rejection, as kernel_outcome reads it from Comparator's log; resources give incomplete."""
    if guard_stop:
        return {'status': 'incomplete', 'reason': 'disk_limit'}
    if systemd_result in ['oom-kill', 'timeout']:
        return {'status': 'incomplete', 'reason': 'out_of_memory' if systemd_result == 'oom-kill' else 'timeout'}
    if not export_unchanged:
        return {'status': 'pending_review', 'reason': 'export_changed'}
    if code == 0 and systemd_result == 'success':
        return {'status': 'passed', 'reason': 'nanoda_acceptance'}
    if code != 0 and 'assertion failed: self.def_eq(u, v)' in text:
        return {'status': 'rejected', 'reason': 'nanoda_type_equality_rejection'}
    return {'status': 'pending_review', 'reason': 'ambiguous_failure'}


def nanoda_note(receipt):
    """One line for the result comment and the run summary when nanoda got no further try because its memory was full
    (verifier.nanoda_memory_full), from fixed text only; else ''."""
    nanoda = _dict(_dict(_dict(receipt).get('kernels')).get('nanoda'))
    if nanoda.get('status') == 'incomplete' and nanoda.get('no_retry') == 'memory_full':
        return ('nanoda, our second proof checker, gave no result: it filled the memory of our machine and still needed more, so we did not '
                'try again. This check is extra and does not change the result above.')
    return ''


def nanoda_stack_candidate(receipt):
    """True when a final receipt is held only by its advisory nanoda check, which failed with no rejection on a stack smaller than
    the largest (a run before verifier#226 had nanoda's own 32 MiB): Lean kernel and axiom audit passed, nanoda pending_review
    ambiguous_failure after a plain exit. queue_lease.requeue then reads the nanoda log for the overflow itself."""
    if not isinstance(receipt, dict) or receipt.get('verification_stage') != 'final':
        return False
    kernels = receipt.get('kernels') if isinstance(receipt.get('kernels'), dict) else {}
    lean, nanoda = kernels.get('lean'), kernels.get('nanoda')
    audit = receipt.get('axiom_audit')
    if not (isinstance(lean, dict) and isinstance(nanoda, dict) and isinstance(audit, dict)):
        return False
    attempts = nanoda.get('attempts')
    last = attempts[-1] if isinstance(attempts, list) and attempts and isinstance(attempts[-1], dict) else {}
    return (lean.get('status') == 'passed' and audit.get('status') == 'passed' and receipt.get('status') == 'pending_review'
            and receipt.get('status_reason') == 'nanoda_ambiguous' and nanoda.get('status') == 'pending_review'
            and nanoda.get('reason') == 'ambiguous_failure' and nanoda.get('systemd_result') == 'exit-code'
            and last.get('nanoda_stack_mib', 32) in [32, *NANODA_STACK_MIB[:-1]])


def no_verdict(receipt):
    """'setup', 'timeout' or 'chain' when the receipt ends without a verdict on the proof (the importer's decisions of the same names, in
    its order), else None. A passed, rejected or otherwise decided receipt is never one."""
    if not isinstance(receipt, dict):
        return None
    if setup_failed(receipt):
        return 'setup'
    if timed_out(receipt):
        return 'timeout'
    if chain_stopped(receipt):
        return 'chain'
    return None
