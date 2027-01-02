"""The check chains have their own queue lease (task 3b9a57cf): a chain of 10 to 30 hours does not hold the other submissions."""
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'scripts'), str(ROOT / 'tests')]
import derivation
import queue_lease as q
import submissions as s
from test_queue_security import FakeGitHub, receipt_fixture

PIN = json.loads((ROOT / 'profiles/pinned.json').read_text())[0]


def issue(number, problem='dft', bound='1/1000', repo=None, commit='a' * 40, labels=()):
    body = '\n\n'.join(f'### {k}\n\n{v}' for k, v in [('Problem', problem), ('Repository URL', repo or f'https://github.com/a/p{number}'),
                                                      ('Commit SHA', commit), ('Bound', bound)])
    return {'number': number, 'state': 'open', 'title': '[Lean submission] test', 'body': body, 'user': {'login': f'author{number}'},
            'labels': [{'name': name} for name in labels], 'created_at': '2027-01-01T12:00:00Z', 'updated_at': '2027-01-01T12:00:00Z'}


SHORT = issue(1)
CHAIN = issue(2, 'catalan', '1000')
CHAIN_2 = issue(3, 'catalan', '900')


class GitHub(FakeGitHub):
    """Both lease refs, their runs and a list of open issues. Run 444 holds the main lease, run 445 the chain lease."""
    def __init__(self, issues, main='completed', chain='completed'):
        super().__init__(SHORT, record=False)
        self.issues = issues
        self.trees['t1'] = {'queue.json': '{}\n'}
        self.commits['c1'] = {'message': json.dumps({'schema_version': 1, 'page': 1, 'offset': 0, 'run_id': '445', 'run_attempt': '1'}), 'tree': 't1'}
        self.refs[q.CHAIN_REF], self.n = 'c1', 1
        self.runs['444']['status'] = main
        self.runs['445'] = {'status': chain, 'head_sha': 'd' * 40}
        self.posts = []

    def api(self, path, data=None, method=None):
        if path.startswith('issues?'):
            return self.issues
        if re.fullmatch(r'issues/\d+/comments.*', path):
            if data is not None:
                self.posts.append(path)
                return {'id': 1}
            return []
        return super().api(path, data, method)

    def records(self, ref):
        return {p for p in self.trees[self.commits[self.refs[ref]]['tree']] if p.startswith('admitted/')}

    def owner(self, ref):
        return json.loads(self.commits[self.refs[ref]]['message'])['run_id']


def path_of(item):
    return q.admission_path(q.admission_key(s.issue_request(item, s.issue_input(item))))


class ScanTests(unittest.TestCase):
    def scan(self, github, queue, run='999', qualifies=True):
        """One real select pass. Returns the matrix entries."""
        github.runs[run] = {'status': 'in_progress', 'head_sha': 'a' * 40}
        with tempfile.TemporaryDirectory() as tmp:
            old = Path.cwd(); os.chdir(tmp)
            try:
                with patch.dict(os.environ, GITHUB_OUTPUT=str(Path(tmp) / 'output'), GITHUB_RUN_ID=run, GITHUB_RUN_ATTEMPT='1', BOS_QUEUE=queue), \
                        patch.object(s, 'api', side_effect=github.api), patch.object(s, 'acknowledge') as ack, patch.object(s, 'release') as release, \
                        patch.object(s, 'current_record', return_value={'any_lean_verified_at_bound': False}), \
                        patch.object(s, 'qualifies_for_run', return_value=qualifies), patch.object(s, 'close_claimed') as self.closed, \
                        patch.object(derivation.Reader, 'get', side_effect=derivation.NotComputed('offline')):
                    s.select()
                self.assertEqual((ack.called, release.called), (queue == 'main',) * 2)
                lines = [l for l in Path('output').read_text().splitlines() if l.startswith('matrix=')]
                entries = json.loads(lines[-1][7:])['include']
                self.assertEqual(sorted(p.stem for p in Path('requests').glob('*.json')), sorted(str(e['issue_number']) for e in entries))
                return entries
            finally:
                os.chdir(old)

    def test_a_short_run_starts_while_a_chain_runs(self):
        github = GitHub([SHORT, CHAIN], chain='in_progress')
        self.assertEqual(self.scan(github, 'main'), [{'issue_number': 1, 'login': 'author1', 'route': 'issue', 'split': True}])
        self.assertEqual((github.owner(q.REF), github.owner(q.CHAIN_REF)), ('999', '445'))
        # The waiting chain has no reservation, no comment and no close: the chain scan takes it when the lease is free.
        self.assertEqual((github.records(q.REF), github.records(q.CHAIN_REF)), ({path_of(SHORT)}, set()))
        self.assertFalse([p for p in github.posts if p.startswith('issues/2/')])
        self.closed.assert_not_called()
        self.assertEqual(self.scan(github, 'chain', run='1000'), [])
        self.assertEqual(github.owner(q.CHAIN_REF), '445')

    def test_a_chain_starts_while_the_main_lease_is_held(self):
        github = GitHub([SHORT, CHAIN], main='in_progress')
        self.assertEqual(self.scan(github, 'chain'), [{'issue_number': 2, 'login': 'author2', 'route': 'issue', 'chain': True}])
        self.assertEqual((github.owner(q.REF), github.owner(q.CHAIN_REF)), ('444', '999'))
        self.assertEqual((github.records(q.REF), github.records(q.CHAIN_REF)), (set(), {path_of(CHAIN)}))

    def test_one_chain_at_a_time_and_the_next_one_follows(self):
        github = GitHub([CHAIN, CHAIN_2])
        self.assertEqual([e['issue_number'] for e in self.scan(github, 'chain')], [2])
        self.assertEqual(self.scan(github, 'chain', run='1000'), [])  # Run 999 is still in progress.
        github.runs['999']['status'] = 'completed'
        self.assertEqual([e['issue_number'] for e in self.scan(github, 'chain', run='1001')], [3])
        github.runs['1001']['status'] = 'completed'
        # Two more cursor cycles: nothing runs again.
        for run in ['1002', '1003']:
            self.assertEqual(self.scan(github, 'chain', run=run), [])
            github.runs[run]['status'] = 'completed'

    def test_the_first_chain_scan_makes_the_ref(self):
        github = GitHub([CHAIN])
        del github.refs[q.CHAIN_REF]
        self.assertEqual(self.scan(github, 'main'), [])
        self.assertNotIn(q.CHAIN_REF, github.refs)
        self.assertEqual([e['issue_number'] for e in self.scan(github, 'chain')], [2])
        self.assertEqual(github.owner(q.CHAIN_REF), '999')

    def test_a_record_in_the_other_lease_stops_a_second_run(self):
        # A profile or a pin moved the source between the leases, or queue-hold.py put the record into the main tree.
        for queue, item, ref in [('chain', CHAIN, 't0'), ('main', SHORT, 't1')]:
            with self.subTest(queue):
                github = GitHub([item])
                key = q.admission_key(s.issue_request(item, s.issue_input(item)))
                github.trees[ref][q.admission_path(key)] = s.canonical({'schema_version': 1, 'key': key, 'run_id': '555', 'run_attempt': '1'}) + '\n'
                self.assertEqual(self.scan(github, queue), [])

    def test_a_claimed_only_chain_issue_is_answered_by_the_main_scan(self):
        github = GitHub([CHAIN], chain='in_progress')
        self.assertEqual(self.scan(github, 'main', qualifies=False), [])
        self.assertEqual(self.closed.call_args[0][0], 2)
        github = GitHub([CHAIN])
        self.assertEqual(self.scan(github, 'chain', qualifies=False), [])
        self.closed.assert_not_called()
        self.assertEqual(github.posts, [])

    def test_the_main_scan_leaves_a_running_chain_alone_when_the_board_moves(self):
        # A better proof of the same board became Lean Verified in the main lane while the chain runs: no close and no comment.
        github = GitHub([CHAIN])
        self.assertEqual([e['issue_number'] for e in self.scan(github, 'chain')], [2])
        github.posts.clear()
        self.assertEqual(self.scan(github, 'main', run='1000', qualifies=False), [])
        self.closed.assert_not_called()
        self.assertEqual(github.posts, [])

    def test_the_chain_scan_takes_no_pull_request_test_issue_or_other_runner(self):
        pull = dict(issue(7, 'catalan', '1000'), pull_request={})
        bad = issue(8, 'catalan', 'no number')
        github = GitHub([pull, bad, issue(9, 'catalan', '1000', labels=['test']), SHORT])
        self.assertEqual(self.scan(github, 'chain'), [])
        self.assertEqual(github.posts, [])

    def test_a_pinned_source_is_a_chain_and_its_board_is_not(self):
        pinned = issue(4, PIN['problem'], '71/25', PIN['repo_url'], PIN['commit'])
        other = issue(5, PIN['problem'], '71/25')
        self.assertTrue(s.chain_issue(pinned))
        self.assertFalse(s.chain_issue(other))
        github = GitHub([pinned, other])
        self.assertEqual([e['issue_number'] for e in self.scan(github, 'main')], [5])
        self.assertEqual([e['issue_number'] for e in self.scan(github, 'chain', run='1000')], [4])

    def test_an_unknown_queue_name_is_refused(self):
        with self.assertRaisesRegex(ValueError, 'BOS_QUEUE'):
            self.scan(GitHub([SHORT]), 'chains')


class PausedTests(unittest.TestCase):
    """submissions.PAUSED (Lead, 2027-01-01): a board that waits for an update of the Lean tools. Only a pinned source of it runs."""
    def setUp(self):
        p = patch.object(s, 'PAUSED', {'dft', 'catalan', PIN['problem']}); p.start(); self.addCleanup(p.stop)

    def test_no_scan_takes_an_issue_of_a_paused_board_but_its_pin_runs(self):
        other = issue(7, 'subset-sum', '2/5')
        pinned = issue(8, PIN['problem'], '5/2', PIN['repo_url'], PIN['commit'])
        moved = issue(9, PIN['problem'], '5/2', PIN['repo_url'], 'b' * 40)
        for queue, expected in [('main', [7]), ('chain', [8])]:
            github = GitHub([SHORT, CHAIN, moved, other, pinned])
            found = ScanTests().scan(github, queue)
            self.assertEqual([entry['issue_number'] for entry in found], expected, queue)
            self.assertEqual({p.split('/')[1] for p in github.posts}, {str(n) for n in expected})
        # Also a submission that does not beat the board: it waits too, and nobody closes it.
        github = GitHub([SHORT])
        self.assertEqual(ScanTests().scan(github, 'main', qualifies=False), [])
        self.assertEqual(github.posts, [])

    def test_the_reply_says_that_the_check_waits_for_the_tools(self):
        for item, text in [(SHORT, 'waits for an update of our Lean tools'), (issue(7, 'subset-sum', '2/5'), 'every 30 minutes')]:
            posts = []
            def api(path, data=None, method=None):
                if data is not None:
                    posts.append(data); return {'id': 1}
                return [item] if path.startswith('issues?') else []
            with patch.object(s, 'api', side_effect=api):
                s.acknowledge()
            self.assertEqual(len(posts), 1)
            self.assertIn(text, posts[0]['body'])


class OwnerTests(unittest.TestCase):
    def test_each_request_checks_its_own_lease(self):
        request = lambda item: s.issue_request(item, s.issue_input(item))
        self.assertEqual(q.lease_ref(request(SHORT)), q.REF)
        self.assertEqual(q.lease_ref(request(CHAIN)), q.CHAIN_REF)
        # A request cannot name its lease: lease_kind counts only for a fixed maintainer smoke.
        self.assertEqual(q.lease_ref({**request(SHORT), 'lease_kind': 'smoke'}), q.REF)
        self.assertEqual(q.lease_ref({**request(SHORT), 'lease_kind': 'chain'}), q.REF)
        with patch('smoke.active', return_value=True):
            self.assertEqual(q.lease_ref({**request(CHAIN), 'lease_kind': 'smoke'}), q.SMOKE_REF)

    def test_preflight_refuses_a_chain_run_that_owns_only_the_main_lease(self):
        request = s.issue_request(CHAIN, s.issue_input(CHAIN))
        github = GitHub([CHAIN])
        with tempfile.TemporaryDirectory() as tmp:
            old = Path.cwd(); os.chdir(tmp)
            try:
                Path('request').mkdir()
                Path('request/request.json').write_text(s.canonical(request))
                with patch.dict(os.environ, GITHUB_RUN_ID='444', GITHUB_RUN_ATTEMPT='1'), patch.object(s, 'api', side_effect=github.api), \
                        self.assertRaisesRegex(ValueError, 'another run/attempt'):
                    s.preflight()
            finally:
                os.chdir(old)


class RequeueTests(unittest.TestCase):
    def test_a_chain_is_requeued_in_its_own_lease_while_the_main_lease_is_held(self):
        github = GitHub([CHAIN], main='in_progress')
        github.issue = CHAIN
        key = q.admission_key(s.issue_request(CHAIN, s.issue_input(CHAIN)))
        github.trees['t1'][q.admission_path(key)] = s.canonical({'schema_version': 1, 'key': key, 'run_id': '555', 'run_attempt': '1'}) + '\n'
        with patch.dict(os.environ, GITHUB_RUN_ID='999', GITHUB_RUN_ATTEMPT='1'), patch.object(s, 'api', side_effect=github.api), \
                patch.object(q, 'controller_blobs', return_value={}), patch.object(q, 'site_trust', return_value={'controller_blobs': {}}), \
                patch.object(q, 'old_receipt', return_value=receipt_fixture('208-timeout-45012852925')):
            entry = q.requeue(2, 'more check time', 'a' * 40, 'maintainer')
        self.assertEqual((entry['issue'], entry['old_run']), (2, '555'))
        self.assertEqual((github.refs[q.REF], github.records(q.CHAIN_REF)), ('c0', set()))
        self.assertIn(f"requeued/2-{'a' * 12}.json", github.trees[github.commits[github.refs[q.CHAIN_REF]]['tree']])
        with patch.dict(os.environ, GITHUB_RUN_ID='999', GITHUB_RUN_ATTEMPT='1'), patch.object(s, 'api', side_effect=github.api), \
                patch.object(q, 'controller_blobs', return_value={}), patch.object(q, 'site_trust', return_value={'controller_blobs': {}}), \
                patch.object(s, 'PAUSED', {'catalan'}), self.assertRaisesRegex(q.Refused, 'runs now'):
            q.requeue(2, 'more check time', 'a' * 40, 'maintainer')


class WorkflowTests(unittest.TestCase):
    def test_a_chain_scan_is_never_a_smoke(self):
        import smoke
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, GITHUB_OUTPUT=str(Path(tmp) / 'output'), BOS_QUEUE='chain'), \
                patch.object(smoke, 'requested', return_value={'smoke_route': 'issue'}), patch.object(q, 'acquire') as acquire, \
                self.assertRaisesRegex(ValueError, 'not both'):
            s.select_bounded()
        acquire.assert_not_called()

    def test_the_second_schedule_is_the_chain_scan(self):
        text = (ROOT / '.github/workflows/submissions.yml').read_text()
        main, chain = re.findall(r"- cron: '([^']+)'", text)
        self.assertIn(f"BOS_QUEUE: ${{{{ (github.event.schedule == '{chain}' || inputs.queue == 'chain') && 'chain' || 'main' }}}}\n        run: python3 scripts/submissions.py select", text)
        self.assertEqual(text.count('BOS_QUEUE'), 1)
        # GitHub starts a schedule hours late (12 times in three days until 2027-01-02), so a dispatch can be the chain scan too. Its
        # default is the main scan, and only the two names exist.
        self.assertRegex(text, r'\n      queue:\n        description: [^\n]+\n        type: choice\n        options: \[main, chain\]\n        default: main\n')
        minutes = [set(c.split()[0].split(',')) for c in [main, chain]]
        self.assertFalse(minutes[0] & minutes[1])
        # The dispatch of a second run was the other design: this one needs no write access to Actions.
        self.assertNotIn('actions: write', text)


if __name__ == '__main__':
    unittest.main()
