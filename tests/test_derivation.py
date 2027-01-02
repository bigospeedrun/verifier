import base64
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import derivation as d
import pr_submissions as p
import submissions as s

SITE_SHA, MAIN_SHA = 'c' * 40, 'e' * 40

EARLIER = {
    'Submission.lean': '-- Authors: Halit\nimport Submission.Main\ntheorem Race.bound : True := by\n  exact bound 30103 10000000\n',
    'Submission/Main.lean': '/- Copyright Halit. @halitziyakartal -/\ndef bound (a b : Nat) : True := trivial\n',
    'Submission/Big.lean': 'theorem big : 2 + 2 = 4 := rfl\n',
    'Submission/Data.lean': 'def table : List Nat := [1, 2, 3]\n',
    'Submission/Lemma.lean': 'theorem l : 1 = 1 := rfl\n',
}


def blob(text):
    return p.blob_sha(text.encode())


class FakeReader(d.Reader):
    """Serves one verified PR folder (earlier author) and one verified issue repository."""

    def __init__(self, folder_files, issue_files=None, issue_login='someone', limit=d.CALLS, fail=(), prs=None, withdrawn=None, pending=()):
        super().__init__(limit)
        self.blobs, self.fail = {}, set(fail)
        tree = []
        for folder, files in folder_files.items():
            for rel, text in files.items():
                self.blobs[blob(text)] = text.encode()
                tree.append({'path': f'{folder}/{rel}', 'type': 'blob', 'sha': blob(text), 'size': len(text.encode())})
            tree.append({'path': f'{folder}/manifest.json', 'type': 'blob', 'sha': 'f' * 40, 'size': 30})
        self.verifier_tree = {'truncated': False, 'tree': tree}
        self.issue_tree = {'truncated': False, 'tree': [
            {'path': rel, 'type': 'blob', 'sha': blob(text), 'size': len(text)} for rel, text in (issue_files or {}).items()]}
        for text in (issue_files or {}).values():
            self.blobs[blob(text)] = text.encode()
        states = {f'direct-pr-41:{"1" * 64}': {'key': 'direct-pr-41', 'decision': 'lean-verified', 'submission': {
            'problem': 'dft', 'repo_url': 'https://github.com/bigospeedrun/verifier', 'commit': 'a' * 40,
            'source_subdir': 'submissions/dft/halitziyakartal-v4'}}}
        for key, folder in (prs or {}).items():  # More verified PR folders: {'direct-pr-43': 'ptweezy-copy'}.
            states[f'{key}:{"3" * 64}'] = {'key': key, 'decision': 'lean-verified', 'submission': {
                'problem': 'dft', 'repo_url': 'https://github.com/bigospeedrun/verifier', 'commit': 'a' * 40,
                'source_subdir': f'submissions/dft/{folder}'}}
        if issue_files:
            states[f'direct-issue-19:{"2" * 64}'] = {'key': 'direct-issue-19', 'decision': 'lean-verified', 'submission': {
                'problem': 'dft', 'repo_url': 'https://github.com/someone/proof', 'commit': 'b' * 40}}
        self.items, self.threads, self.trees, entries = [], {}, {}, {}
        for item in pending:
            verified = item.get('verified')
            self.add_pending(entries, **{k: v for k, v in item.items() if k != 'verified'})
            if verified:
                states[f"direct-issue-{item['number']}:{'4' * 64}"] = {'key': f"direct-issue-{item['number']}", 'decision': 'lean-verified',
                                                                       'submission': s.parse_body(self.items[0]['body'])}
        raw = json.dumps({'final_states': states, 'entries': entries}).encode()
        self.blobs[p.blob_sha(raw)] = raw
        self.site_blob = p.blob_sha(raw)
        notes = json.dumps({'withdrawn': withdrawn or {}}).encode()
        self.blobs[p.blob_sha(notes)] = notes
        self.notes_blob = p.blob_sha(notes)
        self.name_issue_authors([{'name': issue_login}] if issue_login else None)
        self.issue_login = None  # Set by a test to name the issue's submitter when no board row does.

    def add_pending(self, entries, number, files, login='other', at='2026-12-17T01:00:00Z', answered=None, labels=(), pull=False, edited=None):
        """An unverified submission: at is its creation, answered the first bot reply to its present version, edited its last update."""
        commit, tree = f'{number:040x}', {'truncated': False, 'tree': [
            {'path': rel, 'type': 'blob', 'sha': blob(text), 'size': len(text)} for rel, text in files.items()]}
        self.blobs.update({blob(text): text.encode() for text in files.values()})
        item = {'number': number, 'state': 'closed', 'title': 'x', 'user': {'login': login}, 'created_at': at, 'updated_at': edited or at,
                'labels': [{'name': name} for name in labels], 'body': f'### Problem\n\ndft\n\n### Repository URL\n\nhttps://github.com/{login}/p{number}'
                                                                       f'\n\n### Commit SHA\n\n{commit}\n\n### Bound\n\n1/1000\n'}
        version = s.body_hash(item['body'])
        self.trees[(f'{login}/p{number}', f'git/trees/{commit}?recursive=1')] = tree
        if pull:
            item.update(pull_request={}, body='text')
            version, folder = commit, f'submissions/dft/{login}-x'
            entries[f'direct-pr-{number}'] = {'route': 'pull_request', 'submission': {
                'problem': 'dft', 'repo_url': 'https://github.com/bigospeedrun/verifier', 'commit': commit, 'source_subdir': folder}}
            self.trees[(s.REPOSITORY, f'git/trees/{commit}:{folder}?recursive=1')] = tree
        self.items.insert(0, item)
        self.threads[number] = [{'user': {'login': 'github-actions[bot]', 'type': 'Bot'}, 'created_at': answered or at,
                                 'body': f'<!-- bos-ack-v1 {number} {version} -->\nReceived.'}]

    def name_issue_authors(self, authors):
        self.board = json.dumps({'records': [{'id': 'direct-issue-19', 'authors': authors}] if authors else []}).encode()

    def get(self, repo, path):
        if path in self.fail:
            raise OSError('offline')
        if self.calls >= self.limit:
            raise d.NotComputed('API budget used')
        self.calls += 1
        return self.fetch(repo, path)

    def fetch(self, repo, path):
        if (repo, path) == (d.SITE, 'commits/main'):
            return {'sha': SITE_SHA}
        if (repo, path) == (d.SITE, f'contents/data/direct-submissions.json?ref={SITE_SHA}'):
            return {'sha': self.site_blob}
        if (repo, path) == (d.SITE, f'contents/data/direct-notes.json?ref={SITE_SHA}'):
            return {'sha': self.notes_blob}
        if path == 'git/refs/heads/main':
            return {'object': {'sha': MAIN_SHA}}
        if path == f'git/trees/{MAIN_SHA}:submissions/dft?recursive=1':
            return self.verifier_tree
        if (repo, path) == ('someone/proof', f'git/trees/{"b" * 40}?recursive=1'):
            return self.issue_tree
        if path == 'issues?state=all&sort=created&direction=desc&per_page=100&page=1':
            return self.items
        if path.startswith('issues/') and path.endswith('/comments?per_page=100&page=1'):
            return self.threads[int(path.split('/')[1])]
        if (repo, path) in self.trees:
            return self.trees[repo, path]
        if path == 'issues/19':
            return {'user': {'login': self.issue_login}} if self.issue_login else {}
        if path.startswith('git/blobs/'):
            return {'encoding': 'base64', 'content': base64.b64encode(self.blobs[path[10:]]).decode()}
        raise AssertionError((repo, path))


def run(reader, files, login='ptweezy', key='direct-pr-43', time=None, **options):
    cand = {rel: (blob(text), len(text.encode())) for rel, text in files.items()}
    for text in files.values():
        reader.blobs[blob(text)] = text.encode()
    older = {'problem': 'dft', 'repo_url': 'x', 'commit': 'c' * 40, 'source_subdir': f'submissions/dft/{login.lower()}-x'}
    for item in reader.items:
        if f"direct-issue-{item['number']}" == key:
            older = dict(s.parse_body(item['body']), commit='c' * 40)
    options['seen'] = (time, d.history(reader.threads.get(int(key.rsplit('-', 1)[1]), []), key, login, older, [])[1])
    with patch.object(s, 'site_snapshot', return_value=('x', reader.board)):
        return d.safe_report(reader, 'dft', login, key, lambda: (cand, s.REPOSITORY), **options)


def earlier():
    return FakeReader({'halitziyakartal-v4': EARLIER})


def copy(**changes):
    files = dict(EARLIER)
    files.update(changes)
    return files


class DerivationTests(unittest.TestCase):
    def test_lean_scan_masks_numerals_and_moves_comments_out(self):
        code, comments = d.lean_scan('/- a /- nested -/ Author: X -/ theorem t : 2 = 0x2 := by -- by Y\n  norm_num [h3, "4"]\n')
        self.assertEqual(code, ['theorem', 't', ':', '#', '=', '#', ':', '=', 'by', 'norm_num', '[', 'h3', ',', '"4"', ']'])
        self.assertEqual([c.strip() for c in comments if c.strip()], ['a /- nested -/ Author: X -/', 'by Y'])
        self.assertEqual(d.lean_scan('x 1.5e-3')[0], d.lean_scan('x 7')[0])
        self.assertNotEqual(d.lean_scan('h1')[0], d.lean_scan('h2')[0])  # A digit inside a name is not a constant.

    def test_a_constants_only_copy_of_another_author_holds_even_with_credit_kept(self):
        # 2026-10-23: #43 and #44 kept every credit line of #41; only the constants changed.
        report = run(earlier(), copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')}))
        self.assertEqual((report['identical'], report['changed'], report['added'], report['removed']), (4, 1, 0, 0))
        self.assertEqual((report['constants_only'], report['credit'], report['hold']), (True, 'kept', True))
        self.assertEqual(report['closest'], {'key': 'direct-pr-41', 'url': 'https://github.com/bigospeedrun/verifier/pull/41',
                                             'files': 5, 'author_known': True, 'verified': True})
        # Replaced credit is reported as such (#46).
        replaced = EARLIER['Submission.lean'].replace('30103', '30201').replace('Authors: Halit', 'Authors: ptweezy')
        report = run(earlier(), copy(**{'Submission.lean': replaced}))
        self.assertEqual((report['credit'], report['credit_lines'], report['hold']),
                         ('replaced', {'earlier': 1, 'kept': 0, 'missing': 1, 'new': 1}, True))

    def test_no_hold_without_positive_evidence(self):
        code_change = copy(**{'Submission/Big.lean': 'theorem big : 2 + 2 = 4 := by norm_num\n'})
        self.assertEqual(run(earlier(), code_change)['constants_only'], False)
        self.assertFalse(run(earlier(), code_change)['hold'])
        added = copy(**{'Submission/New.lean': 'theorem n : 3 = 3 := rfl\n'})
        self.assertEqual((run(earlier(), added)['added'], run(earlier(), added)['hold']), (1, False))
        # Below 80%: two of five files changed (constants only), three identical.
        low = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '1'),
                      'Submission/Data.lean': EARLIER['Submission/Data.lean'].replace('3]', '4]')})
        report = run(earlier(), low)
        self.assertEqual((report['identical'], report['constants_only'], report['hold']), (3, True, False))
        # The author's own earlier folder (login prefix) is never the match.
        own = run(earlier(), copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')}), login='HalitZiyaKARTAL', key='direct-pr-50')
        self.assertEqual((own['status'], own['hold']), ('no_match', False))

    def test_a_withdrawn_copy_of_the_authors_own_work_is_not_a_source(self):
        # 2026-11-01: #43 (ptweezy, withdrawn) is a copy of #41; a constants-only PR by #41's author must not
        # be held as derived from #43. The folder stays in main; the site's withdrawn list leaves it out.
        withdrawn_copy = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')})
        folders = {'halitziyakartal-v4': EARLIER, 'ptweezy-copy': withdrawn_copy}
        mine = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '31278')})
        def report(withdrawn):
            reader = FakeReader(folders, prs={'direct-pr-43': 'ptweezy-copy'}, withdrawn=withdrawn)
            return run(reader, mine, login='HalitZiyaKARTAL', key='direct-pr-91')
        held = report({})  # Without the list, the copy is another author's closest source.
        self.assertEqual((held['closest']['key'], held['constants_only'], held['hold']), ('direct-pr-43', True, True))
        free = report({'direct-pr-43': 'Withdrawn by its submitter on 2026-10-23.'})
        self.assertEqual((free['status'], free['hold']), ('no_match', False))
        # Another author's constants-only copy of a withdrawn entry's base is still held through #41.
        other = run(FakeReader(folders, prs={'direct-pr-43': 'ptweezy-copy'}, withdrawn={'direct-pr-43': 'x'}), mine,
                    login='someone-else', key='direct-pr-92')
        self.assertEqual((other['closest']['key'], other['hold']), ('direct-pr-41', True))

    def test_an_issue_source_with_an_unknown_author_reports_but_never_holds(self):
        constants = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')})
        for login, held in [(None, False), ('ptweezy', None), ('other', True)]:
            report = run(FakeReader({}, issue_files=EARLIER, issue_login=login), constants)
            if held is None:  # The candidate's own earlier source is skipped.
                self.assertEqual(report['status'], 'no_match')
                continue
            self.assertEqual(report['closest']['key'], 'direct-issue-19')
            self.assertEqual((report['closest']['author_known'], report['constants_only'], report['hold']), (held, True, held))

    def test_the_profile_url_names_the_author_of_a_row_not_the_display_name(self):
        # #432 (2026-12-23): the row of #408 names "Rasmus \u00d8stergaard", so the submitter's own #408 read as
        # "of another author", and a constants-only improvement of it would have been held.
        constants = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')})
        def report(authors, login, submitter=None):
            reader = FakeReader({}, issue_files=EARLIER)
            reader.name_issue_authors(authors)
            reader.issue_login = submitter
            found = run(reader, constants, login=login)
            return found['status'], found['hold'], found.get('closest', {}).get('author_known')
        own, held, unknown = ('no_match', False, None), ('computed', True, True), ('computed', False, False)
        row = [{'name': 'Rasmus \u00d8stergaard', 'url': 'https://github.com/Rasmus-New'}]
        self.assertEqual(report(row, 'Rasmus-New'), own)
        self.assertEqual(report(row, 'ptweezy'), held)
        # A login used as another account's display name does not make that login the author.
        self.assertEqual(report([{'name': 'ptweezy', 'url': 'https://github.com/other'}], 'ptweezy'), held)
        # A refile belongs to its credited author alone: the refiler's constants-only copy is still held.
        self.assertEqual(report(row, 'refiler', submitter='refiler'), held)
        # A display name without a GitHub profile leaves the author unknown: reported, never held.
        self.assertEqual(report([{'name': 'Two Words', 'url': 'https://example.org/x'}], 'ptweezy'), unknown)
        # Several authors: each one with a known login, and the submitter, own the row.
        team = [{'name': 'A Lab', 'url': None}, {'name': '4latte', 'url': 'https://github.com/pompompur-in'}]
        self.assertEqual(report(team, 'pompompur-in', submitter='emre'), own)
        self.assertEqual(report(team, 'emre', submitter='emre'), own)
        self.assertEqual(report(team, 'ptweezy', submitter='emre'), held)
        self.assertEqual(report(team, 'ptweezy'), unknown)

    def test_a_deleted_issue_repository_is_skipped(self):
        import urllib.error
        constants = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')})
        reader = FakeReader({'halitziyakartal-v4': EARLIER}, issue_files={'Proof.lean': 'x\n'}, issue_login='other')
        fetch = reader.fetch
        def gone(repo, path):
            if repo == 'someone/proof':
                raise urllib.error.HTTPError(path, 404, 'Not Found', None, None)
            return fetch(repo, path)
        reader.fetch = gone
        self.assertEqual((run(reader, constants)['closest']['key'], run(reader, constants)['hold']), ('direct-pr-41', True))

    def test_an_issue_author_comes_from_the_issue_when_no_board_row_names_it_and_a_readme_is_not_code(self):
        # #54 (2026-10-24): its closest source #49 (Anchen0823) had no board row, and a changed README hid the
        # constants-only change.
        files = dict(EARLIER, **{'README.md': 'Authors: Halit\n'}, **{f'Submission/L{i}.lean': f'theorem l{i} : {i} = {i} := rfl\n' for i in range(5)})
        constants = dict(files, **{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201'),
                                   'README.md': 'Authors: Halit\nThanks: a lowered constant\n'})
        for owner, held in [('other', True), ('ptweezy', None)]:
            reader = FakeReader({}, issue_files=files, issue_login=None)
            reader.issue_login = owner
            report = run(reader, constants)
            if held is None:
                self.assertEqual(report['status'], 'no_match')  # The candidate's own issue is skipped.
                continue
            self.assertEqual((report['closest']['author_known'], report['constants_only'], report['hold']), (True, True, True))
            self.assertEqual((report['credit_lines']['kept'] >= 1, report['credit_lines']['new']), (True, 1))

    def test_a_pinned_folder_is_the_only_part_of_a_fork_that_is_read(self):
        # Task 752c443d (verifier #444): an issue names a fork of this repository, and its pin names the folder of the proof.
        # The other folders of the fork hold the proofs of everybody, so the whole tree would match all of them.
        listing = lambda *names: {'truncated': False, 'tree': [{'path': n, 'type': 'blob', 'sha': 'a' * 40, 'size': 3} for n in names]}
        trees = {'git/trees/' + 'b' * 40 + '?recursive=1': listing('Submission.lean', 'submissions/apsp/other/Submission.lean'),
                 'git/trees/' + 'b' * 40 + ':submissions/apsp/me-x?recursive=1': listing('Submission.lean', 'Submission/A.lean')}
        class Reader:
            def get(self, repo, path):
                assert repo == 'me/verifier'
                return trees[path]
        sub = {'problem': 'apsp', 'repo_url': 'https://github.com/me/verifier', 'commit': 'b' * 40}
        self.assertEqual(sorted(d.issue_files(Reader(), sub)[0]), ['Submission.lean', 'submissions/apsp/other/Submission.lean'])
        with patch.object(s, 'pinned_execution', return_value={'source_subdir': 'submissions/apsp/me-x'}):
            self.assertEqual(sorted(d.issue_files(Reader(), sub)[0]), ['Submission.lean', 'Submission/A.lean'])

    CONSTANTS = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')})
    NEXT = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30999')})
    NOW = '2026-12-17T05:00:00Z'

    def pending(self, *items, files=None, folders=None, limit=d.CALLS, **options):
        """(report, closest key) of a candidate against unverified submissions."""
        reader = FakeReader(folders or {}, pending=items, limit=limit)
        report = run(reader, files or self.CONSTANTS, key='direct-issue-393', **dict({'time': self.NOW}, **options))
        return report, (report.get('closest') or {}).get('key')

    def test_an_earlier_submission_without_a_verified_result_is_a_source(self):
        # #393 (2026-12-17) was a fork of #390, which was still in the queue: the report named #357 with 17% and not #390 with 98%.
        for item in [dict(number=390, files=EARLIER), dict(number=390, files=EARLIER, pull=True)]:
            report, key = self.pending(item)
            self.assertEqual((key, report['closest']['verified'], report['hold']), (f"direct-{'pr' if item.get('pull') else 'issue'}-390", False, True))
            text = d.comment(393, 'v', report, 'issue')
            self.assertIn(f'Closest earlier submission of another account: [{key}]', text)
            self.assertIn('The maintainers check who wrote it first.', text)
        # New Lean code, as in #393 itself: the report names the source and does not hold.
        report, key = self.pending(dict(number=390, files=EARLIER), files=dict(self.CONSTANTS, **{'Submission/New.lean': 'theorem n : 3 = 3 := rfl\n'}))
        self.assertEqual((key, report['identical'], report['hold']), ('direct-issue-390', 4, False))
        # The author's own older submission, a maintainer test and the same issue are no sources.
        for item in [dict(number=390, files=EARLIER, login='PTweezy'), dict(number=390, files=EARLIER, labels=['test']), dict(number=393, files=EARLIER)]:
            self.assertEqual(self.pending(item)[0]['status'], 'no_match')

    def test_an_unverified_version_that_came_later_is_no_source(self):
        late = '2026-12-17T06:00:00Z'
        self.assertEqual(self.pending(dict(number=394, files=EARLIER, at=late))[0]['status'], 'no_match')
        # An old issue whose body was edited into a copy afterwards: its number is lower, its version is newer.
        self.assertEqual(self.pending(dict(number=390, files=EARLIER, answered=late, edited=late))[0]['status'], 'no_match')
        # A later comment changes only the update time.
        self.assertTrue(self.pending(dict(number=390, files=EARLIER, edited=late))[0]['hold'])
        # The candidate's own version has no reply yet: everything there is earlier.
        self.assertTrue(self.pending(dict(number=390, files=EARLIER), time=None)[0]['hold'])

    def test_an_unverified_copy_of_the_authors_own_work_does_not_hold_their_next_version(self):
        mine = dict(number=380, files=EARLIER, login='ptweezy', at='2026-12-16T01:00:00Z')
        theirs = dict(number=390, files=self.CONSTANTS)
        report, key = self.pending(mine, theirs, files=self.NEXT)
        self.assertEqual((key, report['constants_only'], report['hold']), ('direct-issue-390', True, False))
        # The older work is usually verified.
        reader = FakeReader({}, pending=[dict(mine, verified=True), theirs])
        reader.name_issue_authors(None)
        reader.board = json.dumps({'records': [{'id': 'direct-issue-380', 'authors': [{'name': 'ptweezy'}]}]}).encode()
        report = run(reader, self.NEXT, key='direct-issue-393', time=self.NOW)
        self.assertEqual((report['closest']['key'], report['hold']), ('direct-issue-390', False))
        # An own issue that became a copy only after the other submission does not release it.
        edited = dict(mine, answered='2026-12-17T04:00:00Z', edited='2026-12-17T04:00:00Z')
        self.assertTrue(self.pending(edited, theirs, files=self.NEXT)[0]['hold'])

    def test_an_honest_author_is_not_held_by_a_copy_of_their_work(self):
        # Review of 2027-01-02: each case is A's work, B's copy of it, and the next version of A.
        mine = dict(number=380, files=EARLIER, login='ptweezy', at='2026-12-16T01:00:00Z')
        theirs = dict(number=390, files=self.CONSTANTS)
        def held(reader, key='direct-issue-393'):
            report = run(reader, self.NEXT, key=key, time=self.NOW)
            self.assertEqual((report['status'], report.get('partial')), ('computed', None))
            return report['hold']
        # A pushes the next version to the same pull request: the older bot replies name its older heads.
        self.assertFalse(held(FakeReader({}, pending=[dict(mine, pull=True), theirs]), key='direct-pr-380'))
        # The same issue, after a result: the reply names the older commit.
        reader = FakeReader({}, pending=[mine, theirs])
        self.assertTrue(held(reader, key='direct-issue-380'))
        reader.threads[380].append(dict(reader.threads[380][0], body=f'<!-- bos-direct-v1 380 aa bb -->\nNot verified for source commit `{380:040x}`.'))
        self.assertFalse(held(reader, key='direct-issue-380'))
        # B copied it while A's issue waited for its result: the first reply dates the version, not the result.
        reader = FakeReader({}, pending=[mine, theirs])
        version = reader.threads[380][0]['body'].split()[3]
        reader.threads[380].append(dict(reader.threads[380][0], created_at='2026-12-17T03:00:00Z',
                                        body=f'<!-- bos-direct-v1 380 {"a" * 64} {version} -->\nNot verified for source commit `{380:040x}`.'))
        self.assertFalse(held(reader, key='direct-issue-380'))
        # B edits a closed issue, older than A's work, into the copy. A closed issue gets no reply.
        reader = FakeReader({}, pending=[dict(theirs, number=370, at='2026-12-01T01:00:00Z', edited='2026-12-17T02:00:00Z'), mine])
        reader.threads[370] = []
        self.assertFalse(run(reader, self.NEXT, key='direct-issue-393', time=self.NOW)['hold'])
        # A withdrew the older version.
        self.assertFalse(held(FakeReader({}, pending=[mine, theirs], withdrawn={'direct-issue-380': 'x'})))

    def test_the_repository_of_the_author_is_their_work_also_when_another_account_submits_it(self):
        for verified in (False, True):
            reader = FakeReader({}, pending=[dict(number=390, files=EARLIER)])
            commit, item = f'{390:040x}', reader.items[0]
            item['body'] = item['body'].replace('github.com/other/', 'github.com/PTweezy/')
            reader.trees['PTweezy/p390', f'git/trees/{commit}?recursive=1'] = reader.trees['other/p390', f'git/trees/{commit}?recursive=1']
            if verified:  # An Other bounds row has no board file: the submitter and the repository owner own it.
                reader = FakeReader({}, issue_files=EARLIER, issue_login=None)
                reader.issue_login = 'helper'
            report = run(reader, self.NEXT, key='direct-issue-393', login='someone' if verified else 'ptweezy', time=self.NOW)
            self.assertEqual((report['status'], report['hold']), ('no_match', False))

    def test_near_copies_do_not_use_up_the_comparisons(self):
        def near(i):
            return dict(EARLIER, **{'Submission/Lemma.lean': f'theorem l{"abcdefgh"[i]} : 1 = 1 := by simp\n'})
        big = {f'Submission/X{i}.lean': f'theorem x{i} : {i} = {i} := rfl\n' for i in range(20)}
        folders = {f'v{i}-x': dict(near(i), **big) for i in range(5)}
        reader = FakeReader(folders, pending=[dict(number=390, files=dict(EARLIER, **big)),
                                              *(dict(number=391 + i, files=dict(near(i + 5), **{'Submission.lean': self.CONSTANTS['Submission.lean']}, **big)) for i in range(3))], prs={f'direct-pr-{50 + i}': f'v{i}-x' for i in range(5)})
        report = run(reader, dict(self.CONSTANTS, **big), key='direct-issue-393', time=self.NOW)
        self.assertEqual((report['closest']['key'], report['hold']), ('direct-issue-390', True))

    def test_a_temporary_error_or_a_used_up_budget_keeps_the_verified_report(self):
        import urllib.error
        folders = {'halitziyakartal-v4': dict(EARLIER, **{'Submission/Lemma.lean': 'theorem k : 1 = 1 := rfl\n'})}
        for code, partial in [(404, None), (409, None), (451, None), (403, True), (429, True), (502, True)]:
            reader = FakeReader(folders, pending=[dict(number=390, files=EARLIER)])
            fetch = reader.fetch
            def failing(repo, path):
                if repo == 'other/p390':
                    raise urllib.error.HTTPError(path, code, 'x', None, None)
                return fetch(repo, path)
            reader.fetch = failing
            report = run(reader, self.CONSTANTS, key='direct-issue-393', time=self.NOW)
            self.assertEqual((report['closest']['key'], report.get('partial')), ('direct-pr-41', partial))
        # Every thread is read after the trees: 60 issues that were touched later use up the reads.
        late = '2026-12-17T06:00:00Z'
        reader = FakeReader(folders, pending=[dict(number=n, files=self.CONSTANTS, answered=late, edited=late) for n in range(200, 260)], limit=130)
        report = run(reader, self.CONSTANTS, key='direct-issue-393', time=self.NOW)
        self.assertEqual((report['status'], report['closest']['key'], report['hold'], report['partial']), ('computed', 'direct-pr-41', False, True))

    def test_unverified_submissions_cannot_stop_or_hide_the_verified_comparison(self):
        folders = {'halitziyakartal-v4': EARLIER}
        # A repository with all files of the candidate and more, a deleted one, an oversized one, and a flood.
        fork = dict(number=390, files=dict(self.CONSTANTS, **{'Other.lean': 'theorem o : 1 = 1 := rfl\n'}))
        report, key = self.pending(fork, folders=folders)
        self.assertEqual((key, report['hold']), ('direct-pr-41', True))
        # A verified source is named also when an unverified one is closer.
        self.assertEqual(self.pending(dict(number=390, files=self.CONSTANTS), folders=folders)[1], 'direct-pr-41')
        reader = FakeReader(folders, pending=[fork, dict(number=391, files=EARLIER)])
        reader.trees['other/p391', f'git/trees/{391:040x}?recursive=1'] = {'truncated': True, 'tree': []}
        report = run(reader, {'Z.lean': 'z'}, key='direct-issue-393', time=self.NOW)
        self.assertEqual((report['status'], report.get('partial')), ('no_match', None))
        # At the same number of identical files, the report names the verified one.
        half = {'Submission/Big.lean': EARLIER['Submission/Big.lean'], 'Z.lean': 'z'}
        self.assertEqual(self.pending(dict(number=390, files=half), folders=folders, files=half)[1], 'direct-issue-390')
        self.assertEqual(self.pending(dict(number=390, files={'Submission/Big.lean': EARLIER['Submission/Big.lean']}), folders=folders, files=half)[1], 'direct-pr-41')
        flood = [dict(number=n, files={f'L{n}.lean': f'x{n}', 'Submission/Big.lean': EARLIER['Submission/Big.lean']}, login=f'u{n}') for n in range(200, 290)]
        report, key = self.pending(*flood, folders=folders, limit=90)
        self.assertEqual((key, report['hold']), ('direct-pr-41', True))
        report, _ = self.pending(*flood, folders=folders, limit=90, files={'Submission/Big.lean': EARLIER['Submission/Big.lean'], 'Z.lean': 'z'})
        self.assertEqual((report['status'], report['hold'], report['partial']), ('computed', False, True))
        self.assertIn('is not complete', d.comment(393, 'v', report, 'issue'))
        # The flood leaves reads for the comparison with the sources that were read before it.
        report, key = self.pending(*flood, dict(number=390, files=EARLIER), limit=90)
        self.assertEqual((key, report['hold'], report['partial']), ('direct-issue-390', True, True))
        # A scan that already used reads tries an incomplete report again with a fresh budget, before the run.
        used = FakeReader(folders, pending=flood, limit=90)
        used.calls = 1
        with self.assertRaises(d.Defer):
            run(used, {'Submission/Big.lean': EARLIER['Submission/Big.lean'], 'Z.lean': 'z'}, defer=True)

    def test_credit_files_do_not_decide_a_hold(self):
        # Task b681429d (#444): a NOTICE that only the earlier folder has counted as a removed file, so a constants-only copy passed.
        report = run(FakeReader({'halitziyakartal-v4': dict(EARLIER, NOTICE='Authors: Halit\n')}), self.CONSTANTS)
        self.assertEqual((report['removed'], report['constants_only'], report['hold']), (1, True, True))
        report = run(earlier(), dict(self.CONSTANTS, **{'LICENSE': 'MIT\n', 'README.md': 'Mine.\n'}))
        self.assertEqual((report['added'], report['constants_only'], report['hold']), (2, True, True))
        # Identical credit files do not lift 3 of 5 Lean files over 80%.
        credit = {f'docs/README{i}': f'{i}\n' for i in range(9)}
        low = copy(**{'Submission.lean': self.CONSTANTS['Submission.lean'], 'Submission/Data.lean': EARLIER['Submission/Data.lean'].replace('3]', '4]')}, **credit)
        report = run(FakeReader({'halitziyakartal-v4': dict(EARLIER, **credit)}), low)
        self.assertEqual((report['identical'], report['constants_only'], report['hold']), (12, True, False))

    def test_the_time_of_a_version_is_its_first_bot_reply(self):
        def c(at, body, login='github-actions[bot]'):
            return {'created_at': at, 'body': body, 'user': {'login': login, 'type': 'Bot' if 'bot' in login else 'User'}}
        comments = [c('1', '<!-- bos-ack-v1 7 aa -->', 'someone'), c('2', '<!-- bos-ack-v1 7 bb -->\nReceived.'), c('3', '<!-- bos-ack-v1 7 aa -->\nReceived.'),
                    c('4', '<!-- bos-direct-v1 7 cc aa -->\nLean Verified'), c('5', 'See <!-- bos-ack-v1 7 dd -->')]
        self.assertEqual([d.since(comments, 7, v) for v in (['aa'], ['cc'], ['dd'], ['bb', 'aa'])], ['3', '4', None, '2'])
        self.assertIsNone(d.since(comments, 8, ['aa']))

    def test_failures_and_caps_never_hold(self):
        constants = copy(**{'Submission.lean': EARLIER['Submission.lean'].replace('30103', '30201')})
        reader = earlier()
        reader.fail = {f'git/trees/{MAIN_SHA}:submissions/dft?recursive=1'}
        self.assertEqual(run(reader, constants), {'status': 'not_computed', 'reason': 'a read failed', 'hold': False})
        self.assertEqual(run(FakeReader({'halitziyakartal-v4': EARLIER}, limit=3), constants)['reason'], 'API budget used')
        with patch.object(d, 'MAX_BLOB', 10):
            report = run(earlier(), constants)
        self.assertEqual((report['status'], report['constants_only'], report['hold']), ('computed', None, False))
        reader = earlier()
        reader.verifier_tree['truncated'] = True
        self.assertEqual(run(reader, constants)['reason'], 'incomplete Git tree')

    def test_the_comment_quotes_no_file_content_and_is_posted_once_per_version(self):
        secret = EARLIER['Submission.lean'].replace('30103', '30201').replace('Authors: Halit', 'Authors: <script>x</script>')
        report = run(earlier(), copy(**{'Submission.lean': secret}))
        body = d.comment(43, 'a' * 40, report, 'pull_request')
        self.assertTrue(body.startswith(f'{d.MARKER}43 {"a" * 40} -->\n'))
        self.assertNotIn('script', body)
        self.assertNotIn('Submission', body)
        self.assertIn('Hold:', body)
        posts = []
        with patch.object(s, 'api', side_effect=lambda path, data=None: posts.append((path, data))):
            d.post(43, 'a' * 40, report, 'pull_request', [])
            bot = {'user': {'login': 'github-actions[bot]', 'type': 'Bot'}, 'body': posts[0][1]['body']}
            d.post(43, 'a' * 40, report, 'pull_request', [bot])
            d.post(43, 'b' * 40, report, 'pull_request', [bot])  # A new head is a new version.
        self.assertEqual([path for path, _ in posts], ['issues/43/comments', 'issues/43/comments'])
        for status in [{'status': 'no_match', 'hold': False}, {'status': 'not_computed', 'reason': 'API budget used', 'hold': False}]:
            self.assertNotIn('Hold:', d.comment(1, 'v', status, 'issue'))

    def test_source_files_skip_vendored_and_build_paths(self):
        self.assertTrue(d.source_file('A/B.lean') and d.source_file('README.md') and d.source_file('docs/NOTICE'))
        for path in ['.lake/packages/mathlib/X.lean', 'lake-packages/m/X.lean', 'build/X.lean', 'lakefile.toml', 'manifest.json']:
            self.assertFalse(d.source_file(path))


if __name__ == '__main__':
    unittest.main()
