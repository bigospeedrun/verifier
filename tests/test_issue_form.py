import os
from pathlib import Path
import re
import sys
import unittest

import yaml

ROOT = Path(__file__).resolve().parents[1]
os.environ.setdefault('GITHUB_WORKSPACE', str(ROOT))
sys.path.insert(0, str(ROOT / 'scripts'))
import pr_submissions as pr
import submissions as s


class IssueFormTests(unittest.TestCase):
    def test_github_can_read_the_form(self):
        # From 2026-11-03 to 2026-12-31 the text of the Bound field had "directed-sssp: D" without quotes. That is not valid
        # YAML, so GitHub showed a blank issue in place of the form. The other tests read the file as text and passed.
        form = yaml.safe_load((ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text(encoding='utf-8'))
        for key in ('name', 'description', 'title'):
            self.assertIs(type(form[key]), str, key)
        fields = [item for item in form['body'] if item['type'] != 'markdown']
        self.assertEqual([item['attributes']['label'] for item in fields], s.FORM_FIELDS)
        # The submission template (bigospeedrun/submission-template) fills in the fields by these ids.
        self.assertEqual([item['id'] for item in fields], ['problem', 'repository', 'commit', 'bound'])
        self.assertEqual([item['type'] for item in fields], ['dropdown', 'input', 'input', 'input'])
        self.assertTrue(all(item['validations'] == {'required': True} for item in fields))
        self.assertTrue(all(type(item['attributes']['placeholder']) is str for item in fields[1:]))
        options = fields[0]['attributes']['options']
        self.assertEqual(len(options), len(set(options)))
        self.assertTrue(all(type(option) is str and option in s.MODEL_IDS for option in options), options)
        self.assertFalse(set(options) & s.CLOSED)

    def test_the_readme_names_the_races_of_each_route(self):
        # The README names every race of the form, and the few races that a pull request works for (Lead, 2026-12-31).
        form = yaml.safe_load((ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text(encoding='utf-8'))
        options = next(item for item in form['body'] if item.get('id') == 'problem')['attributes']['options']
        readme = (ROOT / 'README.md').read_text(encoding='utf-8')
        found = re.findall(r'The issue form works for every race that the verifier checks\. A pull request works only for ([^.]*)\.', readme)
        self.assertEqual(len(found), 1)
        self.assertEqual(re.findall(r'`([^`]+)`', found[0]), list(pr.PR_PROBLEMS))
        self.assertLessEqual(set(pr.PR_PROBLEMS), set(options))
        listed = re.search(r'\nUse (`.*?) for `problem`\.', readme, re.S)
        self.assertEqual(set(re.findall(r'`([^`]+)`', listed[1])), set(options))


if __name__ == '__main__':
    unittest.main()
