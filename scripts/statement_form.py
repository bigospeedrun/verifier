"""Find a bound that the theorem writes in another form than the challenge, before the build (tasks 5ec0ac65, ce7c917d).

Comparator compares the two theorem statements as written: (1814636116 : Rat) / 1000000000 is not 453659029 / 250000000
for it. Such a submission built for one to eight hours and was then refused with statement_mismatch (#277, #281, #283,
#359, #473). This check reads text only. It reports a fault only when every fraction of the theorem has the value of
the challenge's fraction at the same place and one of them has another form. In all other cases it reports nothing, and
the run goes on as before: this check never replaces Comparator's."""
import re
from fractions import Fraction

UNREDUCED = 'the theorem writes the bound in another form than the submission'
MAX_DIGITS = 2000  # More than the digit limit of any bound (1300).

_POWER = r'(?:\s*\^\s*\d{1,5})?'
# No \s* at the end: _ATOM has one after it, and two would take quadratic time on a long run of spaces.
_TYPE = r'(?:\s*:\s*(?:ℚ|ℝ|Rat|Real))?'
_ATOM = rf'(?:\(\s*-?\d+{_POWER}{_TYPE}\s*\)|-?\d+){_POWER}'
_FRACTION = re.compile(rf'(?<![\w.])(?P<n>{_ATOM})\s*/\s*(?P<d>{_ATOM})(?![\w.])')
_COMMAND = re.compile(r"^[ \t]*(?:(?P<open>namespace|mutual|(?:(?:public|noncomputable|meta)[ \t]+)*section)|(?P<end>end))\b[ \t]*(?P<scope>[^\s]*)"
                      r"|(?<![\w.])(?:theorem|lemma)\s+(?P<theorem>[^\s:({\[⦃]+)", re.M)


def _integer(atom):
    """(value, plain) of one side of a fraction; plain is False for a power. None when it is too large to read."""
    numbers = re.findall(r'-?\d+', atom)
    base, powers = int(numbers[0]) if len(numbers[0]) <= MAX_DIGITS else None, [int(x) for x in numbers[1:]]
    if base is None:
        return None
    size = len(numbers[0])
    for power in powers:
        size *= max(power, 1)
        if size > MAX_DIGITS:
            return None
        base **= power
    return base, not powers


def _after_name(text):
    """The text after the name of the theorem Race.bound, written with its full name or inside `namespace Race` (about half
    of the authors do that). None when there is not exactly one such theorem, or when the scopes cannot be read."""
    scopes, found = [], []
    for match in _COMMAND.finditer(text):
        if match['theorem']:
            name = '.'.join([scope for kind, scope in scopes if kind == 'namespace'] + [match['theorem']])
            if match['theorem'] == '_root_.Race.bound' or name == 'Race.bound':
                found.append(match.end())
        elif match['open']:
            scopes.append((match['open'], match['scope'] if match['open'] != 'mutual' else ''))
        elif not scopes or scopes.pop()[1] != match['scope']:
            return None
    return text[found[0]:] if len(found) == 1 else None


def fractions(text):
    """The fractions in the statement of the theorem Race.bound, in order, as (numerator, denominator, plain); None when the
    text (without comments) has no such theorem, more than one, or a fraction that this module cannot read."""
    text = _after_name(text)
    if text is None:
        return None
    statement, assign, _ = text.partition(':=')
    if not assign:
        return None
    found = []
    for match in _FRACTION.finditer(statement):
        before, after = statement[:match.start()].rstrip()[-1:], statement[match.end():].lstrip()[:1]
        sides = _integer(match['n']), _integer(match['d'])
        if before in tuple('^/*') or after in tuple('^/') or None in sides or sides[1][0] == 0:
            return None
        found.append((sides[0][0], sides[1][0], sides[0][1] and sides[1][1]))
    return found


def other_form(source, challenge):
    """True when the source states each fraction of the challenge with its exact value, and at least one in another form."""
    ours, theirs = fractions(challenge), fractions(source)
    if not ours or not theirs or len(ours) != len(theirs):
        return False
    return ours != theirs and all(Fraction(a, b) == Fraction(c, d) for (a, b, _), (c, d, _) in zip(ours, theirs))
