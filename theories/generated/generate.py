#!/usr/bin/env python3
"""Write the theories of the levels above 1, each from the one below.

usage: generate.py N...    (each N at least 2; the levels below N are
                            written first if they are missing)

Each level of the language buys one more application of the Veblen
function: induction at level N along an order gives induction at level
N-1 along the Veblen terms over it, since that every jump J_a keeps
families of level N-1 progressive is a proposition of level N.

The construction at level N is the one at level 1 (inductionhigh.px,
jumpshigh.px, phijumpshigh.px and the induction of orderhigh.px) with
every name of level 1 renamed and every level shifted, together with
templates beside this script whose proofs hold at every level:

  lifted.template   propositions of level N and what they say of N-1
  level.template    facts of a single level, for the one below N
  mirror.template   propositions of level N-1 said by types of level N-1
  phi.template      the jumps at level N-1 kept, by induction at level N

The facts that the forms made on the universe of level N-1 are no types
below N, and empty there, are written by nothing_below().

For each N the files liftedN, inductionN, jumpsN, phijumpsN and phiN
(N spelt out) are written here. phiN ends with induction for the families
of level 0 along the N-fold tower of the Veblen terms over the notations
below ε₀, and along the (N+1)-fold tower over the numbers, said also of
the towers that phiTowerOf (towers.px) makes of a height.
"""

import re
import sys
import textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
THEORIES = HERE.parent

WORDS = [
    'zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight',
    'nine', 'ten', 'eleven', 'twelve', 'thirteen', 'fourteen', 'fifteen',
    'sixteen', 'seventeen', 'eighteen', 'nineteen', 'twenty',
]

HEAD = re.compile(r'^(theorem|define|def rec|def|notation)\s+(\w+)')
IDENT = re.compile(r'\b[A-Za-z_][A-Za-z0-9_]*\b')
MARKED = re.compile(r'\b([A-Za-z_][A-Za-z0-9_]*)@([KJ])\b')

# Names declared in lifted.px that mean the same at every level.
LEVEL_FREE = {
    'everything', 'everything_is_a_type', 'any_two_trees_are_equal_in_everything',
    'lazily', 'lowLying', 'lying_low_is_a_type', 'the_universe_is_not_a_type_at_level_zero',
    'the_high_truth_is_not_of_level_zero', 'a_guarded_type_is_not_of_level_zero',
}

ORDERHIGH = [
    'progressiveAlongHigh', 'inductionAlongHigh',
    'induction_along_the_notations_below_epsilon_zero_at_level_one',
]

# The last theorem of phijumpshigh.px speaks of level 0 through phihigh.px.
PHIJUMPS_DROPPED = ['transfinite_induction_up_to_phi_of_phi_omega_zero']


def word(k):
    return WORDS[k]


def rename(base, k):
    """The name at level k of what is called base at level 1."""
    if k == 1:
        return base
    w = WORDS[k]
    if '_at_level_one' in base:
        return base.replace('_at_level_one', '_at_level_' + w)
    if 'AtLevelOne' in base:
        return base.replace('AtLevelOne', 'AtLevel' + w.capitalize())
    if 'High' in base:
        return base.replace('High', w.capitalize())
    if '_' in base:
        return base + '_at_level_' + w
    return base + w.capitalize()


def blocks(lines):
    """Yield (name, start, end) of each declaration, end exclusive."""
    i = 0
    n = len(lines)
    while i < n:
        m = HEAD.match(lines[i])
        if not m:
            i += 1
            continue
        start = i
        while start > 0 and lines[start - 1].startswith('--'):
            start -= 1
        j = i
        if m.group(1) == 'theorem':
            while j < n and lines[j].rstrip() != 'qed':
                j += 1
            j += 1
        else:
            j += 1
            while j < n and lines[j].strip() != '':
                j += 1
        yield m.group(2), start, j
        i = j


def read(name):
    return (THEORIES / (name + '.px')).read_text().split('\n')


def declared(lines):
    return [name for name, _, _ in blocks(lines)]


def level_one_names():
    names = set(ORDERHIGH)
    for source in ['lifted', 'inductionhigh', 'jumpshigh', 'phijumpshigh']:
        names.update(declared(read(source)))
    return names - LEVEL_FREE


def shift(text, k):
    """Text of level 1 made of level k: names renamed, levels raised."""
    ones = level_one_names()
    text = IDENT.sub(lambda m: rename(m.group(0), k) if m.group(0) in ones else m.group(0), text)
    text = re.sub(r'\bat 1\b', 'at %d' % k, text)
    return re.sub(r'\bU 0\b', 'U %d' % (k - 1), text)


def transcribe(source, k, only=None, dropped=()):
    """The declarations of a theory of level 1, at level k, without comments."""
    lines = read(source)
    out = []
    for name, start, end in blocks(lines):
        if (only is not None and name not in only) or name in dropped:
            continue
        body = [line for line in lines[start:end] if not line.startswith('--')]
        out.append('\n'.join(body).rstrip('\n'))
    return shift('\n\n'.join(out), k)


# Facts that hold of nothing at the levels below k: the forms made on the
# universe of level k-1 are not types there, and have no members.

def nothing_names(k, j):
    w, wj, wk = WORDS[k - 1], WORDS[j], WORDS[k]
    return {
        'universe-type': 'the_universe_of_level_%s_is_not_a_type_at_level_%s' % (w, wj),
        'universe-member': 'nothing_is_in_the_universe_of_level_%s_at_level_%s' % (w, wj),
        'identity-type': 'an_identity_in_the_universe_of_level_%s_is_not_a_type_at_level_%s' % (w, wj),
        'identity-member': 'nothing_is_in_an_identity_in_the_universe_of_level_%s_at_level_%s' % (w, wj),
        'guarded-type': 'a_type_guarded_at_level_%s_is_not_a_type_at_level_%s' % (wk, wj),
        'guarded-member': 'nothing_is_in_a_type_guarded_at_level_%s_at_level_%s' % (wk, wj),
        'gives-type': 'an_implication_of_level_%s_is_not_a_type_at_level_%s' % (wk, wj),
        'gives-member': 'nothing_is_in_an_implication_of_level_%s_at_level_%s' % (wk, wj),
    }


def theorem(name, statement, steps):
    body = '\n'.join('  ' + s for s in steps)
    head = 'theorem %s : %s' % (name, statement)
    if len(head) > 100:
        head = 'theorem %s :\n  %s' % (name, statement)
    return '%s\nproof\n%s\nqed' % (head, body)


def nothing_below(k):
    """The facts of nothing_names(k, j) for every j below k."""
    u = 'U %d' % (k - 1)
    guarded = rename('guarded', k)
    gives = rename('givesHigh', k)
    out = []
    for j in range(k):
        n = nothing_names(k, j)
        p = nothing_names(k, j - 1) if j > 0 else None

        def cases(first, lower):
            if p is None:
                return [first]
            return ['{ %s }' % first, '{ %s }' % lower]

        out.append(theorem(n['universe-type'], 'not (%s type at %d)' % (u, j),
                           ['intro isType', 'invert isType']
                           + ([] if p is None else ['exact %s isType1' % p['universe-type']])))
        out.append(theorem(n['universe-member'], 'forall a b. not (a = b in %s at %d)' % (u, j),
                           ['intro a b member', 'invert member']
                           + ([] if p is None else ['exact %s[a, b] member1' % p['universe-member']])))
        out.append(theorem(n['identity-type'], 'forall x y. not (Id (%s) x y type at %d)' % (u, j),
                           ['intro x y isType', 'invert isType']
                           + cases('exact %s isType1' % n['universe-type'],
                                   'exact %s[x, y] isType1' % (p or n)['identity-type'])))
        out.append(theorem(n['identity-member'],
                           'forall x y w u. not (w = u in Id (%s) x y at %d)' % (u, j),
                           ['intro x y w u member', 'invert member']
                           + cases('exact %s[x, y] member1' % n['identity-type'],
                                   'exact %s[x, y, w, u] member1' % (p or n)['identity-member'])))
        out.append(theorem(n['guarded-type'], 'forall p. not (%s(p) type at %d)' % (guarded, j),
                           ['intro p isType', 'invert isType']
                           + cases('exact %s[trivial(), trivial()] isType1' % n['identity-type'],
                                   'exact %s[p] isType1' % (p or n)['guarded-type'])))
        out.append(theorem(n['guarded-member'],
                           'forall p w u. not (w = u in %s(p) at %d)' % (guarded, j),
                           ['intro p w u member', 'invert member']
                           + cases('exact %s[p] member1' % n['guarded-type'],
                                   'exact %s[p, w, u] member1' % (p or n)['guarded-member'])))
        out.append(theorem(n['gives-type'], 'forall p q. not (%s(p, q) type at %d)' % (gives, j),
                           ['intro p q isType', 'invert isType']
                           + cases('exact %s[p] isType1' % n['guarded-type'],
                                   'exact %s[p, q] isType1' % (p or n)['gives-type'])))
        out.append(theorem(n['gives-member'],
                           'forall p q w u. not (w = u in %s(p, q) at %d)' % (gives, j),
                           ['intro p q w u member', 'invert member']
                           + cases('exact %s[p, q] member1' % n['gives-type'],
                                   'exact %s[p, q, w, u] member1' % (p or n)['gives-member'])))
    return '\n\n'.join(out)


# Facts of a single level j, in level.template: names end with the level,
# but for those that lifted.px states at level 0.

AT_ZERO = {'everything_is_a_type', 'any_two_trees_are_equal_in_everything', 'lying_low_is_a_type'}


def level_name(base, j):
    if j == 0 and base in AT_ZERO:
        return base
    return base + '_at_level_' + WORDS[j]


def at_level(j):
    lines = []
    for line in (HERE / 'level.template').read_text().split('\n'):
        if line.startswith('«+»'):
            if j == 0:
                continue
            line = line[3:]
        elif line.startswith('«0»'):
            if j > 0:
                continue
            line = line[3:]
        lines.append(line)
    text = '\n'.join(lines).replace('«j»', str(j))
    text = re.sub(r'\b(\w+)@j\b', lambda m: level_name(m.group(1), j), text)
    return re.sub(r'\b(\w+)@p\b', lambda m: level_name(m.group(1), j - 1), text).strip('\n')


def fill(template, k):
    """A template at level k over level k-1."""
    j = k - 1
    text = (HERE / template).read_text()
    first = 1 if k == 2 else k
    text = text.replace('«NOTHING»', '\n\n'.join(nothing_below(i) for i in range(first, k + 1)))
    first = 0 if k == 2 else j
    text = text.replace('«LEVELS»', '\n\n'.join(at_level(i) for i in range(first, j + 1)))
    text = text.replace('«lying-low@J»', level_name('lying_low_is_a_type', j))
    text = text.replace('«everything-equal@J»', level_name('any_two_trees_are_equal_in_everything', j))
    pairs = {'KJ': (k, j), 'JI': (j, j - 1)}
    text = re.sub(r'«([a-z-]+)@(KJ|JI)»', lambda m: nothing_names(*pairs[m.group(2)])[m.group(1)], text)
    for mark, value in [('«K»', str(k)), ('«J»', str(j)), ('«WK»', WORDS[k]), ('«WJ»', WORDS[j])]:
        text = text.replace(mark, value)
    text = MARKED.sub(lambda m: rename(m.group(1), k if m.group(2) == 'K' else j), text)
    if '«' in text:
        raise SystemExit('%s: unknown mark near %s' % (template, text[text.index('«'):][:40]))
    return text.strip('\n')


def descent(i):
    """The theorem taking induction at level i along an order to level i-1
    along the terms over it."""
    if i == 1:
        return 'induction_at_level_one_along_the_indices_gives_induction_along_the_terms'
    return ('induction_at_level_%s_along_the_indices_gives_induction_at_level_%s_along_the_terms'
            % (WORDS[i], WORDS[i - 1]))


def tower(stem, base, height):
    """The programs of a tower: a test and a comparison."""
    if height == 0:
        return base
    w = WORDS[height].capitalize()
    return '%sTower%s()' % (stem, w), '%sTowerOrder%s()' % (stem, w)


def tower_notations(stem, base, heights):
    out = []
    for h in heights:
        m, l = tower(stem, base, h - 1)
        m2, l2 = tower(stem, base, h)
        out.append('notation %s := phiTerms(%s, %s)' % (m2, m, l))
        out.append('notation %s := phiTermOrder(%s, %s)' % (l2, m, l))
    return '\n\n'.join(out)


def down(k, start):
    """Steps from along<k> (induction at level k along order0, linear0)
    down to along0, at level 0 along the terms k times over."""
    steps = list(start)
    for i in range(k, 0, -1):
        d = k - i
        steps.append('have along%d := %s\n    order%d linear%d along%d' % (i - 1, descent(i), d, d, i))
        if i > 1:
            steps.append('have order%d := the_terms_are_an_order order%d linear%d' % (d + 1, d, d))
            steps.append('have linear%d := the_terms_are_linearly_ordered order%d linear%d' % (d + 1, d, d))
    steps.append('exact along0')
    return steps


TOWERS = """\
-- The towers: epsilonTowerN() tests for the terms of the Veblen function
-- taken N times over the notations below ε₀ (phiTerms, phi.px), and
-- epsilonTowerOrderN() compares them; omegaTowerN() and omegaTowerOrderN()
-- the same over the numbers. Outside the language, as a claim about the
-- intended order types only: the terms over an order of type α stand for
-- the ordinals below φ(α, 0), so epsilonTowerN() is of type γ_N, where
-- γ_0 = ε₀ and γ_(n+1) = φ(γ_n, 0), and omegaTowerN() of type δ_N, where
-- δ_0 = ω and δ_(n+1) = φ(δ_n, 0); γ_N < δ_(N+1), and both approach Γ₀,
-- their supremum.
--
-- Each file phiN proves the two theorems below for its own N. That
-- induction for the families of level 0 holds along every tower is a
-- formula of level 0 (the height a tree, the tower made by a program),
-- but these proofs give no proof of it: the one for height N speaks of
-- propositions of level N, and a level is a numeral in a predicate, which
-- no formula can quantify over. So there is a theorem for each level, and
-- none for all.
"""


def towers(k):
    """Induction at level 0 along the towers that k levels reach."""
    w = WORDS[k]
    eps = ('epsilon', ('isOrdinal', 'precedes'))
    omega = ('omega', ('isNumber', 'numberBelow'))
    new = [1, 2] if k == 2 else [k]
    notations = tower_notations(*eps, new) + '\n\n' + tower_notations(*omega, [h + 1 for h in new] if k > 2
                                                                         else [1, 2, 3])
    over_epsilon = theorem(
        'transfinite_induction_up_to_the_%s_fold_phi_tower_over_epsilon_zero' % w,
        'inductionAlong(%s, %s)' % tower(*eps, k),
        down(k, ['have order0 := the_notations_below_epsilon_zero_are_an_order',
                 'have linear0 := the_notations_below_epsilon_zero_are_linearly_ordered',
                 'have along%d := %s'
                 % (k, rename('induction_along_the_notations_below_epsilon_zero_at_level_one', k))]))
    over_omega = theorem(
        'transfinite_induction_up_to_the_%s_fold_phi_tower_over_omega' % WORDS[k + 1],
        'inductionAlong(%s, %s)' % tower(*omega, k + 1),
        down(k, ['have numbers := the_numbers_are_an_order',
                 'have numbersLinear := the_numbers_are_linearly_ordered',
                 'have along%d := %s[isNumber]\n    numbers numbersLinear'
                 % (k, rename('induction_at_level_one_along_the_terms_over_numbers', k)),
                 'have order0 := the_terms_are_an_order numbers numbersLinear',
                 'have linear0 := the_terms_are_linearly_ordered numbers numbersLinear']))
    made = [instance(*eps, k, over_epsilon), instance(*omega, k + 1, over_omega)]
    return (TOWERS + '\n' + notations + '\n\n'
            + '-- Induction for every family of propositions of level 0 along the\n'
            '-- tower of height %d over the notations below ε₀: from induction at\n'
            '-- level %d up to ε₀, each level down through the Veblen function once\n'
            '-- more.\n' % (k, k)
            + over_epsilon
            + '\n\n-- The same along the tower of height %d over the numbers: along the\n'
            '-- terms over the numbers induction holds at level %d by induction on the\n'
            '-- numbers alone.\n' % (k + 1, k)
            + over_omega
            + '\n\n-- The same of the towers made by phiTowerOf (towers.px): instances of\n'
            '-- inductiveAlongEveryTower, which no level proves for every height.\n'
            + '\n\n'.join(made))


def instance(stem, base, height, proved):
    """That the tower of the height made by phiTowerOf is inductive."""
    m, l = base
    tm, tl = tower(stem, base, height)
    name = proved.split()[1]
    over = 'epsilon_zero' if stem == 'epsilon' else 'omega'
    made = 'returns2(phiTowerOf, [%s, %s], [%s]' % (m, l, ', '.join(['S'] * height))
    return theorem(
        'the_tower_of_height_%s_over_%s_is_inductive' % (WORDS[height], over),
        'forall m l. %s, [m, l]) -> inductionAlong(m, l)' % made,
        ['intro m l made',
         'have computed :\n    %s, [%s, %s]) {\n    evaluate\n  }' % (made, tm, tl),
         'have same := evaluates_one_value made computed',
         'cases same as [isM isL]',
         'rewrite isM',
         'rewrite isL',
         'exact %s' % name])


def header(k, about):
    lines = textwrap.wrap(about, 72)
    return ''.join('-- %s\n' % line for line in lines) + (
        '--\n-- Written by generate.py at level %d; edit the templates or the\n'
        '-- theories of level 1, not this file.\n' % k)


def tidy(text):
    return re.sub(r'\n{3,}', '\n\n', text).strip('\n') + '\n'


def write_level(k):
    w, j = WORDS[k], k - 1
    below = 'phi' + WORDS[j] if j >= 2 else '../phijumpshigh'
    files = {
        'lifted': header(k, 'Propositions at level %d, and what they can say of level %d.' % (k, j))
        + '\nimport %s\n\n' % below + fill('lifted.template', k),
        'induction': header(k, 'Transfinite induction up to ε₀ for the families of level %d '
                            '(inductionhigh.px).' % k)
        + '\nimport lifted%s\n\n' % w + transcribe('inductionhigh', k),
        'jumps': header(k, 'Induction along an order and the lists of an order at level %d '
                        '(orderhigh.px, jumpshigh.px).' % k)
        + '\nimport induction%s\n\n' % w + transcribe('orderhigh', k, only=ORDERHIGH)
        + '\n\n' + transcribe('jumpshigh', k),
        'phijumps': header(k, 'The jumps of the Veblen hierarchy at level %d (phijumpshigh.px).' % k)
        + '\nimport jumps%s\n\n' % w + transcribe('phijumpshigh', k, dropped=PHIJUMPS_DROPPED),
        'phi': header(k, 'Induction at level %d along the terms of the Veblen function from induction '
                      'at level %d along the indices.' % (j, k))
        + '\nimport phijumps%s\nimport ../towers\n\n' % w + fill('mirror.template', k) + '\n\n' + fill('phi.template', k)
        + '\n\n' + towers(k),
    }
    for stem, text in files.items():
        (HERE / (stem + w + '.px')).write_text(tidy(text))
        print('wrote', stem + w + '.px')


def main():
    for arg in sys.argv[1:]:
        k = int(arg)
        if k < 2 or k >= len(WORDS):
            raise SystemExit('a level from 2 to %d' % (len(WORDS) - 1))
        for i in range(2, k + 1):
            if i == k or not (HERE / ('phi' + WORDS[i] + '.px')).exists():
                write_level(i)


if __name__ == '__main__':
    main()
