"""Negative tests for the independent checker, the sample generator and the axiom audit."""
from copy import deepcopy
from fractions import Fraction
import json
import unittest

from connected import CASES, ROOT, definitions

from audit import EXPECTED, check
from family import base, construct
from verify import verify
from metric import distances, realize
from pattern import picture, marks
from islands import construct as islands


class Regression(unittest.TestCase):
    def test_damaged_data(self):
        original = base()
        for path, replacement, message in [
            (('den',), 24.0, 'non-integer parameter'),
            (('prototype', 0, 0, 0), False, 'bad coordinate'),
            (('prototype', 0, 0), original['prototype'][0][1], 'degenerate prototype'),
            (('vertices', 1, 0), 1, 'incorrect angular step'),
            (('outline', 'top'), 5, 'wrong boundary order'),
            (('h', 0), 2, 'incorrect metric'),
            (('moves', 1, 'matrix', 0, 0), 1, 'non-isometry'),
            (('moves', 0, 'flip'), True, 'wrong orientation'),
            (('moves', 0, 'offset', 0), 1, 'wrong placement formula'),
            (('groups',), [2, 1] + original['groups'][2:], 'wrong grouping'),
            (('joins',), original['joins'][:-1], 'unmatched edge'),
        ]:
            with self.subTest(path=path):
                data = deepcopy(original)
                parent = data
                for part in path[:-1]:
                    parent = parent[part]
                parent[path[-1]] = replacement
                with self.assertRaisesRegex(ValueError, message):
                    verify(data)

    def test_attachment_order(self):
        for name in CASES.values():
            orig = json.loads((ROOT/'connected'/f'{name}.json').read_text())
            d = deepcopy(orig)
            d['walk'][0] = d['walk'][1]
            with self.assertRaisesRegex(ValueError, 'not a permutation'):
                list(definitions(name, d))
            d = deepcopy(orig)
            t = d['prototype']
            first = next(i for i, item in enumerate(t) if not any(p in item for p in t[0]))
            d['walk'] = [i for i in range(len(t)) if i not in (0,first)] + [0,first]
            with self.assertRaisesRegex(ValueError, 'misses a vertex'):
                list(definitions(name, d))

    def test_connected_claim(self):
        with self.assertRaisesRegex(ValueError, 'disconnected prototype'):
            verify(base(), connected=True)
        d = json.loads((ROOT/'connected'/'Pentagon.json').read_text())
        d['moves'][1]['offset'][2] += 1
        with self.assertRaisesRegex(ValueError, 'wrong placement formula'):
            verify(d, connected=True)

    def test_sizes(self):
        for bad, mode in [([], 'cap'), ([0], 'bands'), (['1/2'], 'bands'),
                          (['2/3'], 'cap'), (['1/3', '1/4'], 'cap'),
                          (['-1/7', '0'], 'cube'), (['1', '2'], 'cube')]:
            with self.subTest(scales=bad, mode=mode):
                with self.assertRaises(ValueError):
                    construct(bad, mode)
        self.assertEqual(construct(['1/4', '1/8', '1/4'], 'bands'),
                         construct([Fraction(1, 8), Fraction(1, 4)], 'bands'))
        data = construct(['1/8'], 'bands')
        data['family']['scales'][0] = '1/7'
        with self.assertRaisesRegex(ValueError, 'wrong component diameter'):
            verify(data)

    def test_cube(self):
        data = construct(['0', '1', '1'], 'cube')
        self.assertEqual(data['family']['scales'], ['1/12', '1/4', '3/8'])
        data['family']['coordinates'][1] = '1/2'
        with self.assertRaisesRegex(ValueError, 'wrong cube scales'):
            verify(data)

    def test_distance_input(self):
        for bad in [[[0, 1]], [[1]], [[0, 3], [2, 0]], [[0, 0], [0, 0]],
                    [[0, 1, 4], [1, 0, 2], [4, 2, 0]]]:
            with self.assertRaises(ValueError):
                distances(bad)
        self.assertEqual(realize([], lambda _: None)['certificates'], [])
        row = distances([['0', '0.25'], ['1/4', '0']])[0]
        self.assertEqual(row, [0, Fraction(1,4)])

    def test_mask(self):
        for bad in [[], [''], ['#', '..'], ['bad']]:
            with self.assertRaises(ValueError):
                picture(bad)
        for pattern, closed, inner in [
            (['.'], 10, 10), (['#'], 12, 12), (['#.', '.#'], 12, 14),
            (['###', '#.#', '###'], 14, 14), (['#.#', '.#.', '#.#'], 12, 20)
        ]:
            report = verify(picture(pattern))
            self.assertIn(f'{closed} closed components, {inner} interior', report)

    def test_marks(self):
        for v in (-1, '8/7'):
            with self.assertRaises(ValueError):
                marks([v])
        data = marks([0, 1])
        self.assertIn('14 closed components', verify(data))
        data['family']['coordinates'][1] = '1/2'
        with self.assertRaisesRegex(ValueError, 'wrong mark diameters'):
            verify(data)
        out = realize([[0, '1/4'], ['1/4', 0]], lambda _: None, align=True)
        self.assertEqual(out['hausdorff_in_circumradius'][0][1], '1/1179648')

    def test_island_range(self):
        for bad in ['0', '-1/500', '1/3', '5/14']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'must lie'):
                islands(['1/6', bad])

    def test_multiplicity_and_order(self):
        cert = islands(['1/5', '1/9', '1/5'])
        self.assertIn('4 closed components, 94 interior components', verify(cert))
        cert['family']['scales'][0] = '1/8'
        with self.assertRaisesRegex(ValueError, 'wrong island diameters'):
            verify(cert)
        cert['family']['scales'].pop()
        with self.assertRaisesRegex(ValueError, 'wrong number of interior components'):
            verify(cert)

    def test_missing_or_unexpected_axioms(self):
        with self.assertRaisesRegex(ValueError, 'Missing axiom report'):
            check('')
        rows = ["'Dissections.%s' depends on axioms: [propext, Quot.sound]" % name
                for name in sorted(EXPECTED)]
        rows[-1] = rows[-1].replace('Quot.sound', 'UnexpectedAssumption')
        with self.assertRaisesRegex(ValueError, 'Unexpected axioms'):
            check('\n'.join(rows))


if __name__ == '__main__':
    unittest.main()
