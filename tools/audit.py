"""Show the public statements and fail closed on unexpected proof dependencies."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = {
    'dodecagon_continuum', 'dodecagon_prescribed_diameters', 'dodecagon_many_components', 'cutoff_pos',
    'dodecagon_exact', 'dodecagon_every_count', 'dodecagon_recoverable', 'dodecagon_isometric_cubes',
    'dodecagon_finite_metric', 'dodecagon_window', 'dodecagon_arbitrary_pattern',
    'dodecagon_shape_cubes', 'dodecagon_shape_metric',
    'decagon_in_eight', 'dodecagon_in_sixteen',
    'decagon_triangles', 'dodecagon_triangles',
    'distinct_vertices', 'unit_radius', 'extreme_vertices', 'equal_chords',
} | {base + '.' + item for base in ['Decagon', 'Dodecagon']
     for item in ['tiling', 'part_components', 'part_closed_components', 'placement', 'part_area']}
EXPECTED |= {'Dodecagon.Family.' + item for item in
             ['area', 'exchange', 'tiling', 'minimum', 'parameter_unique', 'variation', 'part_components', 'part_closed_components']}
EXPECTED |= {'pentagon_in_four', 'pentagon_triangles', 'pentagon_connected',
             'dodecagon_connected', 'dodecagon_connected_triangles', 'Pentagon.placement'}
EXPECTED |= {base + '.' + item for base in ['Pentagon', 'DodecagonPath']
             for item in ['tiling', 'part_mesh', 'part_path', 'part_components',
                          'part_closed_components', 'part_area']}
EXPECTED |= {'decagon_connected', 'decagon_connected_triangles', 'connected_dissections',
             'DecagonPath.placement', 'Pentagon.part_routes', 'DodecagonPath.part_routes'}
EXPECTED |= {'DecagonPath.' + item for item in
             ['tiling', 'part_mesh', 'part_path', 'part_components',
              'part_closed_components', 'part_area', 'part_routes']}
EXPECTED |= {'dodecagon_islands', 'islandLimit_pos', 'dodecagon_multiplicities', 'dodecagon_all_positive_counts'}
EXPECTED |= {'dodecagon_path_cubes', 'dodecagon_path_metric', 'dodecagon_prescribed_cubes', 'dodecagon_prescribed_counts', 'dodecagon_component_pairs'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(text):
    found = {}
    for name, names in re.findall(r"'Dissections\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        found[name] = {s.strip() for s in names.split(',') if s.strip()}
    for name in sorted(EXPECTED):
        if name not in found:
            raise ValueError('Missing axiom report for ' + name)
        extra = found[name] - ALLOWED
        if extra:
            raise ValueError('Unexpected axioms for ' + name + ' ' + repr(extra))
    print(f'Checked the axiom lists of {len(EXPECTED)} declarations.')


if __name__ == '__main__':
    proc = subprocess.run(['lake', 'env', 'lean', 'Audit.lean'], cwd=ROOT,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.write(proc.stdout)
    proc.check_returncode()
    check(proc.stdout)

    sample = subprocess.run(['lake', 'env', 'lean', 'examples/Square.lean'], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.write(sample.stdout)
    sample.check_returncode()
    found = re.findall(r"'DistanceExample\.verified' depends on axioms:\s*\[([^\]]*)\]", sample.stdout)
    if len(found) != 1 or {s.strip() for s in found[0].split(',')} != ALLOWED:
        raise ValueError('Unexpected or missing axioms for the concrete table proof')
    print('Checked the additional example DistanceExample.verified.')
