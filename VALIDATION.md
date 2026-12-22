# Verification

[Illustrated report](note.pdf) · [Main theorem](Dissections.lean) · [Audit](Audit.lean)

## Run

Use Python 3.12 and [Lean 4.36.0](lean-toolchain). The first build fetches the dependencies pinned in [lake-manifest.json](lake-manifest.json).

```sh
./check.sh
```

This checks the five certificates, their generated Lean modules, the diagrams, 11 regression tests and several exact examples. It builds the project, audits 79 named theorems and [one separate four-point example](examples/Square.lean), then replays `Dissections` in a fresh kernel. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

To check the [export](Dissections.ndjson.xz) offline with the same Lean toolchain, without Lake or mathlib, run

```sh
python3 tools/kernels.py --input Dissections.ndjson.xz
```

The [driver](tools/kernels.py) checks the axiom inventory and theorem names, then runs `con-leche`, `con-ron`, `nanoda_bin`, `leanchecker`, `leanchecker-paranoid` and `lean4lean` on the same uncompressed proof. The four-point example is checked separately from this export.

Run `python3 tools/kernels.py` to rebuild the export from source. Its uncompressed SHA-256 in this release is `cdfb55e791aff369d01df53f2b4ce17e002fa8a62adc2b3a087871c49915ca0c`.

### Replay records

All six checkers accepted the export. All 103 submodules passed individual replay.

- [Clean build and fresh replay](checks/source.txt) · [Four-point proof](checks/example.txt) · [Exact distances](checks/square.txt)
- [One process per submodule](checks/submodules.txt) · [Reproduction script](tools/replay_modules.sh)
- [Offline export checks](checks/kernels.txt) with `con-leche` and `con-ron`
- [New export from source](checks/export.txt) with the other four checkers. Both exports have the digest above.

On macOS arm64, the optional batch command `lake env leanchecker --verbose Dissections` exited with status 139. The fresh replay passed. After `lake build`, `./tools/replay_modules.sh` checks all 103 submodules in separate processes.

## Geometry

[`connected_dissections`](Dissections.lean) concerns closed regular polygons of circumradius one in the real plane. A single isometry moves the whole part, with reflections allowed. The copies cover the polygon exactly, have disjoint interiors and have equal positive area. A connection at one vertex counts for the closed set.

| Prototype | Copies | Triangles per part | Closed components | Interior components | Segment bound |
|---|---:|---:|---:|---:|---:|
| [Pentagon](connected/Pentagon.json) | 4 | 175 | 1 | 91 | 44 |
| [Decagon](connected/DecagonPath.json) | 8 | 295 | 1 | 165 | 56 |
| [Dodecagon](connected/DodecagonPath.json) | 16 | 151 | 1 | 91 | 45 |
| [Decagon, smaller mesh](certificates/Decagon.json) | 8 | 31 | 9 | 24 | — |
| [Dodecagon, smaller mesh](certificates/Dodecagon.json) | 16 | 17 | 10 | 10 | — |

- [Lean](Dissections/Assembly.lean) proves coverage by [ray crossings](Dissections/Ray.lean) and [seam cancellation](Dissections/Seams.lean). [Triangle chains](Dissections/Routes.lean) bound the number of segments needed to join **any** two points in one connected part.
- [Python](tools/verify.py) independently checks exact containment, separation, area, seams and contacts. In each JSON file a prototype point `[a,b,c,e]` represents $((a+b\sqrt d)/D,\,s(c+e\sqrt d)/D)$, where $D$ is `den` and $s^2=(h_0+h_1\sqrt d)/g$. Display coordinates are rounded.
- [The route tool](tools/route.py) checks all 69,915 unordered pairs of distinct prototype triangles. For example, `python3 tools/route.py 10 184 268` returns an exact 56-segment path. Indices start at zero. No shortest-path or minimum-triangle claim is made.

## Dodecagon families

The same 16 placements work throughout. Let $L=(2-\sqrt3)/\sqrt6$.

- For [prescribed component counts](Dissections/Combined.lean), take integers $k\ge1$ and $b\ge k+90$. Each part can have exactly $k$ components and its interior exactly $b$. The $k-1$ small components can have any prescribed diameters in $(0,L/3)$, including repeats. For [an example](tools/islands.py) with five components and 95 interior components, run `python3 tools/islands.py 1/4 1/6 1/4 1/20`. The inputs are multiples of $L$.
- A fixed disk of radius $L/12$ can hold [any polygonal pattern](Dissections/Window.lean). Distinct patterns give noncongruent prototypes. Try `python3 tools/pattern.py --mask examples/heart.txt`.
- [Every finite metric space](Dissections/PathMetric.lean) embeds after uniform rescaling into path-connected prototypes under minimum Hausdorff distance over all plane isometries. The scale follows from compactness. A [separate construction](Dissections/ShapeMetric.lean) gives an explicit scale with isolated markers. Try `python3 tools/metric.py --align examples/square.csv`.

## Provenance

The pentagon uses the four motions of [dtq1997/pentagon-in-four](https://github.com/dtq1997/pentagon-in-four) and starts from its [prototype coordinates](https://github.com/dtq1997/pentagon-in-four/blob/9b802736f190112bbcd80068f9c21c062c77fad6/prototype.txt). The connected prototype is different. [The comparison](checks/reference.txt) uses a [separate exact check](tools/reference.py) of that file.

The [original discussion](https://chaoli.club/index.php/12478/0) and its [progress chart](https://chaoli.club/index.php/attachment/6b297cab01f79_6c905908-bbe1-416d-9b97-2fde440d74a9.png) motivated the decagon and dodecagon cases. [Search records](checks/search.txt) concern the two smaller meshes. The proofs use the final coordinates. We make no claim of priority or optimality.

## Figures

Open the downloaded `demo.html` locally. Choose **Trace a path** or select two points of one color. **Explore** opens the smaller meshes and the dodecagon families.

Regenerate the HTML and SVGs with `python3 tools/path_viewer.py`, `python3 tools/build_viewer.py` and `python3 tools/gallery.py`. The optional `--media` flag on the last command uses Playwright, Chrome and `img2webp`. `python3 tools/report.py --posters` uses Matplotlib, ReportLab and PyMuPDF.
