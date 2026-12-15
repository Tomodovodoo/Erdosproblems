# Independence in penny graphs

[Paper (PDF)](paper/penny_bounds.pdf) · [LaTeX source](paper/penny_bounds.tex) · [Lean statement](Challenge.lean) · [Lean proof](Solution.lean) · [Erdős problem 1066](https://www.erdosproblems.com/1066)

Place $n$ points in the plane at pairwise distances at least one. Join two
points exactly when they are one unit apart. Let $g(n)$ be the minimum
independence number of the resulting graphs. We prove

$$
\frac{5-\sqrt5}{10} \le \lim_{n\to\infty} \frac{g(n)}{n} \le \frac{69}{221}
= \frac5{16}-\frac1{3536}.
$$

The finite lower bound is $g(n) \ge \lceil pn\rceil$, where
$p=(5-\sqrt5)/10$. The paper couples random selections along rows to
give every vertex inclusion probability $p$. The formal result concerns
the size guarantee and the limiting ratio. The stronger probabilistic
claim is a separate part of the paper.

For the upper bound we construct a periodic packing with 442 sites per cell.
Its trimmed $M\times M$ patches have exactly $442M^2-3M$ sites and
independence number $138M^2$. The upper bound applies to every independent
set in a patch, including sets with no periodicity. The exact limiting
constant remains open.

## Check the formal proof

The root is a single Lake project. With [elan](https://github.com/leanprover/elan)
installed, run these shell commands from the repository root. The toolchain selects
Lean 4.35.0-rc2 and the manifest fixes Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean --stdin < checks/axioms.txt
python3 checks/compare.py
```

The axiom check prints the dependencies of 13 declarations. The last
command needs Python 3 and Linux with working `bubblewrap`. It runs Lake Comparator
with the bundled NanoDa and con-ron checkers, using a temporary configuration
as in the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh).
The committed [configuration](comparator.json) lists the statements to compare.
The `definition_names` list is empty because both modules fully define `distance`
and `g`. Comparator checks these definitions through the theorem statements.
Only the independent Challenge contains intentional proof holes. The Solution
imports the proof modules and proves the same statements. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The two definitions and three compared theorems use the namespace `Erdos1066`.

- `distance` and `g`, the Euclidean metric and the extremal guarantee.
- `lower`, the finite lower bound.
- `upper`, existence of the limit and the strict improvement over $5/16$.
- `bounds`, the two inequalities for the same limit.

[Penny.sharp_patches](Penny/Upper/Limit.lean) gives the exact patch counts.
See [Penny/Lower](Penny/Lower) for the lower-bound argument.

All three theorems passed local Comparator verification with the Lean
kernel, NanoDa and con-ron. The latter accepted 14,737 declarations.
Each of the three theorems depends on exactly the three standard axioms
listed above.

### Optional cross-checks

After `lake build`, run `lake env lean checks/GraphForm.lean`. This
[additional proof](checks/GraphForm.lean) identifies `g` with the guarantee
defined using Mathlib's `SimpleGraph.indepNum` on finite subsets of the
Euclidean plane. It transfers both bounds to this formulation. The file
imports the Solution and is outside the three Comparator statements.

To repeat the build, axiom checks and graph proof on Lean 4.28.0, run
`python3 checks/replay_428.py`. The [replay script](checks/replay_428.py)
copies the project sources into `.lake/replay_428` and uses the
[original dependency lock](checks/mathlib-428.json). It leaves the root
toolchain and manifest unchanged. With a matching local dependency cache,
pass `--packages-dir /path/to/.lake/packages`. Comparator runs on the
root toolchain only.

## Reproduce the finite checks

Use Python 3.10 or later with assertions enabled. These commands use only
the standard library. The Lean proof does not run the scripts or assume
their output.

```sh
python3 checks/verify_rows.py
python3 checks/verify_69_221.py
python3 checks/audit.py
```

[verify_rows.py](checks/verify_rows.py) checks stationarity, the two conditional
transitions and all four extremal starting laws of the row coupling. It
checks the local algebra only. The geometry and the global construction
are separate arguments.

[verify_69_221.py](checks/verify_69_221.py) reconstructs the seven block types,
checks the vertex folds and weighted inequalities, assembles the cell and
proves separation using exact algebraic comparisons. It finds 1,027 unit
contacts per cell and checks the 138 marked sites.

[audit.py](checks/audit.py) starts independently from [data442.txt](checks/data442.txt).
It bounds the lattice shifts by determinant estimates, verifies distances by
integer arithmetic and computes local independence numbers by vertex deletion.
The Lean proof uses its own [coordinates](Penny/Upper/Coordinates.lean) and
[branching and clique certificates](Penny/Upper/Local.lean).

### Integer data format

The header gives the number of sites, the common denominator and the number
of blocks. The next two lines encode the periods, followed by one line per
site. Each line contains eight integers for $x+i\sqrt{3}y$. The first four
are the coefficients of $x$ and the last four those of $y$ in the basis
$1,\sqrt{33},\sqrt{321},\sqrt{33\cdot321}$, before division by 2808.

Each block starts with `a b k`, followed by one line of `a` ordinary site
indices and then `b` lines of the form `h m n c`. Indices start at zero.
The shared site is site `h` translated by $mu+nv$ for the two periods $u,v$.
Its auxiliary edge goes to ordinary site `c`. The claimed local independence
number is `k`.

## Build the paper

```sh
cd paper
pdflatex -halt-on-error penny_bounds.tex
pdflatex -halt-on-error penny_bounds.tex
```

## Provenance

Tom de Groot directed the project. AI agents contributed to the mathematics,
Lean development, calculations and manuscript. [formalization.yaml](formalization.yaml)
records the sources, automation and review status.

## License

This repository is licensed under the [Apache License, Version 2.0](LICENSE)
(SPDX identifier `Apache-2.0`).
