# Problem 7.2 of Kolountzakis–Lev–Matolcsi: zonotopes and dimension four

Problem 7.2 of [Kolountzakis–Lev–Matolcsi, *Spectral sets and weak tiling*](https://arxiv.org/abs/2209.04540)
asks: if `A ⊂ ℝⁿ` is a convex body, `B ⊂ ℝᵐ` is a bounded measurable set, and `A × B` is spectral,
must `B` be spectral? It was known for `n = 1, 2` (Greenfeld–Lev) and `n = 3` (K. Kitamura, Lean proof).

**Results** (see [`paper/main.pdf`](paper/main.pdf)):

- **Theorem A.** The answer is yes whenever `A` is a zonotope, in every dimension `n`.
- **Theorem B.** The answer is yes in dimension `n = 4`.

The proofs extend the dual-Voronoi "window" idea of Kitamura's three-dimensional proof. Theorem A is
pure linear algebra on top of the Greenfeld–Lev window theorem. Theorem B uses the classification of
the 52 four-dimensional parallelohedra (Delone, Shtogrin, Deza–Grishukhin), hand proofs for most
types, and an exact computer-assisted proof for 9 types.

| Path | Contents | License |
|---|---|---|
| [`paper/`](paper/) | manuscript (LaTeX source and PDF, 27 pages) | CC BY 4.0 |
| [`code/`](code/) | certificate generator, independent checker, enumeration script | MIT |
| [`lean/`](lean/) | Lean 4 formalization of two ingredients (Theorem W core, octahedron lemma), no `sorry` | MIT |

**Status and how this was produced.** This work was produced with substantial AI assistance (Claude,
by Anthropic): the proofs, the manuscript and the code were written by AI agents and checked by
independent AI reviews (several adversarial reviews of the arguments and of the code) and by exact
rational computation, re-run independently, with a separate certificate checker that uses only the
Python standard library. It has **not** been refereed by human experts. Only two ingredients are formalized in Lean (see
[`lean/`](lean/)); the full theorems are not. Corrections and comments are welcome via GitHub issues.
