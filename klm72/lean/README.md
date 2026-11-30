# Lean 4 formalization (partial)

Two ingredients of the paper are formalized in Lean 4 with Mathlib, with no `sorry` and only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`KLM72/ZonotopeWindow.lean`](KLM72/ZonotopeWindow.lean): the algebraic core of Theorem W(b)
  (`ZonotopeWindow.zonotope_window_chain`, `zonotope_window_chain_inv`). For a unimodular system
  in a finite-dimensional real inner product space with positive weights, every `t` satisfying
  the window inequality admits a chain of flats with integrality failures at every step,
  ending where `t` vanishes. It includes relative unimodularity (`lattice_inter_flat`), facet
  normals from dual bases, Rayleigh monotonicity and the monotonicity of windows.
- [`KLM72/OctahedronPositivity.lean`](KLM72/OctahedronPositivity.lean): the octahedron positivity
  lemma (`OctahedronPositivity.octPhi_pos`). `g(w) = √w sin √w` is strictly concave on `[0, π²]`,
  and its second divided difference is negative on the whole closed region (coinciding points
  included), so `Φ > 0`.

Not formalized: the identification of `Φ` with the Fourier transform of the octahedron, the volume
identity of Theorem W(a), the polytope side (faces of the zonotope ↔ flats), the analytic results of
Greenfeld–Lev and Lev–Matolcsi, the classification of four-dimensional parallelohedra, and the
computer-assisted part (which is checked separately; see `../code/`).

Build (Lean `v4.36.0-rc2`, Mathlib pinned in `lakefile.toml`):

```bash
lake exe cache get
lake build
```

These files were developed and compiled inside a larger project with the same toolchain and Mathlib
revision. License: MIT (see `../code/LICENSE`).
