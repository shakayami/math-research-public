# KLM Problem 7.2, n = 4: computer-assisted part

Certified computation for the last 16 types `A = Vor(D₄) + Z(U)` (no orthogonal triple in `U`,
`|U| ≥ 2`) in the paper (`../paper/main.pdf`)
(Section 6). It shows that no `t ∈ 2W ∖ 0` satisfies all failure conditions of the chains
(depth 1, rectangles, and the non-centrally-symmetric chains of Lemma H*), for every `ω > 0`.

- `certall.py` (with `par.py` exact affine pieces, `forms.py` failure-condition forms, `kill.py`
  W2 certificates, `adm2.pkl` the admissible `U`): case enumeration; every pruning and every
  leaf is closed by an exact rational certificate (Farkas multipliers, s-rule, slab LP, W2 with
  an exact PSD test). Floating-point LP is used only to propose certificates. It writes
  `certs/certs_<k>.jsonl` (72 MB in total, not committed).
- `check_certs.py`: independent checker (Python standard library and `Fraction` only; imports
  nothing from the generator). It re-derives the domain constraints and the failure forms from
  the facet geometry, re-walks the case tree to check exhaustiveness, and verifies every
  certificate exactly.
- `mutate_test.py`: negative control (corrupted certificates are rejected).

Reproduce (about 25 minutes to generate, 2 minutes to check):

```bash
mkdir -p certs
for k in $(seq 0 15); do uv run --no-project --with numpy --with scipy python certall.py $k; done
uv run --no-project python -I check_certs.py $(ls certs/certs_*.jsonl | sort -V)
```

Results (2026-12-01): all 16 types `PASS`, about 330,000 Farkas certificates checked; leaf counts
match the original run and an independent rerun. The checker does not verify the analytic lemmas
themselves (Lemma H*, slab lemma, W2 inequality, s-rule); these are proved in the note and were
reviewed independently.

`enum2.py` recomputes the 35 admissible orbits of segment sets `U` (no frame) under `W(F₄)` and
compares them with `adm2.pkl` (`uv run --no-project --with numpy --with scipy python -I enum2.py`).

License: MIT (see `LICENSE`).
