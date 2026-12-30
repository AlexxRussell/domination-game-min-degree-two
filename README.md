# Counterexamples to the minimum-degree-two 1/2-conjecture for the domination game

Author: Alexander J. D. Russell (ORCID `0009-0005-1759-4460`)
Date: 30 December 2026

This repository accompanies the paper *Counterexamples to the minimum-degree-two 1/2-conjecture for the domination game*, which refutes Conjecture 1.2 of Bujtas, Irsic, and Klavzar (*European J. Combin.* 101 (2022), 103467, `arXiv:2010.14273`; formalized as `half_conjecture_min_degree_two` in `FormalConjectures/Arxiv/2010.14273/DominationGame.lean`).

## Main Results

1. **Computer-free, edge-minimal family (`t * F_3`, `t >= 2`):** Order `19t`, minimum degree `2`, maximum degree `3`, with `gamma_g(t * F_3) >= 10t > ceil(19t / 2)`. At `t = 2`, `F_3 U F_3` has order `38` and exact game domination number `gamma_g = gamma_g' = 20 > 19`.
2. **Computer-free, connected family (`G_{25t}`, `t >= 2`):** Order `25t`, connected, minimum degree `2`, maximum degree `4`, with `gamma_g(G_{25t}) >= 13t > ceil(25t / 2)`. At `t = 2`, `G_{50}` has order `50` and exact value `gamma_g(G_{50}) = 26 > 25`.
3. **Smaller subcubic ratio `7/13` (`k * H`, `k >= 1`):** A 2-connected girth-5 graph `H` of order `13` and minimum degree `2` satisfying `gamma_g(k * H) = gamma_g'(k * H) = 7k`. At `k = 2`, `H U H` has order `26`, minimum degree `2`, maximum degree `3`, and exact value `gamma_g = gamma_g' = 14 > 13`, certified by a 9-row, 106-reply Staller strategy table.

None of these counterexamples contains a Hamiltonian path, so Rall's 1/2-conjecture for traceable graphs remains open.

## Repository Contents

- `paper/domination-game-min-degree-two.pdf`, `.tex`, `.log`: manuscript in `amsart` format (compiled with Tectonic).
- `lean/`: standalone, Mathlib-free Lean `v4.37.1` `module`-mode formalization (4 modules, 2,797 lines):
  - `DomGame/Defs.lean`: exact `gameValue` and `gameDominationNumber`, Continuation Principle, predominated-edge elimination, Klein-4 automorphism interface, and disjoint-union lower-bound additivity.
  - `DomGame/H13.lean`: 13-vertex graph `H`, Klein-4 automorphisms, and kernel-checked 9-row strategy table (106 replies).
  - `DomGame/Arms.lean`: three-phase lower-bound invariant for `F_k`, `t * F_3`, and connected `G_{25t}` (`t >= 2`).
  - `AuditDomGame.lean`: unfolded specifications, sanity checks (`gamma_g(K_3) = 1`, `gamma_g(C_5) = 3`), and `#print axioms` audit (strictly `propext`, `Classical.choice`, `Quot.sound`).
  - Verified by `leanchecker -v --fresh AuditDomGame` (exit `0`) and `nanoda_bin` (`Checked 3227 declarations with no errors`).
- `verify/check.py` and `verify/report.json`: deterministic Python (stdlib only, no bare `assert` statements) verifier checking all graph invariants, pass-game `(A, B, C, F)` values, direct no-pass minimax on `H U H`, and the 9-row response table.
- `domination-game-min-degree-two_supplement.zip` and `SHA256SUMS`: reproducible source archive and checksums.

## Reproduction

```sh
# 1. Python independent verification (produces identical output with or without -O)
python3 -B verify/check.py
python3 -B -O verify/check.py

# 2. Lean v4.37.1 build, axioms, and leanchecker --fresh replay
bash lean/build.sh

# 3. Independent nanoda_bin kernel crosscheck (if installed)
bash lean/crosscheck.sh
```

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author, and all main theorems are formally verified in stock Lean `v4.37.1` with independent replay by `leanchecker` and `nanoda_bin`.

## License

Dual license (see `LICENSE`): CC-BY-4.0 for the manuscript and documentation; MIT for the original Lean formalizations and verification scripts.

**Zenodo DOI:** [`10.5281/zenodo.25807436`](https://doi.org/10.5281/zenodo.25807436)
