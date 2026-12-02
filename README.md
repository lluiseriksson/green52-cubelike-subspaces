# Cubelike Graph Duality, Exact Small-Complement Bounds, and Subspace Codimension for Ben Green's Open Problem 52

[![Lean 4 Verification](https://github.com/lluiseriksson/green52-cubelike-subspaces/actions/workflows/lean_verify.yml/badge.svg)](https://github.com/lluiseriksson/green52-cubelike-subspaces/actions/workflows/lean_verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**License:** MIT  
**Toolchain:** Lean 4.31.0 + Mathlib (`v4.31.0`), 0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Overview

Ben Green's Open Problem 52 (*100 Open Problems*, 2024; updated 2025) asks whether every subset $A \subseteq \mathbb{F}_2^n$ admitting an additive complement $S$ of size $|S| = K$ ($A + S = \mathbb{F}_2^n$) must contain a coset of codimension $O_K(1)$ in its sumset $2A = A + A$. In 2025, Kaave Hosseini and Ryan Alweiss independently disproved the stronger $O(\log K)$ variant via Hamming balls of radius $n/2 - \sqrt{n}$ with $|S| = O(n)$, showing that any universal codimension bound must grow at least as $\Omega(\sqrt{K})$.

This repository provides a complete, machine-verified Lean 4.31.0 formalization of six structural theorems bridging Ben Green's Problem 52 (and Problem 53), cubelike graph coloring (Payan 1992), combinatorial discrepancy, finite symplectic radical duality, and cographic snark theory, together with an independent exact rational + CaDiCaL SAT verification suite.

## Formalized Theorems (Lean 4.31.0 + Mathlib)

| Module | Main Formalized Theorems | Summary |
| --- | --- | --- |
| [`Green52/CubelikeDuality.lean`](Green52/CubelikeDuality.lean) | `cubelikeColorable_of_additiveComplement`, `sumset_contains_subspace_iff_hasIndepSubspace`, `cubelike_transversal_lift` | Exact equivalence between additive complements of size $K$ and $K$-colorable cubelike graphs $\mathrm{Cay}(\mathbb{F}_2^n, (A+A)^c)$, plus the converse transversal lift for $K = 2^r$. |
| [`Green52/SmallComplement.lean`](Green52/SmallComplement.lean) | `half_density_sumset_hyperplane`, `card_ge_half_of_complement_le_three`, `green52_of_card_le_three`, `green52_affine_of_card_le_three`, `green53_of_two_parts` | Elementary sharp resolution of Green #52 for $K \le 3$ (linear subspace of codimension $\le 1$) and Green #53 for $K = 2$ (codimension $\le 1$). |
| [`Green52/SymmetricDiscrepancy.lean`](Green52/SymmetricDiscrepancy.lean) | `exists_bfs_zero_sum`, `exists_balanced_point_deterministic`, `exists_balanced_point_hoeffding`, `hamming_sphere_sumset`, `green52_symmetric_deterministic`, `green52_symmetric_sublinear`, `covering_radius_four_centers` | Resolution of Green #52 for all translated permutation-invariant sets with codimension $\le \min(K, \lfloor\sqrt{2K\ln(2K)}\rfloor) + 1$ (matching Hosseini–Alweiss's $\Omega(\sqrt{K})$ lower bound up to $\sqrt{\log K}$), plus the sharp $K = 4$ covering radius bound $\rho(S) \ge n/2 - 1$. |
| [`Green52/QuadraticAndCographic.lean`](Green52/QuadraticAndCographic.lean) | `quadratic_four_coloring_hasIndepSubspaceCodim2`, `tait_coloring_of_cographic_four_colorable` | Every quadratic 4-coloring $(g, h) : \mathbb{F}_2^m \to \mathbb{F}_2^2$ admits a codimension-2 independent subspace in all dimensions $m$ (via exact radical duality); every cographic cubelike graph of a cubic graph is 4-colorable iff the graph admits a proper 3-edge-coloring. |
| [`Green52/SpectralBarrier.lean`](Green52/SpectralBarrier.lean) | `subspace_contains_high_weight_vector`, `high_weight_blocks_codim`, `hamming_ball_spectral_certificate`, `spectral_barrier_n9_d2` | Universal subspace-weight blocking theorem and exact Fourier/fractional-chromatic barrier at $n = 9, d = 2$: $\mathrm{Cay}(\mathbb{F}_2^9, \{\mathrm{wt} \ge 7\})$ satisfies all second-order Fourier/Delsarte constraints of a 4-coloring with strict margin ($w(0) = 65/256 > 1/4$, $\chi_f = 256/65 < 4$), yet blocks every codimension-2 subspace ($\chi_{\mathrm{lin}} \ge 8$) and admits no 4-translate ball covering. |
| [`Green52/CheckAxioms.lean`](Green52/CheckAxioms.lean) | `#print axioms` on all 21 main theorems | Confirms standard axioms `[propext, Classical.choice, Quot.sound]` only. |

## Independent Python & SAT Certificates

[`scripts/verify_green52_results.py`](scripts/verify_green52_results.py) independently verifies:
- Exact rational (`fractions.Fraction`) Walsh–Hadamard verification of the $n = 9, d = 2$ spectral barrier ($|B(0, 3)| = 130$, $w(0) = 65/256$, $F(z) \ge 0$ everywhere, $F(z) = 0$ on all 46 vectors of weight $\ge 7$).
- Exhaustive 256-case check of the $K = 4$ parity-atom discrepancy bounds (sharp one-sided $= 2$, sharp two-sided $= 3$).
- Petersen snark cographic cubelike graph on $\mathbb{F}_2^6$ ($|B| = 15$): blocks all 651 codimension-2 subspaces ($\chi_{\mathrm{lin}} = 8$) while $\chi = 6$.
- Exact CaDiCaL SAT exhaustion proving every 4-colorable cubelike graph on $\mathbb{F}_2^4$ and $\mathbb{F}_2^5$ admits a codimension-2 independent subspace, and every $A \subseteq \mathbb{F}_2^n$ ($n \le 6$) with $|S| = 4$ and $A + S = \mathbb{F}_2^n$ contains a codimension-2 linear subspace in $A + A$.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean Green52/CheckAxioms.lean
python3 scripts/verify_green52_results.py
```

## AI Assistance Disclosure

Formalization, proof search, and verification engineering were carried out with Google Antigravity AI assistance. Every theorem listed above is mechanically checked by the Lean 4.31.0 kernel without unverified axioms or `sorry`.
