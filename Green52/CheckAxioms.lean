/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Green52

/-!
# Axiom Verification Audit

Prints all axioms used by the main theorems in `Green52`.
Only standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`)
are permitted; `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` must be absent.
-/

#print axioms Green52.cubelikeColorable_of_additiveComplement
#print axioms Green52.sumset_contains_subspace_iff_hasIndepSubspace
#print axioms Green52.cubelike_transversal_lift
#print axioms Green52.half_density_sumset_hyperplane
#print axioms Green52.card_ge_half_of_complement_le_three
#print axioms Green52.green52_of_card_le_three
#print axioms Green52.green52_affine_of_card_le_three
#print axioms Green52.green53_of_two_parts
#print axioms Green52.exists_bfs_zero_sum
#print axioms Green52.exists_balanced_point_deterministic
#print axioms Green52.exists_balanced_point_hoeffding
#print axioms Green52.hamming_sphere_sumset
#print axioms Green52.green52_symmetric_deterministic
#print axioms Green52.green52_symmetric_sublinear
#print axioms Green52.covering_radius_four_centers
#print axioms Green52.quadratic_four_coloring_hasIndepSubspaceCodim2
#print axioms Green52.tait_coloring_of_cographic_four_colorable
#print axioms Green52.subspace_contains_high_weight_vector
#print axioms Green52.high_weight_blocks_codim
#print axioms Green52.hamming_ball_spectral_certificate
#print axioms Green52.spectral_barrier_n9_d2
