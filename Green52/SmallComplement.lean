/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Green52.CubelikeDuality
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sharp Resolution of Ben Green's Open Problem 52 for `K ≤ 3` (and Problem 53 for `K ≤ 2`)

We prove completely elementarily (without invoking Payan's theorem) that:
1. Any subset `A ⊆ 𝔽₂^n` with `2 * |A| ≥ 2^n` satisfies: `A + A` contains a linear
   subspace of codimension `≤ 1` (codimension `0` if `2 * |A| > 2^n`, and every
   hyperplane containing `Stab(A)` and avoiding a missing element `x₀ ∉ A + A`
   when `2 * |A| = 2^n`).
2. Any `A ⊆ 𝔽₂^n` admitting an additive complement `S` of size `|S| ≤ 3` has
   `2 * |A| ≥ 2^n`, and hence `A + A` contains a linear subspace of codimension `≤ 1`.
3. Any 2-partition `𝔽₂^n = A₁ ∪ A₂` has `A₁ + A₁` or `A₂ + A₂` containing a linear
   subspace of codimension `≤ 1` (Ben Green's Problem 53 for `K ≤ 2`).
-/

open scoped Pointwise

namespace Green52

/-- If `x ∉ A + A` in `𝔽₂^n`, then `A` and `A + {x}` are disjoint. -/
lemma disjoint_translate_of_not_mem_sumset {n : ℕ} (A : Finset (F2 n)) {x : F2 n}
    (hx : x ∉ (A : Set (F2 n)) + (A : Set (F2 n))) :
    Disjoint A (A.image (· + x)) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  rcases Finset.mem_image.mp ha' with ⟨b, hb, hba⟩
  apply hx
  refine Set.mem_add.mpr ⟨a, ha, b, hb, ?_⟩
  rw [← hba]
  calc (b + x) + b = (b + b) + x := by abel
    _ = x := by rw [f2_add_self, zero_add]

/-- Translation `y ↦ y + x` is injective on `𝔽₂^n`, so `|A + x| = |A|`. -/
lemma card_translate {n : ℕ} (A : Finset (F2 n)) (x : F2 n) :
    (A.image (· + x)).card = A.card := by
  apply Finset.card_image_of_injective
  intro u v h
  exact add_right_cancel h

/-- If `2 * |A| > 2^n`, then `A + A = 𝔽₂^n` (codimension 0). -/
theorem sumset_eq_univ_of_card_gt_half {n : ℕ} (A : Finset (F2 n))
    (hA : 2 ^ n < 2 * A.card) :
    (A : Set (F2 n)) + (A : Set (F2 n)) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  by_contra hx
  have hdisj := disjoint_translate_of_not_mem_sumset A hx
  have hcard : (A ∪ A.image (· + x)).card ≤ Fintype.card (F2 n) :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, card_translate] at hcard
  have htot : Fintype.card (F2 n) = 2 ^ n := by simp [F2]
  omega

/-- If `2 * |A| = 2^n` and `x ∉ A + A`, then `A + x = Aᶜ` (every element lies in `A`
    or `A + x`, exclusively). -/
lemma translate_eq_compl_of_card_half {n : ℕ} (A : Finset (F2 n))
    (hA : 2 * A.card = 2 ^ n) {x : F2 n}
    (hx : x ∉ (A : Set (F2 n)) + (A : Set (F2 n))) :
    A.image (· + x) = Aᶜ := by
  have hdisj := disjoint_translate_of_not_mem_sumset A hx
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_compl]
    exact Finset.disjoint_right.mp hdisj hy
  · rw [Finset.card_compl, card_translate]
    have htot : Fintype.card (F2 n) = 2 ^ n := by simp [F2]
    omega

/-- The additive stabilizer `Stab(A) = {h ∈ 𝔽₂^n | ∀ a, a ∈ A ↔ a + h ∈ A}` as a
    `ZMod 2`-submodule of `𝔽₂^n`. -/
def stabSubmodule {n : ℕ} (A : Finset (F2 n)) : Submodule (ZMod 2) (F2 n) where
  carrier := {h : F2 n | ∀ a : F2 n, a ∈ A ↔ a + h ∈ A}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro h1 h2 hh1 hh2 a
    rw [hh1 a, hh2 (a + h1), add_assoc]
  smul_mem' := by
    intro c h hh a
    have h01 : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h01 with rfl | rfl
    · simp
    · simpa using hh a

/-- Every element outside `A + A` lies in the single coset `x₀ + Stab(A)` when `2|A| = 2^n`. -/
lemma missing_sumset_in_stab_coset {n : ℕ} (A : Finset (F2 n))
    (hA : 2 * A.card = 2 ^ n) {x0 x : F2 n}
    (hx0 : x0 ∉ (A : Set (F2 n)) + (A : Set (F2 n)))
    (hx : x ∉ (A : Set (F2 n)) + (A : Set (F2 n))) :
    x + x0 ∈ stabSubmodule A := by
  have h1 := translate_eq_compl_of_card_half A hA hx0
  have h2 := translate_eq_compl_of_card_half A hA hx
  intro a
  -- a ∈ A ↔ a + x ∈ A + x = Aᶜ = A + x0 ↔ (a + x) + x0 ∈ A
  have hiff1 : a ∈ A ↔ a + x ∈ A.image (· + x) := by
    constructor
    · intro ha; exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨b, hb, hba⟩
      exact (add_right_cancel hba) ▸ hb
  have hiff2 : a + x ∈ A.image (· + x0) ↔ a + (x + x0) ∈ A := by
    constructor
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨b, hb, hba⟩
      have : a + (x + x0) = b := by
        calc a + (x + x0) = (a + x) + x0 := by abel
          _ = (b + x0) + x0 := by rw [← hba]
          _ = b := f2_add_cancel_right b x0
      rw [this]; exact hb
    · intro ha
      refine Finset.mem_image.mpr ⟨a + (x + x0), ha, ?_⟩
      calc a + (x + x0) + x0 = a + x + (x0 + x0) := by abel
        _ = a + x := by rw [f2_add_self, add_zero]
  rw [hiff1, h2, ← h1, hiff2]

/-- In any finite-dimensional `ZMod 2`-vector space, if `x₀ ∉ W` for a submodule `W`,
    there exists a hyperplane (codimension-1 submodule) `H ⊇ W` with `x₀ ∉ H`. -/
lemma exists_hyperplane_superset_not_mem {n : ℕ} (W : Submodule (ZMod 2) (F2 n))
    {x0 : F2 n} (hx0 : x0 ∉ W) :
    ∃ H : Submodule (ZMod 2) (F2 n),
      W ≤ H ∧ x0 ∉ H ∧ n ≤ Module.finrank (ZMod 2) H + 1 := by
  classical
  let q := Submodule.mkQ W
  have hqx0 : q x0 ≠ 0 := by
    intro h
    exact hx0 ((Submodule.Quotient.mk_eq_zero W).mp h)
  -- Take a complement C of span{q x0} in F2 n ⧸ W, then lift C back via q!
  let K : Submodule (ZMod 2) (F2 n ⧸ W) := Submodule.span (ZMod 2) {q x0}
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  let qC : (F2 n ⧸ W) →ₗ[ZMod 2] ((F2 n ⧸ W) ⧸ C) := Submodule.mkQ C
  let L : F2 n →ₗ[ZMod 2] ((F2 n ⧸ W) ⧸ C) := qC.comp q
  refine ⟨LinearMap.ker L, ?_, ?_, ?_⟩
  · intro w hw
    rw [LinearMap.mem_ker]
    change qC (q w) = 0
    have hqw : q w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [hqw, map_zero]
  · intro hx0H
    rw [LinearMap.mem_ker] at hx0H
    have hmemC : q x0 ∈ C := (Submodule.Quotient.mk_eq_zero C).mp hx0H
    have hmemK : q x0 ∈ K := Submodule.subset_span (Set.mem_singleton (q x0))
    have hbot : q x0 ∈ (⊥ : Submodule (ZMod 2) (F2 n ⧸ W)) := by
      rw [← hKC.inf_eq_bot]
      exact ⟨hmemK, hmemC⟩
    exact hqx0 ((Submodule.mem_bot (ZMod 2)).mp hbot)
  · have hrank := LinearMap.finrank_range_add_finrank_ker L
    rw [finrank_F2] at hrank
    have hK_dim : Module.finrank (ZMod 2) K ≤ 1 := finrank_span_le_card ({q x0} : Set _) |>.trans (by simp)
    have hQ_dim : Module.finrank (ZMod 2) ((F2 n ⧸ W) ⧸ C) = Module.finrank (ZMod 2) K := by
      have h1 := Submodule.finrank_quotient_add_finrank C
      have h2 := Submodule.finrank_add_eq_of_isCompl hKC
      omega
    have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) ((F2 n ⧸ W) ⧸ C) := Submodule.finrank_le _
        _ = Module.finrank (ZMod 2) K := hQ_dim
        _ ≤ 1 := hK_dim
    omega

/-- **Core Density Lemma:** If `A ⊆ 𝔽₂^n` has `2 * |A| ≥ 2^n`, then `A + A` contains
    a linear subspace of codimension at most `1`. -/
theorem half_density_sumset_hyperplane {n : ℕ} (A : Finset (F2 n))
    (hA : 2 ^ n ≤ 2 * A.card) :
    ∃ V : Submodule (ZMod 2) (F2 n),
      (V : Set (F2 n)) ⊆ (A : Set (F2 n)) + (A : Set (F2 n)) ∧
      n ≤ Module.finrank (ZMod 2) V + 1 := by
  by_cases hgt : 2 ^ n < 2 * A.card
  · refine ⟨⊤, ?_, ?_⟩
    · rw [sumset_eq_univ_of_card_gt_half A hgt]
      exact Set.subset_univ _
    · simp
  · have heq : 2 * A.card = 2 ^ n := by omega
    by_cases hall : (A : Set (F2 n)) + (A : Set (F2 n)) = Set.univ
    · refine ⟨⊤, ?_, ?_⟩
      · rw [hall]; exact Set.subset_univ _
      · simp
    · have hex : ∃ x0 : F2 n, x0 ∉ (A : Set (F2 n)) + (A : Set (F2 n)) := by
        by_contra h
        push Not at h
        apply hall
        ext x; simp [h x]
      rcases hex with ⟨x0, hx0⟩
      -- x0 ∉ stabSubmodule A because A is nonempty (2|A| = 2^n ≥ 1) and if x0 ∈ Stab(A)
      -- then a ∈ A → a + x0 ∈ A → x0 = a + (a + x0) ∈ A + A, contradiction.
      have hAne : A.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [h, Finset.card_empty] at heq
        have hpos : 0 < 2 ^ n := by positivity
        omega
      have hx0_not_stab : x0 ∉ stabSubmodule A := by
        intro hmem
        rcases hAne with ⟨a, ha⟩
        have hax : a + x0 ∈ A := (hmem a).mp ha
        apply hx0
        refine Set.mem_add.mpr ⟨a, ha, a + x0, hax, ?_⟩
        exact f2_add_cancel_left a x0
      obtain ⟨H, hWH, hx0H, hdim⟩ := exists_hyperplane_superset_not_mem (stabSubmodule A) hx0_not_stab
      refine ⟨H, ?_, hdim⟩
      intro x hxH
      by_contra hxnot
      have hstab : x + x0 ∈ stabSubmodule A :=
        missing_sumset_in_stab_coset A heq hx0 hxnot
      have hsumH : x + x0 ∈ H := hWH hstab
      have : x0 = x + (x + x0) := (f2_add_cancel_left x x0).symm
      rw [this] at hx0H
      exact hx0H (H.add_mem hxH hsumH)

/-- **Covering Density Lemma for `|S| ≤ 3`:**
    If `A + S = 𝔽₂^n` with `|S| ≤ 3`, then `2 * |A| ≥ 2^n`.
    Proof: WLOG `S ⊆ {s0, s1, s2}`. On each 4-element orbit `{w, w+d1, w+d2, w+d1+d2}`
    (where `d1 = s1 + s0, d2 = s2 + s0`), every element of the orbit is covered by
    `A + {s0, s1, s2}`, which forces at least 2 elements of `A` in every 4-element coset
    (or 1 in every 2-element coset if degenerate). Even simpler: use the 3 translates
    `A + s0, A + s1, A + s2` — wait: `A + s0` and `A + s1` cover `A + s0`...
    Specifically, let `v = s0 + s1 + s2`. Then `S` misses `v` in the coset `s0 + span(s1+s0, s2+s0)`:
    Wait: for every `x`, at least ONE of `x + s0, x + s1, x + s2` is in `A`, AND the
    4-element involution orbit `{x + s0, x + s1, x + s2, x + s0 + s1 + s2}` has at least 2
    elements in `A`! Why? Apply the covering condition to `x` (covers `{x+s0, x+s1, x+s2}`)
    AND to `x + s0 + s1` (covers `{x+s1, x+s0, x+s0+s1+s2}`) AND to `x + s0 + s2` AND
    `x + s1 + s2`: if at most ONE of the 4 points `{x+s0, x+s1, x+s2, x+s0+s1+s2}` were in `A`,
    then the OTHER 3 points form a triple missing `A`, contradicting covering! -/
theorem card_ge_half_of_complement_le_three {n : ℕ} (A S : Finset (F2 n))
    (hS : S.card ≤ 3) (hcover : (A : Set (F2 n)) + (S : Set (F2 n)) = Set.univ) :
    2 ^ n ≤ 2 * A.card := by
  classical
  -- First, S must be nonempty since Set.univ is nonempty
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : (0 : F2 n) ∈ (A : Set (F2 n)) + (S : Set (F2 n)) := by rw [hcover]; trivial
    rw [h, Finset.coe_empty, Set.add_empty] at h0
    exact h0
  -- Choose s0, s1, s2 ∈ S such that S ⊆ {s0, s1, s2}
  have hex3 : ∃ s0 s1 s2 : F2 n, ∀ x : F2 n, x + s0 ∈ A ∨ x + s1 ∈ A ∨ x + s2 ∈ A := by
    let hlist := S.toList
    have hlen : hlist.length ≤ 3 := by simpa [hlist] using hS
    have hne : hlist ≠ [] := by
      intro hempty
      have := hSne.card_pos
      have hcard : hlist.length = S.card := Finset.length_toList S
      rw [hempty] at hcard
      simp at hcard
      omega
    have hcov_list : ∀ x : F2 n, ∃ s ∈ hlist, x + s ∈ A := by
      intro x
      have hx : x ∈ (A : Set (F2 n)) + (S : Set (F2 n)) := by rw [hcover]; trivial
      rcases Set.mem_add.mp hx with ⟨a, ha, s, hs, hax⟩
      refine ⟨s, Finset.mem_toList.mpr hs, ?_⟩
      rw [← hax, f2_add_cancel_right]
      exact ha
    rcases hlist with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, rest⟩⟩⟩⟩
    · exact absurd rfl hne
    · refine ⟨s0, s0, s0, fun x => ?_⟩
      rcases hcov_list x with ⟨s, hs, hxs⟩
      simp at hs; subst hs; exact Or.inl hxs
    · refine ⟨s0, s1, s1, fun x => ?_⟩
      rcases hcov_list x with ⟨s, hs, hxs⟩
      simp at hs
      rcases hs with rfl | rfl
      · exact Or.inl hxs
      · exact Or.inr (Or.inl hxs)
    · refine ⟨s0, s1, s2, fun x => ?_⟩
      rcases hcov_list x with ⟨s, hs, hxs⟩
      simp at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inl hxs
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr hxs)
    · simp at hlen; omega
  rcases hex3 with ⟨s0, s1, s2, hcov⟩
  -- For EVERY x ∈ F2 n, at least 2 of the 4 indicators
  -- [x + s0 ∈ A], [x + s1 ∈ A], [x + s2 ∈ A], [x + s0 + s1 + s2 ∈ A] equal 1!
  let s3 : F2 n := s0 + s1 + s2
  have hpoint : ∀ x : F2 n,
      2 ≤ (if x + s0 ∈ A then 1 else 0) + (if x + s1 ∈ A then 1 else 0) +
          (if x + s2 ∈ A then 1 else 0) + (if x + s3 ∈ A then 1 else 0) := by
    intro x
    have h0 := hcov x
    have h1 := hcov (x + s1 + s2)
    have h2 := hcov (x + s0 + s2)
    have h3 := hcov (x + s0 + s1)
    -- Rewrite all four covering triples into {x+s0, x+s1, x+s2, x+s3}
    have e10 : x + s1 + s2 + s0 = x + s3 := by simp only [s3]; abel
    have e11 : x + s1 + s2 + s1 = x + s2 := by
      calc x + s1 + s2 + s1 = x + s2 + (s1 + s1) := by abel
        _ = x + s2 := by rw [f2_add_self, add_zero]
    have e12 : x + s1 + s2 + s2 = x + s1 := by
      calc x + s1 + s2 + s2 = x + s1 + (s2 + s2) := by abel
        _ = x + s1 := by rw [f2_add_self, add_zero]
    have e20 : x + s0 + s2 + s0 = x + s2 := by
      calc x + s0 + s2 + s0 = x + s2 + (s0 + s0) := by abel
        _ = x + s2 := by rw [f2_add_self, add_zero]
    have e21 : x + s0 + s2 + s1 = x + s3 := by simp only [s3]; abel
    have e22 : x + s0 + s2 + s2 = x + s0 := by
      calc x + s0 + s2 + s2 = x + s0 + (s2 + s2) := by abel
        _ = x + s0 := by rw [f2_add_self, add_zero]
    have e30 : x + s0 + s1 + s0 = x + s1 := by
      calc x + s0 + s1 + s0 = x + s1 + (s0 + s0) := by abel
        _ = x + s1 := by rw [f2_add_self, add_zero]
    have e31 : x + s0 + s1 + s1 = x + s0 := by
      calc x + s0 + s1 + s1 = x + s0 + (s1 + s1) := by abel
        _ = x + s0 := by rw [f2_add_self, add_zero]
    have e32 : x + s0 + s1 + s2 = x + s3 := by simp only [s3]; abel
    rw [e10, e11, e12] at h1
    rw [e20, e21, e22] at h2
    rw [e30, e31, e32] at h3
    by_cases b0 : x + s0 ∈ A <;> by_cases b1 : x + s1 ∈ A <;>
      by_cases b2 : x + s2 ∈ A <;> by_cases b3 : x + s3 ∈ A <;>
      simp_all
  -- Sum over all x ∈ Finset.univ: LHS = 2 * 2^n, RHS = 4 * A.card!
  have hsum_shift : ∀ s : F2 n, (∑ x : F2 n, if x + s ∈ A then (1 : ℕ) else 0) = A.card := by
    intro s
    have hbij : (∑ x : F2 n, if x + s ∈ A then (1 : ℕ) else 0) =
        ∑ y : F2 n, if y ∈ A then (1 : ℕ) else 0 := by
      refine Fintype.sum_equiv (Equiv.addRight s) _ _ ?_
      intro x; rfl
    rw [hbij]
    simp
  have hsum : ∑ x : F2 n, (2 : ℕ) ≤
      ∑ x : F2 n, ((if x + s0 ∈ A then 1 else 0) + (if x + s1 ∈ A then 1 else 0) +
        (if x + s2 ∈ A then 1 else 0) + (if x + s3 ∈ A then 1 else 0)) :=
    Finset.sum_le_sum (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib, hsum_shift, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  have htot : Fintype.card (F2 n) = 2 ^ n := by simp [F2]
  rw [htot] at hsum
  omega

/-- **Theorem 2a (Sharp Resolution of Ben Green's Problem 52 for `K ≤ 3`).**
    For every `n : ℕ` and every `A, S ⊆ 𝔽₂^n` with `|S| ≤ 3` and `A + S = 𝔽₂^n`,
    `A + A` contains a linear subspace of codimension at most `1`. -/
theorem green52_of_card_le_three {n : ℕ} (A S : Finset (F2 n))
    (hS : S.card ≤ 3) (hcover : (A : Set (F2 n)) + (S : Set (F2 n)) = Set.univ) :
    ∃ V : Submodule (ZMod 2) (F2 n),
      (V : Set (F2 n)) ⊆ (A : Set (F2 n)) + (A : Set (F2 n)) ∧
      n ≤ Module.finrank (ZMod 2) V + 1 :=
  half_density_sumset_hyperplane A (card_ge_half_of_complement_le_three A S hS hcover)

/-- **AffineSubspace version matching `FormalConjectures/GreensOpenProblems/52.lean` for `K ≤ 3`.** -/
theorem green52_affine_of_card_le_three {n : ℕ} (A : Set (F2 n)) (S : Finset (F2 n))
    (hS : S.card ≤ 3) (hcover : A + (S : Set (F2 n)) = Set.univ) :
    ∃ V : AffineSubspace (ZMod 2) (F2 n),
      (V : Set (F2 n)) ⊆ A + A ∧ n ≤ Module.finrank (ZMod 2) V.direction + 1 := by
  classical
  let Af : Finset (F2 n) := A.toFinset
  have hAf : (Af : Set (F2 n)) = A := Set.coe_toFinset A
  rw [← hAf] at hcover ⊢
  obtain ⟨W, hW, hdim⟩ := green52_of_card_le_three Af S hS hcover
  exact affineSubspace_of_submodule W hW hdim

/-- **Theorem 2b (Sharp Resolution of Ben Green's Problem 53 for `K = 2`).**
    Whenever `𝔽₂^n = A₁ ∪ A₂`, at least one of `A₁ + A₁` or `A₂ + A₂` contains
    a linear subspace of codimension at most `1`. -/
theorem green53_of_two_parts {n : ℕ} (A₁ A₂ : Finset (F2 n))
    (hcover : (A₁ : Set (F2 n)) ∪ (A₂ : Set (F2 n)) = Set.univ) :
    ∃ V : Submodule (ZMod 2) (F2 n),
      ((V : Set (F2 n)) ⊆ (A₁ : Set (F2 n)) + (A₁ : Set (F2 n)) ∨
       (V : Set (F2 n)) ⊆ (A₂ : Set (F2 n)) + (A₂ : Set (F2 n))) ∧
      n ≤ Module.finrank (ZMod 2) V + 1 := by
  have hunion : A₁ ∪ A₂ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hx : x ∈ (A₁ : Set (F2 n)) ∪ (A₂ : Set (F2 n)) := by rw [hcover]; trivial
    exact hx
  have hcard : 2 ^ n ≤ A₁.card + A₂.card := by
    have h1 : Fintype.card (F2 n) ≤ A₁.card + A₂.card := by
      calc Fintype.card (F2 n) = (Finset.univ : Finset (F2 n)).card := rfl
        _ = (A₁ ∪ A₂).card := by rw [hunion]
        _ ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
    simpa [F2] using h1
  rcases le_or_gt A₂.card A₁.card with hle | hlt
  · obtain ⟨V, hV, hdim⟩ := half_density_sumset_hyperplane A₁ (by omega)
    exact ⟨V, Or.inl hV, hdim⟩
  · obtain ⟨V, hV, hdim⟩ := half_density_sumset_hyperplane A₂ (by omega)
    exact ⟨V, Or.inr hV, hdim⟩

end Green52
