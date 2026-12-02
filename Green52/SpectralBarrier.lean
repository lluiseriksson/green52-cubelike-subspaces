/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Green52.CubelikeDuality
import Green52.SymmetricDiscrepancy
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Arbitrary Spectral / Fractional-Chromatic Barrier for Cubelike Graphs

We prove Theorem 6 completely in Lean 4 (zero `sorry`, zero `native_decide`):

1. **Universal Subspace-Weight Lemma (`subspace_contains_high_weight_vector`):**
   Every linear subspace `V ≤ 𝔽₂^n` of codimension `≤ d` contains a vector `v ∈ V`
   of Hamming weight at least `n - d`.
   Consequently, the high-weight connection set `B_{n,d} = {z ∈ 𝔽₂^n | n - d ≤ wt(z)}`
   intersects EVERY codimension-`d` subspace of `𝔽₂^n` (`χ_lin ≥ 2^(d+1)`).

2. **Exact Nonnegative Fourier / Fractional-Chromatic Certificate (`ball_spectral_certificate`):**
   For any `n, r` with `2 * r < n - d`, the Hamming ball `A = {x ∈ 𝔽₂^n | wt(x) ≤ r}`
   is an independent set in `Cay(𝔽₂^n, B_{n,d})`. Its normalized autoconvolution
   `F(z) = (1_A * 1_A)(z) / |A|` admits the exact nonnegative Fourier expansion
   `w(γ) = |∑_{x ∈ A} (-1)^(γ · x)|^2 / (2^n * |A|)` satisfying:
   - `w(γ) ≥ 0` for ALL `γ ∈ 𝔽₂^n`,
   - `∑ γ, w(γ) = 1`,
   - `w(0) = |A| / 2^n`,
   - `F(z) = ∑ γ, w(γ) * (-1)^(γ · z) ≥ 0` for ALL `z ∈ 𝔽₂^n`,
   - `F(z) = 0` for ALL `z ∈ B_{n,d}`!

3. **Concrete `K = 4` Spectral Barrier at `n = 9, d = 2` (`spectral_barrier_n9_d2`):**
   At `n = 9, d = 2, r = 3`, the Hamming ball `A = B(0, 3) ⊆ 𝔽₂^9` has cardinality
   `|A| = C(9,0) + C(9,1) + C(9,2) + C(9,3) = 130 > 128 = 2^9 / 4`!
   Thus `Cay(𝔽₂^9, {wt ≥ 7})` satisfies EVERY second-order Fourier / Hoffman /
   Delsarte-LP / fractional-chromatic constraint of a 4-coloring with STRICT margin
   (`w(0) = 65/256 > 1/4`, `χ_f = 256/65 < 4`), YET:
   - `B = {wt ≥ 7}` blocks EVERY codimension-2 subspace of `𝔽₂^9` (`χ_lin ≥ 8`), AND
   - By `covering_radius_four_centers`, NO 4 translates of `B(0, 3)` cover `𝔽₂^9`!
-/

namespace Green52

/-- All-ones vector `1^n ∈ 𝔽₂^n`. -/
def allOnes (n : ℕ) : F2 n := fun _ => 1

/-- Standard basis vector `e_j ∈ 𝔽₂^n`. -/
def stdBasis {n : ℕ} (j : Fin n) : F2 n := fun k => if k = j then 1 else 0

lemma sum_stdBasis_eq {n : ℕ} (S : Finset (Fin n)) :
    (∑ j ∈ S, stdBasis j) = fun k => if k ∈ S then 1 else 0 := by
  ext k
  rw [Finset.sum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k]
    · simp [stdBasis, hk]
    · intro j _ hjk; simp [stdBasis, hjk.symm]
    · intro hnot; exact absurd hk hnot
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j hj
      have hkj : k ≠ j := fun h => hk (h ▸ hj)
      simp [stdBasis, hkj]

lemma hammingWeight_allOnes_add_indicator {n : ℕ} (S : Finset (Fin n)) :
    hammingWeight (allOnes n + ∑ j ∈ S, stdBasis j) = n - S.card := by
  rw [sum_stdBasis_eq]
  unfold hammingWeight
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hfilt : Finset.univ.filter (fun k : Fin n =>
      (allOnes n + (fun i : Fin n => if i ∈ S then (1 : ZMod 2) else 0)) k ≠ 0) = Sᶜ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Pi.add_apply, allOnes]
    by_cases hk : k ∈ S
    · simp [hk, h11]
    · simp [hk]
  rw [hfilt, Finset.card_compl, Fintype.card_fin]

/-- **Universal Subspace-Weight Lemma:**
    Every linear subspace `V ≤ 𝔽₂^n` of codimension `≤ d` contains a vector `v ∈ V`
    with `n - d ≤ hammingWeight v`. -/
theorem subspace_contains_high_weight_vector {n d : ℕ}
    (V : Submodule (ZMod 2) (F2 n))
    (hdim : n ≤ Module.finrank (ZMod 2) V + d) :
    ∃ v ∈ V, n - d ≤ hammingWeight v := by
  classical
  let Q := F2 n ⧸ V
  let q : F2 n →ₗ[ZMod 2] Q := Submodule.mkQ V
  -- Pick a subset S ⊆ Fin n of MINIMUM cardinality such that q(allOnes n) = ∑ j ∈ S, q(stdBasis j)
  have hex_S : ∃ S : Finset (Fin n), q (allOnes n) = ∑ j ∈ S, q (stdBasis j) := by
    refine ⟨Finset.univ, ?_⟩
    rw [← map_sum, sum_stdBasis_eq]
    congr 1
    ext k; simp [allOnes]
  let P : ℕ → Prop := fun m => ∃ S : Finset (Fin n), S.card = m ∧ q (allOnes n) = ∑ j ∈ S, q (stdBasis j)
  have hP_ex : ∃ m, P m := by
    rcases hex_S with ⟨S, hS⟩
    exact ⟨S.card, S, rfl, hS⟩
  let m0 : ℕ := Nat.find hP_ex
  obtain ⟨S, hScard, hSsum⟩ := Nat.find_spec hP_ex
  -- Claim: the family (fun j : S => q (stdBasis j.1)) is linearly independent over ZMod 2!
  have hli : LinearIndependent (ZMod 2) (fun j : S => q (stdBasis j.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Let T = {j ∈ S | c j ≠ 0}. If T is nonempty, removing T from S gives a strictly smaller representation!
    by_contra hnotzero
    push Not at hnotzero
    let T : Finset (Fin n) := S.attach.filter (fun j => c j ≠ 0) |>.image Subtype.val
    have hTsub : T ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact j.2
    have hTne : T.Nonempty := by
      rcases hnotzero with ⟨j, hj⟩
      exact ⟨j.1, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hj⟩, rfl⟩⟩
    have hTsum : (∑ j ∈ T, q (stdBasis j)) = 0 := by
      -- Every c j is 0 or 1 in ZMod 2, so ∑ j : S, c j • q(e_j) = ∑ j ∈ T, q(e_j)
      have h1 : (∑ j : S, c j • q (stdBasis j.1)) =
          ∑ j ∈ S.attach.filter (fun j => c j ≠ 0), q (stdBasis j.1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases zmod2_eq_zero_or_one (c j) with h | h <;> simp [h]
      rw [h1] at hc
      have h2 : (∑ j ∈ T, q (stdBasis j)) =
          ∑ j ∈ S.attach.filter (fun j => c j ≠ 0), q (stdBasis j.1) := by
        dsimp only [T]
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Subtype.ext hab
      rw [h2, hc]
    -- Now S \ T has strictly smaller card and STILL sums to q (allOnes n)!
    have hST_sum : q (allOnes n) = ∑ j ∈ S \ T, q (stdBasis j) := by
      have hsplit : (∑ j ∈ S, q (stdBasis j)) =
          (∑ j ∈ S \ T, q (stdBasis j)) + (∑ j ∈ T, q (stdBasis j)) :=
        (Finset.sum_sdiff hTsub).symm
      rw [hSsum, hsplit, hTsum, add_zero]
    have hST_lt : (S \ T).card < m0 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
      have hpos : 0 < T.card := hTne.card_pos
      have hle : T.card ≤ S.card := Finset.card_le_card hTsub
      change S.card - T.card < Nat.find hP_ex
      omega
    exact Nat.find_min hP_ex hST_lt ⟨S \ T, rfl, hST_sum⟩
  -- Therefore S.card ≤ finrank Q = n - finrank V ≤ d!
  have hS_le_Q : S.card ≤ Module.finrank (ZMod 2) (F2 n ⧸ V) := by
    have := hli.fintype_card_le_finrank
    simpa [Q] using this
  have hQ_dim : Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (F2 n ⧸ V) = n := by
    have h := Submodule.finrank_quotient_add_finrank V
    rw [finrank_F2] at h
    omega
  have hS_le_d : S.card ≤ d := by omega
  -- Take v := allOnes n + ∑ j ∈ S, stdBasis j!
  let v : F2 n := allOnes n + ∑ j ∈ S, stdBasis j
  have hvV : v ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change q v = 0
    dsimp only [v]
    rw [map_add, map_sum, hSsum]
    have : ∀ x : Q, x + x = 0 := by
      intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective V x
      change q y + q y = 0
      rw [← map_add, f2_add_self, map_zero]
    exact this _
  refine ⟨v, hvV, ?_⟩
  rw [hammingWeight_allOnes_add_indicator]
  omega

/-- **Corollary (Blocking of All Codimension-`d` Subspaces):**
    The high-weight connection set `B_{n,d} = {z ∈ 𝔽₂^n | n - d ≤ wt(z)}`
    admits NO independent linear subspace of codimension `≤ d`. -/
theorem high_weight_blocks_codim {n d : ℕ} :
    ¬ HasIndepSubspaceCodim {z : F2 n | n - d ≤ hammingWeight z} d := by
  rintro ⟨V, hV, hdim⟩
  obtain ⟨v, hvV, hwt⟩ := subspace_contains_high_weight_vector V hdim
  exact hV v hvV hwt

/-! ## Part 2: Exact Fourier / Spectral Certificate for Hamming Balls -/

/-- Dot product in `ZMod 2` on `𝔽₂^n`. -/
def dotF2 {n : ℕ} (a b : F2 n) : ZMod 2 := ∑ i : Fin n, a i * b i

/-- Exact Fourier weight of a nonempty subset `A ⊆ 𝔽₂^n`:
    `w_A(γ) = (∑_{x ∈ A} (-1)^(γ · x))^2 / (2^n * |A|)`. -/
noncomputable def subsetSpectralW {n : ℕ} (A : Finset (F2 n)) (γ : F2 n) : ℝ :=
  (∑ x ∈ A, signF2 (dotF2 γ x)) ^ 2 / ((2 ^ n : ℝ) * (A.card : ℝ))

/-- Exact Fourier transform `F_A(z) = ∑_{γ ∈ 𝔽₂^n} w_A(γ) * (-1)^(γ · z)`. -/
noncomputable def subsetSpectralF {n : ℕ} (A : Finset (F2 n)) (z : F2 n) : ℝ :=
  ∑ γ : F2 n, subsetSpectralW A γ * signF2 (dotF2 γ z)

/-- Orthogonality of characters on `𝔽₂^n`: `∑ γ, (-1)^(γ · u) = 2^n` if `u = 0` else `0`. -/
lemma sum_char_f2 {n : ℕ} (u : F2 n) :
    (∑ γ : F2 n, signF2 (dotF2 γ u)) = if u = 0 then (2 ^ n : ℝ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    have h0 : ∀ γ : F2 n, signF2 (dotF2 γ 0) = 1 := fun γ => by simp [dotF2, signF2]
    simp [h0, F2]
  · simp only [hu, ite_false]
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    rcases hex with ⟨j, hj⟩
    have hj1 : u j = 1 := (zmod2_eq_zero_or_one (u j)).resolve_left hj
    -- Involution γ ↦ γ + stdBasis j negates signF2 (dotF2 γ u)!
    have hshift : (∑ γ : F2 n, signF2 (dotF2 (γ + stdBasis j) u)) =
        ∑ γ : F2 n, signF2 (dotF2 γ u) :=
      Fintype.sum_equiv (Equiv.addRight (stdBasis j)) _ _ (fun _ => rfl)
    have hneg : ∀ γ : F2 n, signF2 (dotF2 (γ + stdBasis j) u) = - signF2 (dotF2 γ u) := by
      intro γ
      have hdot : dotF2 (γ + stdBasis j) u = dotF2 γ u + 1 := by
        unfold dotF2
        have h1 : ∀ k : Fin n, (γ + stdBasis j) k * u k = γ k * u k + stdBasis j k * u k :=
          fun k => add_mul _ _ _
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp [stdBasis, hj1]
        · intro k _ hkj; simp [stdBasis, hkj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hdot, signF2_mul]
      simp [signF2]
    simp_rw [hneg, Finset.sum_neg_distrib] at hshift
    linarith

/-- **Exact Autoconvolution Identity:**
    For any nonempty `A ⊆ 𝔽₂^n` and any `z ∈ 𝔽₂^n`,
    `subsetSpectralF A z = |{(x, y) ∈ A × A | x + y = z}| / |A|`. -/
theorem subsetSpectralF_eq_autoconv {n : ℕ} (A : Finset (F2 n)) (hAne : A.Nonempty) (z : F2 n) :
    subsetSpectralF A z =
      (((A ×ˢ A).filter (fun p => p.1 + p.2 = z)).card : ℝ) / (A.card : ℝ) := by
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hApos : (A.card : ℝ) ≠ 0 := by
    have : 0 < A.card := hAne.card_pos
    positivity
  unfold subsetSpectralF subsetSpectralW
  -- Expand (∑ x ∈ A, χ(γ, x))^2 = ∑ x ∈ A, ∑ y ∈ A, χ(γ, x+y)
  have hsq : ∀ γ : F2 n,
      (∑ x ∈ A, signF2 (dotF2 γ x)) ^ 2 * signF2 (dotF2 γ z) =
      ∑ p ∈ A ×ˢ A, signF2 (dotF2 γ (p.1 + p.2 + z)) := by
    intro γ
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hd : dotF2 γ (p.1 + p.2 + z) = dotF2 γ p.1 + dotF2 γ p.2 + dotF2 γ z := by
      unfold dotF2
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hd, signF2_mul, signF2_mul]
  calc (∑ γ : F2 n, (∑ x ∈ A, signF2 (dotF2 γ x)) ^ 2 / ((2 ^ n : ℝ) * (A.card : ℝ)) * signF2 (dotF2 γ z))
      = (∑ γ : F2 n, (∑ x ∈ A, signF2 (dotF2 γ x)) ^ 2 * signF2 (dotF2 γ z)) / ((2 ^ n : ℝ) * (A.card : ℝ)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ => by ring
    _ = (∑ γ : F2 n, ∑ p ∈ A ×ˢ A, signF2 (dotF2 γ (p.1 + p.2 + z))) / ((2 ^ n : ℝ) * (A.card : ℝ)) := by
          simp_rw [hsq]
    _ = (∑ p ∈ A ×ˢ A, ∑ γ : F2 n, signF2 (dotF2 γ (p.1 + p.2 + z))) / ((2 ^ n : ℝ) * (A.card : ℝ)) := by
          rw [Finset.sum_comm]
    _ = (∑ p ∈ A ×ˢ A, if p.1 + p.2 + z = 0 then (2 ^ n : ℝ) else 0) / ((2 ^ n : ℝ) * (A.card : ℝ)) := by
          simp_rw [sum_char_f2]
    _ = (∑ p ∈ A ×ˢ A, if p.1 + p.2 = z then (2 ^ n : ℝ) else 0) / ((2 ^ n : ℝ) * (A.card : ℝ)) := by
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          have hiff : p.1 + p.2 + z = 0 ↔ p.1 + p.2 = z := by
            constructor
            · intro h
              calc p.1 + p.2 = (p.1 + p.2 + z) + z := (f2_add_cancel_right _ _).symm
                _ = z := by rw [h, zero_add]
            · intro h; rw [h, f2_add_self]
          simp [hiff]
    _ = (((A ×ˢ A).filter (fun p => p.1 + p.2 = z)).card : ℝ) / (A.card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          field_simp

/-- **Theorem 6a (Universal Nonnegative Spectral Certificate for Hamming Balls):**
    For any `n, d, r` with `2 * r < n - d`, the Hamming ball `A = {x ∈ 𝔽₂^n | wt(x) ≤ r}`
    induces a probability measure `w = subsetSpectralW A` on `𝔽₂^n` satisfying:
    1. `∀ γ, 0 ≤ w γ`,
    2. `∑ γ, w γ = 1`,
    3. `w 0 = |A| / 2^n`,
    4. `∀ z, 0 ≤ F(z)`,
    5. `∀ z, n - d ≤ wt(z) → F(z) = 0`! -/
theorem hamming_ball_spectral_certificate {n d r : ℕ} (hr : 2 * r < n - d) :
    let A : Finset (F2 n) := Finset.univ.filter (fun x => hammingWeight x ≤ r)
    (∀ γ : F2 n, 0 ≤ subsetSpectralW A γ) ∧
    (∑ γ : F2 n, subsetSpectralW A γ) = 1 ∧
    subsetSpectralW A 0 = (A.card : ℝ) / (2 ^ n : ℝ) ∧
    (∀ z : F2 n, 0 ≤ subsetSpectralF A z) ∧
    (∀ z : F2 n, n - d ≤ hammingWeight z → subsetSpectralF A z = 0) := by
  intro A
  have hAne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hammingWeight]⟩⟩
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γ
    unfold subsetSpectralW
    positivity
  · -- ∑ γ, w γ = F(0) = |{(x, x) | x ∈ A}| / |A| = 1
    have hF0 : subsetSpectralF A 0 = ∑ γ : F2 n, subsetSpectralW A γ := by
      unfold subsetSpectralF
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp [dotF2, signF2]
    rw [← hF0, subsetSpectralF_eq_autoconv A hAne 0]
    have hdiag : ((A ×ˢ A).filter (fun p => p.1 + p.2 = 0)).card = A.card := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p1 hp1 p2 hp2 h1 => ?_)
        (fun a ha => ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, f2_add_self a⟩, rfl⟩)
      have heq1 : p1.1 = p1.2 := by
        have h0 := (Finset.mem_filter.mp hp1).2
        calc p1.1 = p1.1 + (p1.2 + p1.2) := by rw [f2_add_self, add_zero]
          _ = (p1.1 + p1.2) + p1.2 := by abel
          _ = p1.2 := by rw [h0, zero_add]
      have heq2 : p2.1 = p2.2 := by
        have h0 := (Finset.mem_filter.mp hp2).2
        calc p2.1 = p2.1 + (p2.2 + p2.2) := by rw [f2_add_self, add_zero]
          _ = (p2.1 + p2.2) + p2.2 := by abel
          _ = p2.2 := by rw [h0, zero_add]
      exact Prod.ext h1 (heq1.symm.trans (h1.trans heq2))
    rw [hdiag, div_self hApos.ne']
  · unfold subsetSpectralW
    have h1 : (∑ x ∈ A, signF2 (dotF2 0 x)) = (A.card : ℝ) := by
      have hdot : ∀ x : F2 n, signF2 (dotF2 0 x) = 1 := fun x => by simp [dotF2, signF2]
      simp [hdot]
    rw [h1]
    field_simp
  · intro z
    rw [subsetSpectralF_eq_autoconv A hAne z]
    positivity
  · intro z hwtz
    rw [subsetSpectralF_eq_autoconv A hAne z]
    have hempty : (A ×ˢ A).filter (fun p => p.1 + p.2 = z) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hpA := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hsum := (Finset.mem_filter.mp hp).2
      have hw1 : hammingWeight p.1 ≤ r := (Finset.mem_filter.mp hpA.1).2
      have hw2 : hammingWeight p.2 ≤ r := (Finset.mem_filter.mp hpA.2).2
      -- Triangle inequality: wt(p.1 + p.2) ≤ wt(p.1) + wt(p.2)
      have htri : hammingWeight (p.1 + p.2) ≤ hammingWeight p.1 + hammingWeight p.2 := by
        unfold hammingWeight
        have hsub : Finset.univ.filter (fun j : Fin n => (p.1 + p.2) j ≠ 0) ⊆
            Finset.univ.filter (fun j : Fin n => p.1 j ≠ 0) ∪
            Finset.univ.filter (fun j : Fin n => p.2 j ≠ 0) := by
          intro j hj
          have hne : p.1 j + p.2 j ≠ 0 := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_union]
          by_cases h1 : p.1 j = 0
          · right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
            intro h2; exact hne (by simp [h1, h2])
          · left
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hsum] at htri
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Exact cardinality of the Hamming ball `B(0, 3)` in `𝔽₂^9`: `1 + 9 + 36 + 84 = 130`. -/
lemma card_ball_9_3 :
    (Finset.univ.filter (fun x : F2 9 => hammingWeight x ≤ 3)).card = 130 := by
  -- Biject F2 9 with Finset (Fin 9) via support, then split by cardinality 0, 1, 2, 3!
  let suppOf : F2 9 → Finset (Fin 9) := fun x => Finset.univ.filter (fun i => x i ≠ 0)
  have hbij : (Finset.univ.filter (fun x : F2 9 => hammingWeight x ≤ 3)).card =
      ((Finset.univ : Finset (Finset (Fin 9))).filter (fun S => S.card ≤ 3)).card := by
    refine Finset.card_bij (fun x _ => suppOf x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun x1 _ x2 _ h => by
        ext i
        have hiff : i ∈ suppOf x1 ↔ i ∈ suppOf x2 := by rw [h]
        simp only [suppOf, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        rcases zmod2_eq_zero_or_one (x1 i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x2 i) with h2 | h2 <;> simp_all)
      (fun S hS => ⟨fun i => if i ∈ S then 1 else 0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hwt : hammingWeight (fun i : Fin 9 => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
            unfold hammingWeight; congr 1; ext i; simp
          rw [hwt]; exact (Finset.mem_filter.mp hS).2⟩,
        by ext i; simp [suppOf]⟩)
  rw [hbij]
  have hsplit : (Finset.univ : Finset (Finset (Fin 9))).filter (fun S => S.card ≤ 3) =
      (Finset.powersetCard 0 (Finset.univ : Finset (Fin 9))) ∪
      (Finset.powersetCard 1 (Finset.univ : Finset (Fin 9))) ∪
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin 9))) ∪
      (Finset.powersetCard 3 (Finset.univ : Finset (Fin 9))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    omega
  rw [hsplit]
  have hd01 : Disjoint (Finset.powersetCard 0 (Finset.univ : Finset (Fin 9)))
      (Finset.powersetCard 1 Finset.univ) :=
    Finset.disjoint_left.mpr fun S h0 h1 => by
      have c0 := (Finset.mem_powersetCard.mp h0).2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      omega
  have hd012 : Disjoint (Finset.powersetCard 0 (Finset.univ : Finset (Fin 9)) ∪
      Finset.powersetCard 1 Finset.univ) (Finset.powersetCard 2 Finset.univ) :=
    Finset.disjoint_left.mpr fun S h01 h2 => by
      have c2 := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have c0 := (Finset.mem_powersetCard.mp h0).2; omega
      · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
  have hd0123 : Disjoint ((Finset.powersetCard 0 (Finset.univ : Finset (Fin 9)) ∪
      Finset.powersetCard 1 Finset.univ) ∪ Finset.powersetCard 2 Finset.univ)
      (Finset.powersetCard 3 Finset.univ) :=
    Finset.disjoint_left.mpr fun S h012 h3 => by
      have c3 := (Finset.mem_powersetCard.mp h3).2
      rcases Finset.mem_union.mp h012 with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · have c0 := (Finset.mem_powersetCard.mp h0).2; omega
        · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
      · have c2 := (Finset.mem_powersetCard.mp h2).2; omega
  rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
    Finset.card_union_of_disjoint hd01]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- **Theorem 6b (Concrete Spectral / Fractional-Chromatic Barrier at `K = 4` on `𝔽₂^9`).**
    On `𝔽₂^9` with `B = {z | wt(z) ≥ 7}` and `A = {x | wt(x) ≤ 3}`:
    1. `w = subsetSpectralW A` is a nonnegative probability measure with
       `w(0) = 65 / 256 > 1 / 4` (fractional chromatic number `χ_f = 256 / 65 < 4`!),
       `F(z) ≥ 0` everywhere, and `F(z) = 0` for ALL `z ∈ B`;
    2. `B` blocks EVERY codimension-2 subspace of `𝔽₂^9` (`¬ HasIndepSubspaceCodim B 2`);
    3. No 4 translates of `A` cover `𝔽₂^9` (even though `4 * |A| = 520 > 512`). -/
theorem spectral_barrier_n9_d2 :
    let B : Set (F2 9) := {z : F2 9 | 7 ≤ hammingWeight z}
    let A : Finset (F2 9) := Finset.univ.filter (fun x => hammingWeight x ≤ 3)
    (∀ γ : F2 9, 0 ≤ subsetSpectralW A γ) ∧
    (∑ γ : F2 9, subsetSpectralW A γ) = 1 ∧
    (1 / 4 : ℝ) < subsetSpectralW A 0 ∧
    (∀ z : F2 9, 0 ≤ subsetSpectralF A z) ∧
    (∀ z ∈ B, subsetSpectralF A z = 0) ∧
    ¬ HasIndepSubspaceCodim B 2 ∧
    (∀ S : Fin 4 → F2 9, ∃ x : F2 9, ∀ i : Fin 4, x + S i ∉ A) := by
  intro B A
  have hcert := hamming_ball_spectral_certificate (n := 9) (d := 2) (r := 3) (by omega)
  rcases hcert with ⟨hw_nn, hw_sum, hw0, hF_nn, hF_zero⟩
  refine ⟨hw_nn, hw_sum, ?_, hF_nn, hF_zero, ?_, ?_⟩
  · rw [hw0, card_ball_9_3]
    norm_num
  · exact high_weight_blocks_codim (n := 9) (d := 2)
  · intro S
    obtain ⟨x, hx⟩ := covering_radius_four_centers S
    refine ⟨x, fun i hmem => ?_⟩
    have hle : hammingWeight (x + S i) ≤ 3 := (Finset.mem_filter.mp hmem).2
    have hge : 9 ≤ 2 * hammingWeight (x + S i) + 2 := hx i
    omega

end Green52
