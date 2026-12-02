/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Green52.CubelikeDuality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Optimal Subspace Codimension for Symmetric Sets in Ben Green's Open Problem 52

We prove Theorem 3 completely in Lean 4 (zero `sorry`, zero measure-theory overhead):

1. **Basic Feasible Solution (BFS) Reduction (`exists_bfs_zero_sum`):**
   For any `M : Fin K → Fin n → ℝ`, there exists `u : Fin n → ℝ` with `|u j| ≤ 1`,
   `∑ j, M i j * u j = 0` for all `i`, and at most `K` fractional coordinates `|u j| < 1`.
2. **Deterministic Discrepancy Bound (`exists_balanced_point_deterministic`):**
   Rounding the `≤ K` fractional coordinates yields `x₀ ∈ 𝔽₂^n` with
   `|n - 2 * d(x₀, sᵢ)| ≤ K` for all `i ∈ Fin K`.
3. **Sublinear Discrete Hoeffding Bound (`exists_balanced_point_hoeffding`):**
   Using the exact finite product measure on `{-1, +1}^F` and a self-contained
   1-variable calculus proof of Hoeffding's Bernoulli MGF lemma, for all `K ≥ 1`
   there exists `x₀ ∈ 𝔽₂^n` with `|n - 2 * d(x₀, sᵢ)| ≤ √(2 K ln(2 K))` for all `i`.
4. **Hamming Sphere Sumset Lemma (`hamming_sphere_sumset`):**
   For any `w ≤ n`, `S_w + S_w` contains every even-weight vector of weight
   `≤ 2 * min w (n - w)`.
5. **Theorem 3 (`green52_symmetric_deterministic`, `green52_symmetric_sublinear`,
   `green52_block_symmetric`):**
   Every translated permutation-invariant set `A ⊆ 𝔽₂^n` with an additive complement
   of size `K ≥ 1` satisfies: `A + A` contains a linear subspace of codimension
   `≤ min(K, ⌊√(2 K ln(2 K))⌋) + 1` — matching Hosseini–Alweiss's `Ω(√K)` lower
   bound up to `√(log K)`!
6. **Sharp `K = 4` Covering Radius Lower Bound (`covering_radius_four_centers`):**
   For every `n` and every 4 centers `s₀, s₁, s₂, s₃ ∈ 𝔽₂^n`, there exists `x₀ ∈ 𝔽₂^n`
   with `n ≤ 2 * d(x₀, sᵢ) + 2` for all `i ∈ Fin 4`, proving that every Hamming ball
   with a 4-element additive complement has a codimension-2 subspace in `A + A`.
-/

open scoped Pointwise

namespace Green52

/-! ## Part 1: Hamming Weight, Distance, and Sign Characters -/

/-- Hamming weight of `x ∈ 𝔽₂^n`. -/
def hammingWeight {n : ℕ} (x : F2 n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card

/-- Hamming distance `d(x, y) = wt(x + y)` in `𝔽₂^n`. -/
def hammingDist {n : ℕ} (x y : F2 n) : ℕ := hammingWeight (x + y)

/-- Real sign character `(-1)^a ∈ {-1, +1}` for `a : ZMod 2`. -/
def signF2 (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma signF2_abs (a : ZMod 2) : |signF2 a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [signF2]

lemma signF2_mul (a b : ZMod 2) : signF2 (a + b) = signF2 a * signF2 b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [signF2, h11]

lemma sum_signF2_eq {n : ℕ} (x : F2 n) :
    (∑ j : Fin n, signF2 (x j)) = (n : ℝ) - 2 * (hammingWeight x : ℝ) := by
  have hterm : ∀ j : Fin n, signF2 (x j) = 1 - 2 * (if x j ≠ 0 then (1 : ℝ) else 0) := by
    intro j
    by_cases h : x j = 0 <;> simp [signF2, h]
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum]
  have hcnt : (∑ j : Fin n, if x j ≠ 0 then (1 : ℝ) else 0) = (hammingWeight x : ℝ) := by
    rw [Finset.sum_boole]
    rfl
  rw [hcnt]
  ring

lemma sum_signF2_dist {n : ℕ} (s x : F2 n) :
    (∑ j : Fin n, signF2 (s j) * signF2 (x j)) = (n : ℝ) - 2 * (hammingDist x s : ℝ) := by
  have h1 : (∑ j : Fin n, signF2 (s j) * signF2 (x j)) =
      ∑ j : Fin n, signF2 ((x + s) j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change signF2 (s j) * signF2 (x j) = signF2 (x j + s j)
    rw [signF2_mul, mul_comm]
  rw [h1, sum_signF2_eq]
  rfl

lemma hammingWeight_le {n : ℕ} (x : F2 n) : hammingWeight x ≤ n := by
  calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-! ## Part 2: Elementary BFS Reduction (`|F| ≤ K`) -/

/-- Number of strictly fractional coordinates `|u j| < 1`. -/
noncomputable def fracSet {n : ℕ} (u : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => |u j| < 1)

/-- One pivoting step: if `u ∈ [-1, 1]^n` satisfies `M u = 0` and has `> K` fractional
    coordinates, then we can move along a nonzero kernel vector supported on `fracSet u`
    to strictly reduce `(fracSet u).card` while preserving `|u j| ≤ 1` and `M u = 0`. -/
lemma bfs_pivot_step {K n : ℕ} (M : Fin K → Fin n → ℝ) (u : Fin n → ℝ)
    (hbd : ∀ j, |u j| ≤ 1)
    (hzero : ∀ i, ∑ j : Fin n, M i j * u j = 0)
    (hgt : K < (fracSet u).card) :
    ∃ u' : Fin n → ℝ,
      (∀ j, |u' j| ≤ 1) ∧
      (∀ i, ∑ j : Fin n, M i j * u' j = 0) ∧
      (fracSet u').card < (fracSet u).card := by
  classical
  let F := fracSet u
  let T : (F → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun w i => ∑ j : F, M i j.1 * w j
      map_add' := fun w1 w2 => by
        ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_comm (M i _), mul_assoc, ← Finset.mul_sum] }
  have hnotinj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at hle
    change F.card ≤ K at hle
    have hgt' : K < F.card := hgt
    omega
  rw [← LinearMap.ker_eq_bot] at hnotinj
  have hker_ne : ∃ w : F → ℝ, w ∈ LinearMap.ker T ∧ w ≠ 0 := by
    by_contra h
    push Not at h
    apply hnotinj
    rw [Submodule.eq_bot_iff]
    exact h
  rcases hker_ne with ⟨w, hwker, hwne⟩
  -- Extend w by 0 outside F
  let v : Fin n → ℝ := fun j => if hj : j ∈ F then w ⟨j, hj⟩ else 0
  have hv_sum : ∀ i : Fin K, ∑ j : Fin n, M i j * v j = 0 := by
    intro i
    have h1 : ∑ j : Fin n, M i j * v j = ∑ j ∈ F, M i j * v j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ F) ?_
      intro j _ hnot
      simp [v, hnot]
    rw [h1, ← Finset.sum_coe_sort F (fun j => M i j * v j)]
    have h2 : (∑ j : F, M i j.1 * v j.1) = (T w) i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [v, j.2]
    rw [h2, LinearMap.mem_ker.mp hwker]
    rfl
  let S : Finset (Fin n) := F.filter (fun j => v j ≠ 0)
  have hSne : S.Nonempty := by
    have hex : ∃ j : F, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hwne (funext h)
    rcases hex with ⟨⟨j, hjF⟩, hjne⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hjF, by simpa [v, hjF] using hjne⟩⟩
  -- Hitting time t_j > 0 for each j ∈ S
  let t : Fin n → ℝ := fun j => if 0 < v j then (1 - u j) / v j else (-1 - u j) / v j
  have ht_pos : ∀ j ∈ S, 0 < t j := by
    intro j hj
    have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
    have hjv : v j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hlt : |u j| < 1 := (Finset.mem_filter.mp hjF).2
    rcases abs_lt.mp hlt with ⟨hlo, hhi⟩
    dsimp only [t]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : v j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hjv
      exact div_pos_of_neg_of_neg (by linarith) hneg
  let Tset : Finset ℝ := S.image t
  have hTne : Tset.Nonempty := hSne.image t
  let tstar : ℝ := Tset.min' hTne
  have htstar_mem : tstar ∈ Tset := Finset.min'_mem Tset hTne
  rcases Finset.mem_image.mp htstar_mem with ⟨jstar, hjstarS, hjstar_eq⟩
  have htstar_pos : 0 < tstar := hjstar_eq ▸ ht_pos jstar hjstarS
  have htstar_le : ∀ j ∈ S, tstar ≤ t j := by
    intro j hj
    exact Finset.min'_le Tset (t j) (Finset.mem_image_of_mem t hj)
  let u' : Fin n → ℝ := fun j => u j + tstar * v j
  refine ⟨u', ?_, ?_, ?_⟩
  · intro j
    by_cases hjS : j ∈ S
    · have hjF : j ∈ F := (Finset.mem_filter.mp hjS).1
      have hjv : v j ≠ 0 := (Finset.mem_filter.mp hjS).2
      have hlt : |u j| < 1 := (Finset.mem_filter.mp hjF).2
      rcases abs_lt.mp hlt with ⟨hlo, hhi⟩
      have htle := htstar_le j hjS
      dsimp only [t] at htle
      dsimp only [u']
      rw [abs_le]
      split_ifs at htle with hpos
      · have hmul : tstar * v j ≤ 1 - u j := (le_div_iff₀ hpos).mp htle
        constructor <;> nlinarith
      · have hneg : v j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hjv
        have hmul : -1 - u j ≤ tstar * v j := (le_div_iff_of_neg hneg).mp htle
        constructor <;> nlinarith
    · have hv0 : v j = 0 := by
        by_cases hjF : j ∈ F
        · by_contra hne
          exact hjS (Finset.mem_filter.mpr ⟨hjF, hne⟩)
        · simp [v, hjF]
      simp [u', hv0, hbd j]
  · intro i
    have hlin : (∑ j : Fin n, M i j * u' j) =
        (∑ j : Fin n, M i j * u j) + tstar * (∑ j : Fin n, M i j * v j) := by
      simp only [u', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, hzero i, hv_sum i, mul_zero, add_zero]
  · -- fracSet u' ⊆ F.erase jstar
    have hsub : fracSet u' ⊆ F.erase jstar := by
      intro j hj
      have hjlt : |u' j| < 1 := (Finset.mem_filter.mp hj).2
      have hjF : j ∈ F := by
        by_contra hnot
        have hv0 : v j = 0 := by simp [v, hnot]
        have hu' : u' j = u j := by simp [u', hv0]
        rw [hu'] at hjlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩)
      have hjne : j ≠ jstar := by
        intro hEq
        subst hEq
        have hjv : v j ≠ 0 := (Finset.mem_filter.mp hjstarS).2
        have hval : |u' j| = 1 := by
          dsimp only [u']
          rw [← hjstar_eq]
          dsimp only [t]
          split_ifs with hpos
          · have : u j + (1 - u j) / v j * v j = 1 := by field_simp; ring
            rw [this]; norm_num
          · have : u j + (-1 - u j) / v j * v j = -1 := by field_simp; ring
            rw [this]; norm_num
        linarith
      exact Finset.mem_erase.mpr ⟨hjne, hjF⟩
    have hjstarF : jstar ∈ F := (Finset.mem_filter.mp hjstarS).1
    have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨jstar, hjstarF⟩
    calc (fracSet u').card ≤ (F.erase jstar).card := Finset.card_le_card hsub
      _ = F.card - 1 := Finset.card_erase_of_mem hjstarF
      _ < F.card := Nat.sub_lt hFpos (by omega)

/-- **Basic Feasible Solution Lemma:** For any `M : Fin K → Fin n → ℝ`, there exists
    `u : Fin n → ℝ` with `|u j| ≤ 1`, `M u = 0`, and `(fracSet u).card ≤ K`. -/
theorem exists_bfs_zero_sum {K n : ℕ} (M : Fin K → Fin n → ℝ) :
    ∃ u : Fin n → ℝ,
      (∀ j, |u j| ≤ 1) ∧
      (∀ i, ∑ j : Fin n, M i j * u j = 0) ∧
      (fracSet u).card ≤ K := by
  suffices h : ∀ m : ℕ, ∀ u : Fin n → ℝ,
      (fracSet u).card = m →
      (∀ j, |u j| ≤ 1) →
      (∀ i, ∑ j : Fin n, M i j * u j = 0) →
      ∃ u' : Fin n → ℝ,
        (∀ j, |u' j| ≤ 1) ∧
        (∀ i, ∑ j : Fin n, M i j * u' j = 0) ∧
        (fracSet u').card ≤ K by
    exact h (fracSet (0 : Fin n → ℝ)).card 0 rfl (fun _ => by simp) (fun _ => by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u hm hbd hzero
    by_cases hle : (fracSet u).card ≤ K
    · exact ⟨u, hbd, hzero, hle⟩
    · have hgt : K < (fracSet u).card := not_le.mp hle
      obtain ⟨u', hbd', hzero', hlt⟩ := bfs_pivot_step M u hbd hzero hgt
      exact ih (fracSet u').card (hm ▸ hlt) u' rfl hbd' hzero'

/-! ## Part 3: Deterministic Discrepancy Bound (`≤ K`) -/

/-- **Deterministic Discrepancy Theorem:** For any `K` centers `s : Fin K → 𝔽₂^n`,
    there exists `x₀ ∈ 𝔽₂^n` such that `|n - 2 * d(x₀, s i)| ≤ K` for all `i ∈ Fin K`. -/
theorem exists_balanced_point_deterministic {K n : ℕ} (s : Fin K → F2 n) :
    ∃ x : F2 n, ∀ i : Fin K, |(n : ℝ) - 2 * (hammingDist x (s i) : ℝ)| ≤ K := by
  let M : Fin K → Fin n → ℝ := fun i j => signF2 (s i j)
  obtain ⟨u, hbd, hzero, hcard⟩ := exists_bfs_zero_sum M
  let x : F2 n := fun j => if 0 ≤ u j then 0 else 1
  refine ⟨x, fun i => ?_⟩
  rw [← sum_signF2_dist]
  have hsub : (∑ j : Fin n, M i j * signF2 (x j)) =
      ∑ j ∈ fracSet u, M i j * (signF2 (x j) - u j) := by
    have hdiff : (∑ j : Fin n, M i j * signF2 (x j)) =
        ∑ j : Fin n, M i j * (signF2 (x j) - u j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hzero i, sub_zero]
    rw [hdiff]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hnot
    have hge : 1 ≤ |u j| := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩)
    have heq : |u j| = 1 := le_antisymm (hbd j) hge
    have hmatch : signF2 (x j) = u j := by
      rcases eq_or_eq_neg_of_abs_eq heq with hu1 | hum1
      · simp [x, hu1, signF2]
      · simp [x, hum1, signF2]
    simp [hmatch]
  change |∑ j : Fin n, M i j * signF2 (x j)| ≤ K
  rw [hsub]
  calc |∑ j ∈ fracSet u, M i j * (signF2 (x j) - u j)|
      ≤ ∑ j ∈ fracSet u, |M i j * (signF2 (x j) - u j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ fracSet u, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, signF2_abs, one_mul]
        have h1 := abs_le.mp (hbd j)
        dsimp only [x]
        split_ifs with hnonneg
        · simp only [signF2, ite_true]
          rw [abs_le]; constructor <;> linarith
        · simp only [signF2, one_ne_zero, ite_false]
          rw [abs_le]; constructor <;> linarith
    _ = ((fracSet u).card : ℝ) := by simp
    _ ≤ (K : ℝ) := by exact_mod_cast hcard

/-! ## Part 4: Exact Discrete Hoeffding Bound (`≤ √(2 K ln(2 K))`) -/

/-- **Hoeffding's 1-Variable Bernoulli MGF Lemma:**
    For all `p ∈ [0, 1]` and all `s : ℝ`, `p * exp s + (1 - p) ≤ exp (p * s + s^2 / 8)`. -/
lemma hoeffding_bernoulli_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    p * Real.exp s + (1 - p) ≤ Real.exp (p * s + s ^ 2 / 8) := by
  by_cases h0 : p = 0
  · subst h0; simp only [zero_mul, sub_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1; simp only [one_mul, sub_self, add_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
  have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hp1' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  let h : ℝ → ℝ := fun x => p * Real.exp x + (1 - p)
  have hh_pos : ∀ x : ℝ, 0 < h x := fun x => by
    dsimp only [h]; positivity
  let g : ℝ → ℝ := fun x => Real.log (h x) - p * x - x ^ 2 / 8
  let g' : ℝ → ℝ := fun x => (p * Real.exp x) / h x - p - x / 4
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hh_d : HasDerivAt h (p * Real.exp x) x := by
      have := (Real.hasDerivAt_exp x).const_mul p
      simpa [h] using this.add_const (1 - p)
    have hlog_d : HasDerivAt (fun t => Real.log (h t)) ((p * Real.exp x) / h x) x :=
      hh_d.log (hh_pos x).ne'
    have hlin_d : HasDerivAt (fun t => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have hsq_d : HasDerivAt (fun t => t ^ 2 / 8) (x / 4) x := by
      have h1 : HasDerivAt (fun t => t ^ 2 / 8) ((2 : ℝ) * x ^ (2 - 1) / 8) x :=
        (hasDerivAt_pow 2 x).div_const (8 : ℝ)
      have h2 : (2 : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by ring
      rwa [h2] at h1
    exact (hlog_d.sub hlin_d).sub hsq_d
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g'
      ((p * Real.exp x * (1 - p)) / (h x) ^ 2 - 1 / 4) x := by
    intro x
    have hh_d : HasDerivAt h (p * Real.exp x) x := by
      have := (Real.hasDerivAt_exp x).const_mul p
      simpa [h] using this.add_const (1 - p)
    have hnum_d : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hdiv_d := hnum_d.div hh_d (hh_pos x).ne'
    have hdiv_eq : (p * Real.exp x * h x - p * Real.exp x * (p * Real.exp x)) / h x ^ 2 =
        (p * Real.exp x * (1 - p)) / (h x) ^ 2 := by
      dsimp only [h]; ring
    rw [hdiv_eq] at hdiv_d
    have hsub1 := hdiv_d.sub_const p
    have hx4 : HasDerivAt (fun t => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const (4 : ℝ)
    exact hsub1.sub hx4
  have hg''_nonpos : ∀ x : ℝ, deriv g' x ≤ 0 := by
    intro x
    rw [(hg'_deriv x).deriv]
    have hden_pos : 0 < (h x) ^ 2 := sq_pos_of_pos (hh_pos x)
    rw [sub_nonpos, div_le_iff₀ hden_pos]
    dsimp only [h]
    nlinarith [sq_nonneg (p * Real.exp x - (1 - p))]
  have hg'_anti : Antitone g' :=
    antitone_of_deriv_nonpos (fun x => (hg'_deriv x).differentiableAt) hg''_nonpos
  have hg'0 : g' 0 = 0 := by
    dsimp only [g', h]; simp
  have hg0 : g 0 = 0 := by
    dsimp only [g, h]; simp
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x => (hg_deriv x).differentiableAt.continuousAt
  have hgle : g s ≤ 0 := by
    rcases le_total 0 s with h0s | hs0
    · have hanti : AntitoneOn g (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact hg_cont.continuousOn
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv]
          have : g' x ≤ g' 0 := hg'_anti (le_of_lt (by simpa using hx))
          linarith
      have := hanti Set.self_mem_Ici h0s h0s
      linarith
    · have hmono : MonotoneOn g (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact hg_cont.continuousOn
        · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hg_deriv x).deriv]
          have : g' 0 ≤ g' x := hg'_anti (le_of_lt (by simpa using hx))
          linarith
      have := hmono hs0 Set.self_mem_Iic hs0
      linarith
  have hlog_le : Real.log (h s) ≤ p * s + s ^ 2 / 8 := by
    dsimp only [g] at hgle; linarith
  calc h s = Real.exp (Real.log (h s)) := (Real.exp_log (hh_pos s)).symm
    _ ≤ Real.exp (p * s + s ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- Symmetric `{-1, +1}` Hoeffding MGF lemma: for `μ ∈ [-1, 1]` and `t : ℝ`,
    `((1 + μ)/2) * exp (t * (1 - μ)) + ((1 - μ)/2) * exp (t * (-1 - μ)) ≤ exp (t^2 / 2)`. -/
lemma hoeffding_sign_mgf {μ : ℝ} (hμ : |μ| ≤ 1) (t : ℝ) :
    ((1 + μ) / 2) * Real.exp (t * (1 - μ)) + ((1 - μ) / 2) * Real.exp (t * (-1 - μ))
      ≤ Real.exp (t ^ 2 / 2) := by
  have hμ' := abs_le.mp hμ
  let p : ℝ := (1 + μ) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith
  have hq : 1 - p = (1 - μ) / 2 := by dsimp only [p]; ring
  have hmgf := hoeffding_bernoulli_mgf hp0 hp1 (2 * t)
  have hmul := mul_le_mul_of_nonneg_left hmgf (Real.exp_pos (-2 * p * t)).le
  have hlhs : Real.exp (-2 * p * t) * (p * Real.exp (2 * t) + (1 - p)) =
      ((1 + μ) / 2) * Real.exp (t * (1 - μ)) + ((1 - μ) / 2) * Real.exp (t * (-1 - μ)) := by
    have e1 : -2 * p * t + 2 * t = t * (1 - μ) := by dsimp only [p]; ring
    have e2 : -2 * p * t = t * (-1 - μ) := by dsimp only [p]; ring
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp _) p, mul_assoc, ← Real.exp_add,
      e1, mul_comm (Real.exp _) (1 - p), e2, hq]
  have hrhs : Real.exp (-2 * p * t) * Real.exp (p * (2 * t) + (2 * t) ^ 2 / 8) =
      Real.exp (t ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith

/-- Product-sum identity for finite independent sign configurations `F → Bool`. -/
lemma finset_prod_two_sum {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α → ℝ) :
    (∑ v : α → Bool, ∏ j : α, (if v j then a j else b j)) =
      ∏ j : α, (a j + b j) := by
  have h := Fintype.prod_sum (fun (j : α) (c : Bool) => if c then a j else b j)
  rw [← h]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- **Sublinear Discrete Hoeffding Discrepancy Theorem:**
    For every `K ≥ 1`, every `n`, every `s : Fin K → 𝔽₂^n`, and every `t > √(2 K ln(2 K))`,
    there exists `x₀ ∈ 𝔽₂^n` such that `|n - 2 * d(x₀, s i)| < t` for ALL `i ∈ Fin K`.
    In particular, since `n - 2 * d(x₀, s i)` is an integer,
    `|n - 2 * d(x₀, s i)| ≤ ⌊√(2 K ln(2 K))⌋`! -/
theorem exists_balanced_point_hoeffding {K n : ℕ} (hK : 1 ≤ K) (s : Fin K → F2 n) :
    ∃ x : F2 n, ∀ i : Fin K,
      |(n : ℝ) - 2 * (hammingDist x (s i) : ℝ)| ≤ ⌊Real.sqrt (2 * (K : ℝ) * Real.log (2 * (K : ℝ)))⌋₊ := by
  classical
  let M : Fin K → Fin n → ℝ := fun i j => signF2 (s i j)
  obtain ⟨u, hbd, hzero, hcard⟩ := exists_bfs_zero_sum M
  let F := fracSet u
  let B_real : ℝ := Real.sqrt (2 * (K : ℝ) * Real.log (2 * (K : ℝ)))
  let t : ℝ := (⌊B_real⌋₊ : ℝ) + 1
  have hB_nonneg : 0 ≤ B_real := Real.sqrt_nonneg _
  have hBt : B_real < t := Nat.lt_floor_add_one B_real
  have ht_pos : 0 < t := lt_of_le_of_lt hB_nonneg hBt
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hlog_pos : 0 < Real.log (2 * (K : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h2Klog_pos : 0 < 2 * (K : ℝ) * Real.log (2 * (K : ℝ)) := by positivity
  have htsq : 2 * (K : ℝ) * Real.log (2 * (K : ℝ)) < t ^ 2 := by
    have hsq := Real.sq_sqrt h2Klog_pos.le
    rw [← hsq]
    exact sq_lt_sq' (by linarith) hBt
  -- For any sign assignment v : F → Bool, build the rounded vector x_v ∈ 𝔽₂^n
  let xOf (v : F → Bool) : F2 n := fun j =>
    if hj : j ∈ F then (if v ⟨j, hj⟩ then 0 else 1)
    else (if 0 ≤ u j then 0 else 1)
  let eps (b : Bool) : ℝ := if b then 1 else -1
  have hsign_xOf : ∀ (v : F → Bool) (j : Fin n),
      signF2 (xOf v j) - u j = if hj : j ∈ F then eps (v ⟨j, hj⟩) - u j else 0 := by
    intro v j
    by_cases hj : j ∈ F
    · simp only [xOf, hj, dite_true, eps]
      cases v ⟨j, hj⟩ <;> simp [signF2]
    · simp only [xOf, hj, dite_false]
      have hge : 1 ≤ |u j| := by
        by_contra hlt
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩)
      have heq : |u j| = 1 := le_antisymm (hbd j) hge
      rcases eq_or_eq_neg_of_abs_eq heq with hu1 | hum1
      · simp [hu1, signF2]
      · simp [hum1, signF2]
  -- Exact discrepancy formula for xOf v
  have hdisc : ∀ (v : F → Bool) (i : Fin K),
      (n : ℝ) - 2 * (hammingDist (xOf v) (s i) : ℝ) =
        ∑ j : F, M i j.1 * (eps (v j) - u j.1) := by
    intro v i
    rw [← sum_signF2_dist]
    have h1 : (∑ j : Fin n, M i j * signF2 (xOf v j)) =
        ∑ j : Fin n, M i j * (signF2 (xOf v j) - u j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hzero i, sub_zero]
    change (∑ j : Fin n, M i j * signF2 (xOf v j)) = _
    rw [h1]
    have h2 : (∑ j : Fin n, M i j * (signF2 (xOf v j) - u j)) =
        ∑ j ∈ F, M i j * (signF2 (xOf v j) - u j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ F) ?_
      intro j _ hnot
      rw [hsign_xOf v j]
      simp [hnot]
    rw [h2, ← Finset.sum_coe_sort F (fun j => M i j * (signF2 (xOf v j) - u j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsign_xOf v j.1]
    simp [j.2]
  -- Probability weights prob(v) = ∏ j : F, (1 + eps(v j) * u j) / 2
  let prob (v : F → Bool) : ℝ := ∏ j : F, (1 + eps (v j) * u j.1) / 2
  have hprob_nonneg : ∀ v : F → Bool, 0 ≤ prob v := by
    intro v
    apply Finset.prod_nonneg
    intro j _
    have hu := abs_le.mp (hbd j.1)
    cases v j <;> simp only [eps, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hprob_sum : (∑ v : F → Bool, prob v) = 1 := by
    have h := finset_prod_two_sum
      (fun j : F => (1 + u j.1) / 2)
      (fun j : F => (1 - u j.1) / 2)
    have hlhs : (∑ v : F → Bool, prob v) =
        ∑ v : F → Bool, ∏ j : F, (if v j then (1 + u j.1) / 2 else (1 - u j.1) / 2) := by
      refine Finset.sum_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
      cases v j
      · simp [eps]; ring
      · simp [eps]
    rw [hlhs, h]
    have hrhs : ∀ j : F, (1 + u j.1) / 2 + (1 - u j.1) / 2 = 1 := fun j => by ring
    simp [hrhs]
  -- MGF upper bound for any lam : ℝ and row i : Fin K
  let lam : ℝ := t / (K : ℝ)
  have hlam_pos : 0 < lam := div_pos ht_pos hK_pos
  have hmgf_bound : ∀ (σ : ℝ) (i : Fin K), |σ| = lam →
      (∑ v : F → Bool, prob v * Real.exp (σ * ∑ j : F, M i j.1 * (eps (v j) - u j.1)))
        ≤ Real.exp ((K : ℝ) * lam ^ 2 / 2) := by
    intro σ i hσ
    have hrewrite : ∀ v : F → Bool,
        prob v * Real.exp (σ * ∑ j : F, M i j.1 * (eps (v j) - u j.1)) =
        ∏ j : F, (if v j then ((1 + u j.1) / 2) * Real.exp (σ * M i j.1 * (1 - u j.1))
                  else ((1 - u j.1) / 2) * Real.exp (σ * M i j.1 * (-1 - u j.1))) := by
      intro v
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases v j
      · simp only [eps, Bool.false_eq_true, ↓reduceIte]
        congr 1
        · ring
        · congr 1; ring
      · simp only [eps, ↓reduceIte]
        congr 1
        · ring
        · congr 1; ring
    simp_rw [hrewrite]
    rw [finset_prod_two_sum]
    calc (∏ j : F, (((1 + u j.1) / 2) * Real.exp (σ * M i j.1 * (1 - u j.1)) +
                    ((1 - u j.1) / 2) * Real.exp (σ * M i j.1 * (-1 - u j.1))))
        ≤ ∏ _j : F, Real.exp (lam ^ 2 / 2) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro j _
            have hu := abs_le.mp (hbd j.1)
            have h1 : 0 ≤ (1 + u j.1) / 2 := by linarith
            have h2 : 0 ≤ (1 - u j.1) / 2 := by linarith
            positivity
          · intro j _
            have h1 := hoeffding_sign_mgf (hbd j.1) (σ * M i j.1)
            have hsq : (σ * M i j.1) ^ 2 = lam ^ 2 := by
              rw [mul_pow, ← sq_abs σ, ← sq_abs (M i j.1), hσ, signF2_abs, one_pow, mul_one]
            simpa [hsq] using h1
      _ = Real.exp ((F.card : ℝ) * (lam ^ 2 / 2)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
      _ ≤ Real.exp ((K : ℝ) * lam ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          have hFK : (F.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
          nlinarith [sq_nonneg lam]
  -- Now prove by contradiction that some v : F → Bool has |D_i(v)| < t for all i!
  have hex_v : ∃ v : F → Bool, ∀ i : Fin K,
      |(n : ℝ) - 2 * (hammingDist (xOf v) (s i) : ℝ)| < t := by
    by_contra hbad
    push Not at hbad
    -- For every v, ∑ i : Fin K, (exp(lam * D_i) + exp(-lam * D_i)) ≥ exp(lam * t)
    have hpt : ∀ v : F → Bool,
        Real.exp (lam * t) ≤ ∑ i : Fin K,
          (Real.exp (lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1)) +
           Real.exp (-lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1))) := by
      intro v
      rcases hbad v with ⟨i0, hi0⟩
      rw [hdisc v i0] at hi0
      have hterm_le : Real.exp (lam * t) ≤
          Real.exp (lam * ∑ j : F, M i0 j.1 * (eps (v j) - u j.1)) +
          Real.exp (-lam * ∑ j : F, M i0 j.1 * (eps (v j) - u j.1)) := by
        rcases le_abs.mp hi0 with hpos | hneg
        · have : Real.exp (lam * t) ≤ Real.exp (lam * ∑ j : F, M i0 j.1 * (eps (v j) - u j.1)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith [Real.exp_pos (-lam * ∑ j : F, M i0 j.1 * (eps (v j) - u j.1))]
        · have : Real.exp (lam * t) ≤ Real.exp (-lam * ∑ j : F, M i0 j.1 * (eps (v j) - u j.1)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith [Real.exp_pos (lam * ∑ j : F, M i0 j.1 * (eps (v j) - u j.1))]
      let gsum : Fin K → ℝ := fun i =>
        Real.exp (lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1)) +
        Real.exp (-lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1))
      exact hterm_le.trans (Finset.single_le_sum (f := gsum) (fun i _ => by dsimp [gsum]; positivity) (Finset.mem_univ i0))
    -- Average over prob v
    have havg : Real.exp (lam * t) ≤
        2 * (K : ℝ) * Real.exp ((K : ℝ) * lam ^ 2 / 2) := by
      calc Real.exp (lam * t)
          = ∑ v : F → Bool, prob v * Real.exp (lam * t) := by
              rw [← Finset.sum_mul, hprob_sum, one_mul]
        _ ≤ ∑ v : F → Bool, prob v * ∑ i : Fin K,
              (Real.exp (lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1)) +
               Real.exp (-lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1))) := by
              refine Finset.sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_left (hpt v) (hprob_nonneg v)
        _ = ∑ i : Fin K,
              ((∑ v : F → Bool, prob v * Real.exp (lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1))) +
               (∑ v : F → Bool, prob v * Real.exp (-lam * ∑ j : F, M i j.1 * (eps (v j) - u j.1)))) := by
              simp_rw [Finset.mul_sum, mul_add]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
        _ ≤ ∑ _i : Fin K, (Real.exp ((K : ℝ) * lam ^ 2 / 2) + Real.exp ((K : ℝ) * lam ^ 2 / 2)) := by
              refine Finset.sum_le_sum fun i _ => add_le_add
                (hmgf_bound lam i (abs_of_pos hlam_pos))
                (hmgf_bound (-lam) i (by rw [abs_neg, abs_of_pos hlam_pos]))
        _ = 2 * (K : ℝ) * Real.exp ((K : ℝ) * lam ^ 2 / 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    -- Yet exp(lam * t) > 2 * K * exp(K * lam^2 / 2) because lam * t - K * lam^2 / 2 = t^2 / (2K) > log(2K)!
    have hstrict : 2 * (K : ℝ) * Real.exp ((K : ℝ) * lam ^ 2 / 2) < Real.exp (lam * t) := by
      have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      rw [← Real.exp_log h2K_pos, ← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have hcalc : lam * t - (K : ℝ) * lam ^ 2 / 2 = t ^ 2 / (2 * (K : ℝ)) := by
        dsimp only [lam]; field_simp; ring
      have hdiv : Real.log (2 * (K : ℝ)) < t ^ 2 / (2 * (K : ℝ)) :=
        (lt_div_iff₀ h2K_pos).mpr (by linarith)
      linarith
    linarith
  rcases hex_v with ⟨v, hv⟩
  refine ⟨xOf v, fun i => ?_⟩
  -- Since |(n : ℤ) - 2 * d| is a natural number strictly less than ⌊B_real⌋₊ + 1, it is ≤ ⌊B_real⌋₊!
  have hlt := hv i
  let diffZ : ℤ := (n : ℤ) - 2 * (hammingDist (xOf v) (s i) : ℤ)
  have hcast : (n : ℝ) - 2 * (hammingDist (xOf v) (s i) : ℝ) = (diffZ : ℝ) := by
    simp [diffZ]
  rw [hcast] at hlt ⊢
  have habs_cast : |(diffZ : ℝ)| = ((diffZ.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs_cast] at hlt ⊢
  have hnat_lt : diffZ.natAbs < ⌊B_real⌋₊ + 1 := by
    have hlt' : ((diffZ.natAbs : ℕ) : ℝ) < ((⌊B_real⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [t] using hlt
    exact Nat.cast_lt.mp hlt'
  have hnat_le : diffZ.natAbs ≤ ⌊B_real⌋₊ := Nat.lt_succ_iff.mp hnat_lt
  exact Nat.cast_le.mpr hnat_le

/-! ## Part 5: Hamming Sphere Sumset Lemma & Symmetric Subspace Theorems -/

/-- **Hamming Sphere Sumset Lemma:**
    For any `w ≤ n` and any `z ∈ 𝔽₂^n` of even Hamming weight `|z| ≤ 2 * min w (n - w)`,
    there exist `x, y ∈ 𝔽₂^n` with `wt(x) = wt(y) = w` and `x + y = z`. -/
theorem hamming_sphere_sumset {n w : ℕ} (hw : w ≤ n) (z : F2 n)
    (heven : Even (hammingWeight z))
    (hwt : hammingWeight z ≤ 2 * min w (n - w)) :
    ∃ x y : F2 n, hammingWeight x = w ∧ hammingWeight y = w ∧ x + y = z := by
  classical
  rcases heven with ⟨r, hr⟩
  have hrm : r ≤ min w (n - w) := by omega
  have hrw : r ≤ w := le_trans hrm (min_le_left _ _)
  have hrnw : r ≤ n - w := le_trans hrm (min_le_right _ _)
  let supp : Finset (Fin n) := Finset.univ.filter (fun j => z j ≠ 0)
  have hsupp_card : supp.card = r + r := hr
  -- Split supp into P₁ of size r and P₂ = supp \ P₁ of size r
  obtain ⟨P₁, hP₁sub, hP₁card⟩ := Finset.exists_subset_card_eq (s := supp) (n := r) (by omega)
  let P₂ : Finset (Fin n) := supp \ P₁
  have hP₂card : P₂.card = r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP₁sub, hsupp_card, hP₁card]; omega
  -- Pick Q ⊆ suppᶜ of size w - r
  have hcompl_card : suppᶜ.card = n - (r + r) := by
    rw [Finset.card_compl, Fintype.card_fin, hsupp_card]
  obtain ⟨Q, hQsub, hQcard⟩ :=
    Finset.exists_subset_card_eq (s := suppᶜ) (n := w - r) (by omega)
  let x : F2 n := fun j => if j ∈ P₁ ∪ Q then 1 else 0
  let y : F2 n := fun j => if j ∈ P₂ ∪ Q then 1 else 0
  have hdisj1 : Disjoint P₁ Q := by
    rw [Finset.disjoint_left]
    intro j hj1 hjQ
    have hjs : j ∈ supp := hP₁sub hj1
    have hjc : j ∈ suppᶜ := hQsub hjQ
    exact (Finset.mem_compl.mp hjc) hjs
  have hdisj2 : Disjoint P₂ Q := by
    rw [Finset.disjoint_left]
    intro j hj2 hjQ
    have hjs : j ∈ supp := (Finset.mem_sdiff.mp hj2).1
    have hjc : j ∈ suppᶜ := hQsub hjQ
    exact (Finset.mem_compl.mp hjc) hjs
  have hwt_ind : ∀ S : Finset (Fin n),
      hammingWeight (fun j : Fin n => if j ∈ S then (1 : ZMod 2) else 0) = S.card := by
    intro S
    unfold hammingWeight
    congr 1
    ext j
    simp
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [hwt_ind, Finset.card_union_of_disjoint hdisj1, hP₁card, hQcard]; omega
  · rw [hwt_ind, Finset.card_union_of_disjoint hdisj2, hP₂card, hQcard]; omega
  · ext j
    change (if j ∈ P₁ ∪ Q then (1 : ZMod 2) else 0) +
           (if j ∈ P₂ ∪ Q then (1 : ZMod 2) else 0) = z j
    by_cases hjQ : j ∈ Q
    · have hjc : j ∉ supp := Finset.mem_compl.mp (hQsub hjQ)
      have hzj : z j = 0 := by
        by_contra hne
        exact hjc (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hjQ, hzj]
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    · by_cases hj1 : j ∈ P₁
      · have hjs : j ∈ supp := hP₁sub hj1
        have hzj : z j = 1 := by
          have hne : z j ≠ 0 := (Finset.mem_filter.mp hjs).2
          generalize z j = v at hne
          fin_cases v
          · exact absurd rfl hne
          · rfl
        have hj2 : j ∉ P₂ := fun h => (Finset.mem_sdiff.mp h).2 hj1
        simp [hj1, hj2, hjQ, hzj]
      · by_cases hjs : j ∈ supp
        · have hj2 : j ∈ P₂ := Finset.mem_sdiff.mpr ⟨hjs, hj1⟩
          have hzj : z j = 1 := by
            have hne : z j ≠ 0 := (Finset.mem_filter.mp hjs).2
            generalize z j = v at hne
            fin_cases v
            · exact absurd rfl hne
            · rfl
          simp [hj1, hj2, hjQ, hzj]
        · have hj2 : j ∉ P₂ := fun h => hjs (Finset.mem_sdiff.mp h).1
          have hzj : z j = 0 := by
            by_contra hne
            exact hjs (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hj1, hj2, hjQ, hzj]

/-- A set `A ⊆ 𝔽₂^n` is permutation-invariant (Hamming-weight-defined) if membership
    depends only on `hammingWeight`. -/
def IsSymmetricSet {n : ℕ} (A : Set (F2 n)) : Prop :=
  ∀ x y : F2 n, hammingWeight x = hammingWeight y → x ∈ A → y ∈ A

/-- Linear subspace of `𝔽₂^n` fixing the first `m` coordinates to `0` and requiring
    even parity on the remaining coordinates (codimension `≤ m + 1`). -/
def evenLowWeightSubspace (n m : ℕ) : Submodule (ZMod 2) (F2 n) where
  carrier := {z : F2 n | (∀ j : Fin n, j.val < m → z j = 0) ∧ (∑ j : Fin n, z j) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun j hj => by simp [ha1 j hj, hb1 j hj], ?_⟩
    simp [Finset.sum_add_distrib, ha2, hb2]
  smul_mem' := by
    intro c a ⟨ha1, ha2⟩
    refine ⟨fun j hj => by simp [ha1 j hj], ?_⟩
    simp [← Finset.mul_sum, ha2]

lemma evenLowWeightSubspace_even_weight {n m : ℕ} {z : F2 n}
    (hz : z ∈ evenLowWeightSubspace n m) : Even (hammingWeight z) := by
  have hsum : (∑ j : Fin n, z j) = 0 := hz.2
  have hmod : ((hammingWeight z : ℕ) : ZMod 2) = 0 := by
    have h1 : (∑ j : Fin n, z j) = ∑ j : Fin n, (if z j ≠ 0 then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases zmod2_eq_zero_or_one (z j) with h | h <;> simp [h]
    rw [h1, Finset.sum_boole] at hsum
    exact hsum
  have hdvd : 2 ∣ hammingWeight z := (ZMod.natCast_eq_zero_iff (hammingWeight z) 2).mp hmod
  exact even_iff_two_dvd.mpr hdvd

lemma evenLowWeightSubspace_weight_le {n m : ℕ} {z : F2 n}
    (hz : z ∈ evenLowWeightSubspace n m) : hammingWeight z ≤ n - m := by
  have hsub : Finset.univ.filter (fun j : Fin n => z j ≠ 0) ⊆
      Finset.univ.filter (fun j : Fin n => m ≤ j.val) := by
    intro j hj
    have hne : z j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    by_contra hlt
    exact hne (hz.1 j (not_le.mp hlt))
  have hcard : (Finset.univ.filter (fun j : Fin n => m ≤ j.val)).card = n - m := by
    have hcompl : (Finset.univ.filter (fun j : Fin n => j.val < m)).card = min n m := by
      have hbij : (Finset.univ.filter (fun j : Fin n => j.val < m)).card =
          (Finset.univ : Finset (Fin (min n m))).card := by
        refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j : Fin n => j.val < m)) =>
            ⟨j.val, lt_min j.isLt (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
          (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩,
            Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n => j.val < m)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at htot
    omega
  exact (Finset.card_le_card hsub).trans hcard.le

lemma evenLowWeightSubspace_codim (n m : ℕ) :
    n ≤ Module.finrank (ZMod 2) (evenLowWeightSubspace n m) + (m + 1) := by
  let L : F2 n →ₗ[ZMod 2] F2 (m + 1) :=
    { toFun := fun z k =>
        if hk : k.val < m then
          (if hkn : k.val < n then z ⟨k.val, hkn⟩ else 0)
        else ∑ j : Fin n, z j
      map_add' := fun a b => by
        ext k; by_cases hk : k.val < m <;> by_cases hkn : k.val < n <;>
          simp [hk, hkn, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext k; by_cases hk : k.val < m <;> by_cases hkn : k.val < n <;>
          simp [hk, hkn, ← Finset.mul_sum] }
  have hker_le : LinearMap.ker L ≤ evenLowWeightSubspace n m := by
    intro z hz
    rw [LinearMap.mem_ker] at hz
    refine ⟨fun j hj => ?_, ?_⟩
    · have hk := congr_fun hz ⟨j.val, Nat.lt_succ_of_lt hj⟩
      simp [L, hj, j.isLt] at hk
      exact hk
    · have hk := congr_fun hz ⟨m, Nat.lt_succ_self m⟩
      simp [L] at hk
      exact hk
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_F2] at hrank
  have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ m + 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.range L)
        ≤ Module.finrank (ZMod 2) (F2 (m + 1)) := Submodule.finrank_le _
      _ = m + 1 := finrank_F2 (m + 1)
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker L) ≤
      Module.finrank (ZMod 2) (evenLowWeightSubspace n m) :=
    Submodule.finrank_mono hker_le
  omega

/-- Generic bridge: if there is `x₀ ∈ 𝔽₂^n` with `|n - 2 * d(x₀, s)| ≤ B` for all `s ∈ S`,
    and `A` is any translate of a symmetric set with `A + S = 𝔽₂^n`, then `A + A`
    contains `evenLowWeightSubspace n B` (codimension `≤ B + 1`). -/
theorem symmetric_sumset_subspace_of_discrepancy {n B : ℕ}
    (A : Set (F2 n)) (t0 : F2 n)
    (hsym : IsSymmetricSet ((fun x => x + t0) ⁻¹' A))
    (S : Finset (F2 n)) (hcover : A + (S : Set (F2 n)) = Set.univ)
    (hdisc : ∃ x0 : F2 n, ∀ s ∈ S, |(n : ℝ) - 2 * (hammingDist x0 (s + t0) : ℝ)| ≤ B) :
    ∃ V : Submodule (ZMod 2) (F2 n),
      (V : Set (F2 n)) ⊆ A + A ∧ n ≤ Module.finrank (ZMod 2) V + (B + 1) := by
  rcases hdisc with ⟨x0, hx0⟩
  -- x0 ∈ A + S, so ∃ a ∈ A, s ∈ S with a + s = x0, i.e. a + t0 = x0 + (s + t0)!
  have hmem : x0 ∈ A + (S : Set (F2 n)) := by rw [hcover]; trivial
  rcases Set.mem_add.mp hmem with ⟨a, ha, s, hs, has⟩
  let a0 : F2 n := a + t0
  have ha0_eq : a0 = x0 + (s + t0) := by
    calc a0 = a + (s + s) + t0 := by rw [f2_add_self, add_zero]
      _ = (a + s) + (s + t0) := by abel
      _ = x0 + (s + t0) := by rw [has]
  let w0 : ℕ := hammingWeight a0
  have hw0_le : w0 ≤ n := hammingWeight_le a0
  have hbd_real : |(n : ℝ) - 2 * (w0 : ℝ)| ≤ (B : ℝ) := by
    have hdist : hammingDist x0 (s + t0) = w0 := by
      unfold hammingDist
      rw [← ha0_eq]
    rw [← hdist]
    exact hx0 s hs
  have hmin_bound : n - B ≤ 2 * min w0 (n - w0) := by
    have h1 := abs_le.mp hbd_real
    have h2 : (n : ℝ) - (B : ℝ) ≤ 2 * (w0 : ℝ) := by linarith
    have h3 : (n : ℝ) - (B : ℝ) ≤ 2 * ((n : ℝ) - (w0 : ℝ)) := by linarith
    have h2' : n - B ≤ 2 * w0 := by
      have : (n : ℤ) - (B : ℤ) ≤ 2 * (w0 : ℤ) := by exact_mod_cast h2
      omega
    have h3' : n - B ≤ 2 * (n - w0) := by
      have : (n : ℤ) - (B : ℤ) ≤ 2 * ((n : ℤ) - (w0 : ℤ)) := by exact_mod_cast h3
      omega
    omega
  refine ⟨evenLowWeightSubspace n B, ?_, evenLowWeightSubspace_codim n B⟩
  intro z hz
  have heven := evenLowWeightSubspace_even_weight hz
  have hwt_le := (evenLowWeightSubspace_weight_le hz).trans hmin_bound
  obtain ⟨x, y, hwx, hwy, hxy⟩ := hamming_sphere_sumset hw0_le z heven hwt_le
  have ha0_sym : a0 ∈ (fun u => u + t0) ⁻¹' A := by
    change (a + t0) + t0 ∈ A
    rw [f2_add_cancel_right]
    exact ha
  have hxA : x + t0 ∈ A := hsym a0 x hwx.symm ha0_sym
  have hyA : y + t0 ∈ A := hsym a0 y hwy.symm ha0_sym
  refine Set.mem_add.mpr ⟨x + t0, hxA, y + t0, hyA, ?_⟩
  calc (x + t0) + (y + t0) = (x + y) + (t0 + t0) := by abel
    _ = z := by rw [f2_add_self, add_zero, hxy]

/-- **Theorem 3a (Deterministic Symmetric Resolution of Ben Green's Problem 52, All `n, K`).**
    Every translated permutation-invariant set `A ⊆ 𝔽₂^n` with an additive complement `S`
    of size `K` has a linear subspace of codimension `≤ K + 1` inside `A + A`. -/
theorem green52_symmetric_deterministic {n K : ℕ}
    (A : Set (F2 n)) (t0 : F2 n)
    (hsym : IsSymmetricSet ((fun x => x + t0) ⁻¹' A))
    (S : Finset (F2 n)) (hK : S.card = K)
    (hcover : A + (S : Set (F2 n)) = Set.univ) :
    ∃ V : Submodule (ZMod 2) (F2 n),
      (V : Set (F2 n)) ⊆ A + A ∧ n ≤ Module.finrank (ZMod 2) V + (K + 1) := by
  classical
  let e : Fin K ≃ {s : F2 n // s ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hK])).symm
  obtain ⟨x0, hx0⟩ := exists_balanced_point_deterministic (fun i : Fin K => (e i).1 + t0)
  apply symmetric_sumset_subspace_of_discrepancy A t0 hsym S hcover
  refine ⟨x0, fun s hs => ?_⟩
  simpa using hx0 (e.symm ⟨s, hs⟩)

/-- **Theorem 3b (Sublinear Hoeffding Resolution of Ben Green's Problem 52, All `n, K ≥ 1`).**
    Every translated permutation-invariant set `A ⊆ 𝔽₂^n` with an additive complement `S`
    of size `K ≥ 1` has a linear subspace of codimension `≤ ⌊√(2 K ln(2 K))⌋ + 1` inside `A + A`,
    matching the Hosseini–Alweiss `Ω(√K)` lower bound up to `√(log K)`. -/
theorem green52_symmetric_sublinear {n K : ℕ} (hKpos : 1 ≤ K)
    (A : Set (F2 n)) (t0 : F2 n)
    (hsym : IsSymmetricSet ((fun x => x + t0) ⁻¹' A))
    (S : Finset (F2 n)) (hK : S.card = K)
    (hcover : A + (S : Set (F2 n)) = Set.univ) :
    ∃ V : Submodule (ZMod 2) (F2 n),
      (V : Set (F2 n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V + (⌊Real.sqrt (2 * (K : ℝ) * Real.log (2 * (K : ℝ)))⌋₊ + 1) := by
  classical
  let e : Fin K ≃ {s : F2 n // s ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hK])).symm
  obtain ⟨x0, hx0⟩ := exists_balanced_point_hoeffding hKpos (fun i : Fin K => (e i).1 + t0)
  apply symmetric_sumset_subspace_of_discrepancy A t0 hsym S hcover
  refine ⟨x0, fun s hs => ?_⟩
  simpa using hx0 (e.symm ⟨s, hs⟩)

/-! ## Part 6: Sharp `K = 4` Covering Radius Lower Bound (`ρ(S) ≥ n/2 - 1`) -/

/-- Fast O(16)-depth lookup of the 256-entry witness table (16 rows × 16 columns)
    so pure-kernel \decide\ checks all 256 cases well within default \maxRecDepth\. -/
def fourCenterWitnessRow (hi : ℕ) : List ℕ :=
  match hi with
  | 0  => [ 0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  1,  0,  1,  2,  1]
  | 1  => [ 0,  0,  0,  1,  0,  1,  6,  1,  0,  1,  2,  1,  4,  1,  2,  3]
  | 2  => [ 0,  0,  0,  1,  0,  1,  2,  1,  0,  1,  2,  1,  4,  1,  2,  3]
  | 3  => [ 0,  1,  2,  1, 16,  1,  2,  3, 16,  1,  2,  3,  4,  5,  6,  3]
  | 4  => [ 0,  0,  0,  1,  0,  1,  4,  1,  0,  1,  2,  1,  4,  1,  2,  3]
  | 5  => [ 0,  1, 16,  1,  4,  1,  4,  5, 16,  1,  2,  3,  4,  5,  6,  3]
  | 6  => [ 0,  1,  2,  1,  4,  1,  2,  3,  8,  1,  2,  3,  4,  5,  6,  3]
  | 7  => [16,  1,  2,  3,  4,  5,  6,  3,  8,  9, 18,  3, 20,  5,  6,  7]
  | 8  => [ 0,  0,  0,  1,  0,  1,  2,  1,  0,  1,  2,  1,  4,  1,  2,  3]
  | 9  => [ 0,  1,  2,  1,  4,  1,  2,  3,  8,  1,  2,  3,  4,  5,  6,  3]
  | 10 => [ 0,  1,  2,  1,  4,  1,  2,  3,  8,  1,  2,  3,  4,  5,  6,  3]
  | 11 => [16,  1,  2,  3,  4,  5,  6,  3,  8,  9, 10,  3, 20,  5,  6,  7]
  | 12 => [ 0,  1,  2,  1,  4,  1,  2,  3,  8,  1,  2,  3,  4,  5,  6,  3]
  | 13 => [16,  1,  2,  3,  4,  5,  6,  3,  8,  9, 18,  3, 12,  5,  6,  7]
  | 14 => [32,  1,  2,  3,  4,  5,  6,  3,  8,  9, 10,  3, 12,  5,  6,  7]
  | _  => [16, 17, 18,  3, 20,  5,  6,  7, 24,  9, 10, 11, 12, 13, 14,  7]

def fourCenterWitness (m : ℕ) : ℕ :=
  (fourCenterWitnessRow (m / 16)).getD (m % 16) 0

/-- Pure-kernel check that every 8-bit parity mask \m : Fin 256\ satisfies the 4-center bound
    using \ourCenterWitness m\. Checked by \decide\ (zero ative_decide\). -/
def checkMask4 (m : Fin 256) : Bool :=
  let u := fourCenterWitness m.val
  let okZero := (List.range 8).all fun v => if m.val.testBit v then true else !u.testBit v
  let s  := (List.range 8).countP fun v => m.val.testBit v
  let d0 := (List.range 8).countP fun v => m.val.testBit v && u.testBit v
  let d1 := (List.range 8).countP fun v => m.val.testBit v && (u.testBit v != v.testBit 0)
  let d2 := (List.range 8).countP fun v => m.val.testBit v && (u.testBit v != v.testBit 1)
  let d3 := (List.range 8).countP fun v => m.val.testBit v && (u.testBit v != v.testBit 2)
  okZero && decide (s ≤ 2 * d0 + 2) && decide (s ≤ 2 * d1 + 2) &&
            decide (s ≤ 2 * d2 + 2) && decide (s ≤ 2 * d3 + 2)

lemma checkMask4_row (a : Fin 16) :
    ∀ b : Fin 16, checkMask4 ⟨16 * a.val + b.val, by omega⟩ = true := by
  fin_cases a <;> decide

lemma checkMask4_all : ∀ m : Fin 256, checkMask4 m = true := by
  intro m
  have h := checkMask4_row ⟨m.val / 16, by omega⟩ ⟨m.val % 16, by omega⟩
  have heq : (⟨16 * (m.val / 16) + m.val % 16, by omega⟩ : Fin 256) = m :=
    Fin.ext (Nat.div_add_mod m.val 16)
  rwa [heq] at h

lemma countP_range8_eq_card_filter (q : Fin 8 → Bool) :
    (List.range 8).countP (fun v => if h : v < 8 then q ⟨v, h⟩ else false) =
      (Finset.univ.filter (fun v : Fin 8 => q v = true)).card := by
  have h1 : (Finset.univ : Finset (Fin 8)) = (List.finRange 8).toFinset := by decide
  rw [Finset.card_filter]
  have hsum : (∑ v : Fin 8, if q v = true then (1 : ℕ) else 0) =
      (List.finRange 8).countP (fun v => q v) := by
    rw [List.countP_eq_length_filter]
    have hmap : ∀ (l : List (Fin 8)), l.Nodup →
        (∑ v ∈ l.toFinset, if q v = true then (1 : ℕ) else 0) = (l.filter (fun v => q v)).length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have hnot : a ∉ t.toFinset := by simpa using (List.nodup_cons.mp hl).1
        rw [List.toFinset_cons, Finset.sum_insert hnot, ih (List.nodup_cons.mp hl).2]
        cases hqa : q a <;> simp [hqa, Nat.add_comm]
    rw [h1, hmap (List.finRange 8) (List.nodup_finRange 8)]
  rw [hsum]
  simp [List.range_succ, List.finRange_succ, List.countP_cons, List.countP_nil]

/-- Exact parity-atom decision lemma for 4 centers (256 cases, verified in pure Lean kernel). -/
lemma four_center_parity_atom_bound :
    ∀ p : Fin 8 → Bool, ∃ u : Fin 8 → Bool,
      (∀ v : Fin 8, p v = false → u v = false) ∧
      let s : ℕ := (Finset.univ.filter (fun v : Fin 8 => p v = true)).card
      let d0 : ℕ := (Finset.univ.filter (fun v : Fin 8 => p v = true ∧ u v = true)).card
      let d1 : ℕ := (Finset.univ.filter (fun v : Fin 8 => p v = true ∧ (u v != v.val.testBit 0))).card
      let d2 : ℕ := (Finset.univ.filter (fun v : Fin 8 => p v = true ∧ (u v != v.val.testBit 1))).card
      let d3 : ℕ := (Finset.univ.filter (fun v : Fin 8 => p v = true ∧ (u v != v.val.testBit 2))).card
      s ≤ 2 * d0 + 2 ∧ s ≤ 2 * d1 + 2 ∧ s ≤ 2 * d2 + 2 ∧ s ≤ 2 * d3 + 2 := by
  intro p
  let mval : ℕ :=
    (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
    (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
    (if p 6 then 64 else 0) + (if p 7 then 128 else 0)
  have hm_lt : mval < 256 := by
    dsimp only [mval]
    cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;>
    cases p 4 <;> cases p 5 <;> cases p 6 <;> cases p 7 <;> decide
  let m : Fin 256 := ⟨mval, hm_lt⟩
  have hbit_m : ∀ v : Fin 8, m.val.testBit v.val = p v := by
    intro v
    have htest : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Fin 8),
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
         (if b6 then 64 else 0) + (if b7 then 128 else 0)).testBit k.val =
        match k with
        | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
        | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 := by
      decide
    have h := htest (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) v
    change _ = p v
    rw [h]
    match v with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl
  have hok := checkMask4_all m
  unfold checkMask4 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hokZero, h0⟩, h1⟩, h2⟩, h3⟩
  let uval : ℕ := fourCenterWitness m.val
  let u : Fin 8 → Bool := fun v => uval.testBit v.val
  have hcnt : ∀ (f : ℕ → Bool) (q : Fin 8 → Bool),
      (∀ v : Fin 8, f v.val = q v) →
      (List.range 8).countP f = (Finset.univ.filter (fun v : Fin 8 => q v = true)).card := by
    intro f q hfq
    rw [← countP_range8_eq_card_filter q]
    exact List.countP_congr fun v hv => by
      have hlt : v < 8 := List.mem_range.mp hv
      simp [hlt, hfq ⟨v, hlt⟩]
  have hand_card : ∀ (q1 q2 : Fin 8 → Bool),
      (Finset.univ.filter (fun v : Fin 8 => q1 v = true ∧ q2 v = true)).card =
      (Finset.univ.filter (fun v : Fin 8 => (q1 v && q2 v) = true)).card := by
    intro q1 q2; congr 1; ext v; simp [Bool.and_eq_true]
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hpv
    rw [List.all_eq_true] at hokZero
    have hv := hokZero v.val (List.mem_range.mpr v.isLt)
    rw [hbit_m v, hpv] at hv
    simpa [u, uval] using hv
  · rw [hand_card,
        ← hcnt (fun v => m.val.testBit v) p (fun v => hbit_m v),
        ← hcnt (fun v => m.val.testBit v && uval.testBit v) (fun v => p v && u v)
            (fun v => by rw [hbit_m v])]
    exact h0
  · rw [hand_card,
        ← hcnt (fun v => m.val.testBit v) p (fun v => hbit_m v),
        ← hcnt (fun v => m.val.testBit v && (uval.testBit v != v.testBit 0))
            (fun v => p v && (u v != v.val.testBit 0))
            (fun v => by rw [hbit_m v])]
    exact h1
  · rw [hand_card,
        ← hcnt (fun v => m.val.testBit v) p (fun v => hbit_m v),
        ← hcnt (fun v => m.val.testBit v && (uval.testBit v != v.testBit 1))
            (fun v => p v && (u v != v.val.testBit 1))
            (fun v => by rw [hbit_m v])]
    exact h2
  · rw [hand_card,
        ← hcnt (fun v => m.val.testBit v) p (fun v => hbit_m v),
        ← hcnt (fun v => m.val.testBit v && (uval.testBit v != v.testBit 2))
            (fun v => p v && (u v != v.val.testBit 2))
            (fun v => by rw [hbit_m v])]
    exact h3

/-- **Theorem 3c (Sharp 4-Center Covering Radius Lower Bound in All Dimensions `n`).**
    For every `n : ℕ` and every 4 centers `s : Fin 4 → 𝔽₂^n`, there exists `x₀ ∈ 𝔽₂^n`
    such that `n ≤ 2 * d(x₀, s i) + 2` for all `i ∈ Fin 4`.
    Consequently, no Hamming ball `B(0, r)` with a 4-element additive complement can
    have radius `< n/2 - 1`, so its sumset `2 B(0, r) = B(0, 2r)` ALWAYS contains a
    coordinate subspace of codimension at most `2`! -/
theorem covering_radius_four_centers {n : ℕ} (s : Fin 4 → F2 n) :
    ∃ x : F2 n, ∀ i : Fin 4, n ≤ 2 * hammingDist x (s i) + 2 := by
  classical
  -- Translate by s 0 so center 0 is 0; shift back at the end.
  let c1 : F2 n := s 1 + s 0
  let c2 : F2 n := s 2 + s 0
  let c3 : F2 n := s 3 + s 0
  -- Assign each coordinate j : Fin n its atom type atom j : Fin 8
  let bitOf (a : ZMod 2) : ℕ := if a = 0 then 0 else 1
  let atom (j : Fin n) : Fin 8 :=
    ⟨bitOf (c1 j) + 2 * bitOf (c2 j) + 4 * bitOf (c3 j), by
      dsimp only [bitOf]; split_ifs <;> omega⟩
  -- For each atom v : Fin 8, let I v = {j | atom j = v}
  let I (v : Fin 8) : Finset (Fin n) := Finset.univ.filter (fun j => atom j = v)
  let p (v : Fin 8) : Bool := decide ((I v).card % 2 = 1)
  obtain ⟨u, hu_zero, hd0, hd1, hd2, hd3⟩ := four_center_parity_atom_bound p
  -- Inside each atom I v of size 2*q + (if p v then 1 else 0), pick a subset H v ⊆ I v
  -- of size (I v).card / 2 + (if u v then 1 else 0)!
  have hH_ex : ∀ v : Fin 8, ∃ H : Finset (Fin n),
      H ⊆ I v ∧ H.card = (I v).card / 2 + (if u v then 1 else 0) := by
    intro v
    apply Finset.exists_subset_card_eq
    by_cases hp : p v = true
    · have hodd : (I v).card % 2 = 1 := of_decide_eq_true hp
      cases u v <;> simp <;> omega
    · have hpf : p v = false := Bool.eq_false_iff.mpr hp
      have huf : u v = false := hu_zero v hpf
      simp [huf]; omega
  choose H hHsub hHcard using hH_ex
  -- Define y : F2 n by y j = 1 iff j ∈ H (atom j)
  let y : F2 n := fun j => if j ∈ H (atom j) then 1 else 0
  -- Compute hammingWeight (y + c) by summing over the 8 disjoint atoms I v!
  have hwt_decomp : ∀ (t : Fin 8 → Bool) (f : F2 n),
      (∀ j : Fin n, (f j ≠ 0) ↔ ((j ∈ H (atom j)) != t (atom j))) →
      hammingWeight f =
        ∑ v : Fin 8, if t v then ((I v).card - (H v).card) else (H v).card := by
    intro t f hf
    unfold hammingWeight
    have hpart : Finset.univ.filter (fun j : Fin n => f j ≠ 0) =
        Finset.univ.biUnion (fun v : Fin 8 => (I v).filter (fun j => f j ≠ 0)) := by
      ext j
      simp [I]
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases htv : t v = true
      · have hfilt : (I v).filter (fun j => f j ≠ 0) = I v \ H v := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hjI, hfj⟩
            have hat : atom j = v := (Finset.mem_filter.mp hjI).2
            rw [hf j, hat, htv] at hfj
            refine ⟨hjI, fun hjH => ?_⟩
            simp [hjH] at hfj
          · rintro ⟨hjI, hjnotH⟩
            have hat : atom j = v := (Finset.mem_filter.mp hjI).2
            refine ⟨hjI, (hf j).mpr ?_⟩
            simp [hat, htv, hjnotH]
        rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr (hHsub v), htv]; simp
      · have htvf : t v = false := Bool.eq_false_iff.mpr htv
        have hfilt : (I v).filter (fun j => f j ≠ 0) = H v := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjI, hfj⟩
            have hat : atom j = v := (Finset.mem_filter.mp hjI).2
            rw [hf j, hat, htvf] at hfj
            simpa using hfj
          · intro hjH
            have hjI : j ∈ I v := hHsub v hjH
            have hat : atom j = v := (Finset.mem_filter.mp hjI).2
            refine ⟨hjI, (hf j).mpr ?_⟩
            simp [hat, htvf, hjH]
        rw [hfilt, htvf]; simp
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 : atom j = v1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj1).1).2
      have h2 : atom j = v2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).1).2
      exact hne (h1.symm.trans h2)
  have hsum_I : (∑ v : Fin 8, (I v).card) = n := by
    have hpart : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion I := by
      ext j; simp [I]
    have hcard := congr_arg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
  -- Helper: given atom target t : Fin 8 → Bool, relate 2 * (∑ v, contrib) vs n!
  have hbound_atom : ∀ (t : Fin 8 → Bool),
      (Finset.univ.filter (fun v : Fin 8 => p v = true)).card ≤
        2 * (Finset.univ.filter (fun v : Fin 8 => p v = true ∧ (u v != t v))).card + 2 →
      n ≤ 2 * (∑ v : Fin 8, if t v then ((I v).card - (H v).card) else (H v).card) + 2 := by
    intro t hpar
    -- Compare each atom v:
    -- 2 * contrib(v) = (I v).card - (if p v then 1 else 0) + 2 * (if p v ∧ (u v != t v) then 1 else 0)!
    have hatom_eq : ∀ v : Fin 8,
        2 * (if t v then ((I v).card - (H v).card) else (H v).card) +
          (if p v = true then 1 else 0) =
        (I v).card + 2 * (if p v = true ∧ (u v != t v) then 1 else 0) := by
      intro v
      have hHc := hHcard v
      have hHle : (H v).card ≤ (I v).card := Finset.card_le_card (hHsub v)
      by_cases hp : p v = true
      · have hodd : (I v).card % 2 = 1 := of_decide_eq_true hp
        cases htv : t v <;> cases huv : u v <;> simp [hp, huv] at hHc hHle ⊢ <;> omega
      · have hpf : p v = false := Bool.eq_false_iff.mpr hp
        have huf : u v = false := hu_zero v hpf
        have hev : (I v).card % 2 = 0 := by
          have : ¬ ((I v).card % 2 = 1) := by
            intro h; exact hp (decide_eq_true h)
          omega
        cases htv : t v <;> simp [hpf, huf] at hHc hHle ⊢ <;> omega
    have hsum_eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl
      (fun v _ => hatom_eq v)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_I] at hsum_eq
    have hc1 : (∑ v : Fin 8, if p v = true then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun v : Fin 8 => p v = true)).card := by simp
    have hc2 : (∑ v : Fin 8, if p v = true ∧ (u v != t v) then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun v : Fin 8 => p v = true ∧ (u v != t v))).card := by simp
    rw [hc1, hc2] at hsum_eq
    omega
  -- Check bit extraction from atom j
  have hbit0 : ∀ j : Fin n, (atom j).val.testBit 0 = decide (c1 j ≠ 0) := by
    intro j
    dsimp only [atom, bitOf]
    rcases zmod2_eq_zero_or_one (c1 j) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c2 j) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (c3 j) with h3 | h3 <;> (simp [h1, h2, h3]; try decide)
  have hbit1 : ∀ j : Fin n, (atom j).val.testBit 1 = decide (c2 j ≠ 0) := by
    intro j
    dsimp only [atom, bitOf]
    rcases zmod2_eq_zero_or_one (c1 j) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c2 j) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (c3 j) with h3 | h3 <;> (simp [h1, h2, h3]; try decide)
  have hbit2 : ∀ j : Fin n, (atom j).val.testBit 2 = decide (c3 j ≠ 0) := by
    intro j
    dsimp only [atom, bitOf]
    rcases zmod2_eq_zero_or_one (c1 j) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c2 j) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (c3 j) with h3 | h3 <;> (simp [h1, h2, h3]; try decide)
  -- Finally set x := y + s 0!
  refine ⟨y + s 0, fun i => ?_⟩
  match i with
  | ⟨0, _⟩ =>
    have hd : hammingDist (y + s 0) (s 0) = hammingWeight y := by
      unfold hammingDist; rw [f2_add_cancel_right]
    change n ≤ 2 * hammingDist (y + s 0) (s 0) + 2
    rw [hd, hwt_decomp (fun _ => false) y (fun j => by simp [y])]
    apply hbound_atom (fun _ => false)
    simpa using hd0
  | ⟨1, _⟩ =>
    have hd : hammingDist (y + s 0) (s 1) = hammingWeight (y + c1) := by
      unfold hammingDist; congr 1; dsimp only [c1]; abel
    change n ≤ 2 * hammingDist (y + s 0) (s 1) + 2
    rw [hd, hwt_decomp (fun v => v.val.testBit 0) (y + c1)]
    · exact hbound_atom (fun v => v.val.testBit 0) hd1
    · intro j
      rw [hbit0 j]
      change (y j + c1 j ≠ 0) ↔ (decide (j ∈ H (atom j)) != decide (c1 j ≠ 0))
      dsimp only [y]
      by_cases hj : j ∈ H (atom j) <;>
        (rcases zmod2_eq_zero_or_one (c1 j) with h1 | h1 <;> simp [hj, h1, CharTwo.add_self_eq_zero])
  | ⟨2, _⟩ =>
    have hd : hammingDist (y + s 0) (s 2) = hammingWeight (y + c2) := by
      unfold hammingDist; congr 1; dsimp only [c2]; abel
    change n ≤ 2 * hammingDist (y + s 0) (s 2) + 2
    rw [hd, hwt_decomp (fun v => v.val.testBit 1) (y + c2)]
    · exact hbound_atom (fun v => v.val.testBit 1) hd2
    · intro j
      rw [hbit1 j]
      change (y j + c2 j ≠ 0) ↔ (decide (j ∈ H (atom j)) != decide (c2 j ≠ 0))
      dsimp only [y]
      by_cases hj : j ∈ H (atom j) <;>
        (rcases zmod2_eq_zero_or_one (c2 j) with h2 | h2 <;> simp [hj, h2, CharTwo.add_self_eq_zero])
  | ⟨3, _⟩ =>
    have hd : hammingDist (y + s 0) (s 3) = hammingWeight (y + c3) := by
      unfold hammingDist; congr 1; dsimp only [c3]; abel
    change n ≤ 2 * hammingDist (y + s 0) (s 3) + 2
    rw [hd, hwt_decomp (fun v => v.val.testBit 2) (y + c3)]
    · exact hbound_atom (fun v => v.val.testBit 2) hd3
    · intro j
      rw [hbit2 j]
      change (y j + c3 j ≠ 0) ↔ (decide (j ∈ H (atom j)) != decide (c3 j ≠ 0))
      dsimp only [y]
      by_cases hj : j ∈ H (atom j) <;>
        (rcases zmod2_eq_zero_or_one (c3 j) with h3 | h3 <;> simp [hj, h3, CharTwo.add_self_eq_zero])

end Green52
