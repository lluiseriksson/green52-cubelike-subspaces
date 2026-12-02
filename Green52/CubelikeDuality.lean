/-
Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Cubelike Graph Duality for Ben Green's Open Problem 52

We establish the exact duality between additive complements in `𝔽₂^n`
(`A + S = 𝔽₂^n`, `|S| = K`) and proper `K`-colorings of cubelike graphs
`Cay(𝔽₂^n, B)`, together with the converse transversal lift for `K = 2^r`.
-/

open scoped Pointwise

namespace Green52

/-- The `n`-dimensional binary vector space `𝔽₂^n = Fin n → ZMod 2`. -/
abbrev F2 (n : ℕ) := Fin n → ZMod 2

/-- In `𝔽₂^n`, every vector is its own additive inverse (`x + x = 0`). -/
lemma f2_add_self {n : ℕ} (x : F2 n) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

/-- In `𝔽₂^n`, subtraction coincides with addition. -/
lemma f2_sub_eq_add {n : ℕ} (x y : F2 n) : x - y = x + y := by
  ext i
  exact CharTwo.sub_eq_add (x i) (y i)

/-- Cancel `x + (x + y) = y` in `𝔽₂^n`. -/
lemma f2_add_cancel_left {n : ℕ} (x y : F2 n) : x + (x + y) = y := by
  rw [← add_assoc, f2_add_self, zero_add]

/-- Cancel `(x + y) + y = x` in `𝔽₂^n`. -/
lemma f2_add_cancel_right {n : ℕ} (x y : F2 n) : (x + y) + y = x := by
  rw [add_assoc, f2_add_self, add_zero]

/-- The vector space dimension of `F2 n` over `ZMod 2` is `n`. -/
lemma finrank_F2 (n : ℕ) : Module.finrank (ZMod 2) (F2 n) = n :=
  Module.finrank_fin_fun (ZMod 2)

/-- A subset `B ⊆ 𝔽₂^n` defines a cubelike graph `Cay(𝔽₂^n, B)` when `0 ∉ B`.
    A proper `K`-coloring is a map `c : 𝔽₂^n → Fin K` such that `x + y ∈ B → c x ≠ c y`. -/
def IsProperCubelikeColoring {n K : ℕ} (B : Set (F2 n)) (c : F2 n → Fin K) : Prop :=
  ∀ x y : F2 n, x + y ∈ B → c x ≠ c y

/-- `Cay(𝔽₂^n, B)` is `K`-colorable if it admits a proper `K`-coloring. -/
def IsCubelikeColorable {n : ℕ} (B : Set (F2 n)) (K : ℕ) : Prop :=
  ∃ c : F2 n → Fin K, IsProperCubelikeColoring B c

/-- `Cay(𝔽₂^n, B)` has linear chromatic number `≤ 2^d` (equivalently, admits an
    independent linear subspace of codimension `≤ d`). -/
def HasIndepSubspaceCodim {n : ℕ} (B : Set (F2 n)) (d : ℕ) : Prop :=
  ∃ V : Submodule (ZMod 2) (F2 n),
    (∀ v ∈ V, v ∉ B) ∧ n ≤ Module.finrank (ZMod 2) V + d

/-- Equivalent formulation: an independent subspace of codimension `≤ d` is the same as
    a linear map `L : 𝔽₂^n →ₗ 𝔽₂^d` whose kernel is disjoint from `B` (a linear `2^d`-coloring). -/
theorem hasIndepSubspaceCodim_of_linearMap {n d : ℕ} {B : Set (F2 n)}
    (L : F2 n →ₗ[ZMod 2] F2 d) (hL : ∀ x y : F2 n, x + y ∈ B → L x ≠ L y) :
    HasIndepSubspaceCodim B d := by
  refine ⟨LinearMap.ker L, ?_, ?_⟩
  · intro v hv hvB
    have h0 : (0 : F2 n) + v ∈ B := by simpa using hvB
    have hne := hL 0 v h0
    rw [LinearMap.mem_ker] at hv
    simp [hv] at hne
  · have hrank := LinearMap.finrank_range_add_finrank_ker L
    rw [finrank_F2] at hrank
    have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ d := by
      calc Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) (F2 d) := Submodule.finrank_le _
        _ = d := finrank_F2 d
    omega

/-- **Theorem 1a (Additive Complement → Cubelike Coloring).**
    If `A ⊆ 𝔽₂^n` has an additive complement `S` of size `K` (`A + S = 𝔽₂^n`),
    then the cubelike graph `Cay(𝔽₂^n, (A + A)ᶜ)` is `K`-colorable. -/
theorem cubelikeColorable_of_additiveComplement {n K : ℕ}
    (A : Set (F2 n)) (S : Finset (F2 n)) (hK : S.card = K)
    (hcover : A + (S : Set (F2 n)) = Set.univ) :
    IsCubelikeColorable (A + A)ᶜ K := by
  classical
  -- Enumerate S by an equivalence Fin K ≃ S
  let e : Fin K ≃ {s : F2 n // s ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hK])).symm
  -- For each x ∈ F2 n, pick i : Fin K such that x + (e i).1 ∈ A
  have hex : ∀ x : F2 n, ∃ i : Fin K, x + (e i).1 ∈ A := by
    intro x
    have hx : x ∈ A + (S : Set (F2 n)) := by rw [hcover]; trivial
    rcases Set.mem_add.mp hx with ⟨a, ha, s, hs, hax⟩
    refine ⟨e.symm ⟨s, hs⟩, ?_⟩
    have hval : (e (e.symm ⟨s, hs⟩)).1 = s := by simp
    rw [hval, ← hax]
    have : a + s + s = a := f2_add_cancel_right a s
    rw [this]
    exact ha
  choose c hc using hex
  refine ⟨c, ?_⟩
  intro x y hxy hceq
  have hxA : x + (e (c x)).1 ∈ A := hc x
  have hyA : y + (e (c x)).1 ∈ A := hceq ▸ hc y
  apply hxy
  refine Set.mem_add.mpr ⟨x + (e (c x)).1, hxA, y + (e (c x)).1, hyA, ?_⟩
  calc (x + (e (c x)).1) + (y + (e (c x)).1)
      = (x + y) + ((e (c x)).1 + (e (c x)).1) := by abel
    _ = x + y := by rw [f2_add_self, add_zero]

/-- **Theorem 1b (Subspace Containment ↔ Independent Subspace).**
    `A + A` contains a linear subspace of codimension `≤ d` if and only if
    `Cay(𝔽₂^n, (A + A)ᶜ)` has an independent linear subspace of codimension `≤ d`. -/
theorem sumset_contains_subspace_iff_hasIndepSubspace {n d : ℕ} (A : Set (F2 n)) :
    (∃ V : Submodule (ZMod 2) (F2 n),
        (V : Set (F2 n)) ⊆ A + A ∧ n ≤ Module.finrank (ZMod 2) V + d) ↔
      HasIndepSubspaceCodim (A + A)ᶜ d := by
  constructor
  · rintro ⟨V, hV, hdim⟩
    exact ⟨V, fun v hv hnot => hnot (hV hv), hdim⟩
  · rintro ⟨V, hV, hdim⟩
    refine ⟨V, fun v hv => ?_, hdim⟩
    by_contra hnot
    exact hV v hv hnot

/-- **Theorem 1c (Converse Transversal Lift for `K = 2^r`).**
    Given any proper `2^r`-coloring `f : 𝔽₂^m → 𝔽₂^r` of a cubelike graph
    `Cay(𝔽₂^m, B)` (with `0 ∉ B`), the transversal
    `A_f = {(f w, w) | w ∈ 𝔽₂^m} ⊆ 𝔽₂^r × 𝔽₂^m` has additive complement
    `S = 𝔽₂^r × {0}` of size `2^r`, and its sumset intersects `{0} × 𝔽₂^m`
    in a set disjoint from `{0} × B`. -/
theorem cubelike_transversal_lift {r m : ℕ} (B : Set (F2 m))
    (f : F2 m → F2 r) (hf : ∀ x y : F2 m, x + y ∈ B → f x ≠ f y) :
    let A : Set (F2 r × F2 m) := {p | p.1 = f p.2}
    let S : Set (F2 r × F2 m) := {p | p.2 = 0}
    A + S = Set.univ ∧
    ∀ z ∈ B, ((0 : F2 r), z) ∉ A + A := by
  intro A S
  constructor
  · ext ⟨u, w⟩
    simp only [Set.mem_univ, iff_true]
    refine Set.mem_add.mpr ⟨(f w, w), rfl, (u + f w, 0), rfl, ?_⟩
    ext i
    · change f w i + (u i + f w i) = u i
      rw [add_comm (u i)]
      exact congr_fun (f2_add_cancel_left (f w) u) i
    · change w i + 0 = w i
      simp
  · intro z hzB hmem
    rcases Set.mem_add.mp hmem with ⟨⟨u1, w1⟩, h1, ⟨u2, w2⟩, h2, hsum⟩
    have h1' : u1 = f w1 := h1
    have h2' : u2 = f w2 := h2
    have hw : w1 + w2 = z := congr_arg Prod.snd hsum
    have hu : f w1 + f w2 = 0 := by
      have := congr_arg Prod.fst hsum
      simpa [h1', h2'] using this
    have heq : f w1 = f w2 := by
      calc f w1 = f w1 + 0 := by rw [add_zero]
        _ = f w1 + (f w1 + f w2) := by rw [hu]
        _ = f w2 := f2_add_cancel_left (f w1) (f w2)
    exact hf w1 w2 (hw.symm ▸ hzB) heq

/-- Converting a linear subspace inside `A + A` to an affine subspace inside `A + A`,
    matching the exact signature of `FormalConjectures/GreensOpenProblems/52.lean`. -/
lemma affineSubspace_of_submodule {n d : ℕ} {A : Set (F2 n)}
    (V : Submodule (ZMod 2) (F2 n))
    (hV : (V : Set (F2 n)) ⊆ A + A)
    (hdim : n ≤ Module.finrank (ZMod 2) V + d) :
    ∃ W : AffineSubspace (ZMod 2) (F2 n),
      (W : Set (F2 n)) ⊆ A + A ∧ n ≤ Module.finrank (ZMod 2) W.direction + d := by
  refine ⟨V.toAffineSubspace, ?_, ?_⟩
  · exact hV
  · have hdir : V.toAffineSubspace.direction = V := Submodule.toAffineSubspace_direction V
    rw [hdir]
    exact hdim

end Green52
