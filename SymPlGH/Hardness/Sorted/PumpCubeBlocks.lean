module

public import SymPlGH.Hardness.Sorted.PumpCubePowers
public import SymPlGH.Hardness.Sorted.PumpSubsetProducts
public import SymPlGH.Problem.NonnegativeTensorTwinQuotient
public import SymPlGH.Problem.CubePolynomialFrame
public import SymPlGH.FiniteType.PumpArrays

/-!
# The blocks of a nonnegative pump with constant diagonal

Sections 19 and 28: by the nonnegative
classification each support block of a positive semidefinite pump with
constant positive diagonal `δ` is `δ J_m ⊗ ⊗ W(σ_s)` with `0 < σ_s < 1`
after the coordinates with parameter one are merged into the all-ones
factor.

* `exists_strictBlock`: the merging of the unit parameters.
* `pow_apply_of_frame`, `rowSum_of_frame`: powers and row sums of a block
  `δ J_m ⊗ D`.
* `count_one_subsetProducts`: the empty product is the only subset
  product equal to one.
* `not_isPump_of_mul_self`: a matrix with `R R = c R` is no pump.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset PlanarHom.Boolean
open scoped BigOperators

/-- Merging the coordinates with parameter one into the all-ones factor. -/
theorem exists_strictBlock {D : Type} [Fintype D] (M : Matrix D D ℝ) (δ : ℝ) {k d : ℕ}
    (hk : 0 < k) (ρ : Fin d → ℝ) (bounded : ∀ j, 0 < ρ j ∧ ρ j ≤ 1)
    (eqv : D ≃ Fin k × Cube d) (read : ∀ i j, M i j = δ * tensor ρ (eqv i).2 (eqv j).2) :
    ∃ (m e : ℕ) (σ : Fin e → ℝ) (E : D ≃ Fin m × (Fin e → Bool)), 0 < m ∧
      (∀ s, 0 < σ s ∧ σ s < 1) ∧ ∀ i j, M i j = δ * frameTable σ (E i).2 (E j).2 := by
  classical
  let A := {j : Fin d // ρ j ≠ 1}
  let I := {j : Fin d // ¬ ρ j ≠ 1}
  let act := SymPlGH.TwoSorted.activeIsingAxis ρ
  let split : (Fin d → Bool) ≃ (A → Bool) × (I → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun j => ρ j ≠ 1) (fun _ => Bool)
  let cubeA : (A → Bool) ≃ (Fin (Fintype.card A) → Bool) := Equiv.arrowCongr act.symm (Equiv.refl _)
  let E : D ≃ Fin (Fintype.card (Fin k × (I → Bool))) × (Fin (Fintype.card A) → Bool) :=
    eqv.trans ((Equiv.prodCongr (Equiv.refl _) (split.trans (Equiv.prodComm _ _))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Fintype.equivFin _) cubeA)))
  refine ⟨_, _, SymPlGH.TwoSorted.isingActiveParameter ρ, E, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨(⟨0, hk⟩, fun _ => false)⟩
  · intro s
    have h := bounded (act s).val
    exact ⟨h.1, lt_of_le_of_ne h.2 (act s).property⟩
  · intro i j
    rw [read]
    congr 1
    have hi : (E i).2 = SymPlGH.TwoSorted.isingActiveSite ρ (eqv i).2 := rfl
    have hj : (E j).2 = SymPlGH.TwoSorted.isingActiveSite ρ (eqv j).2 := rfl
    rw [hi, hj]
    exact SymPlGH.TwoSorted.cubeCoordinateProduct_eq_active ρ (eqv i).2 (eqv j).2

section Frame

variable {D : Type} [Fintype D] [DecidableEq D] (M : Matrix D D ℝ) (δ : ℝ) {m e : ℕ}
  (σ : Fin e → ℝ) (E : D ≃ Fin m × (Fin e → Bool))
  (read : ∀ i j, M i j = δ * frameTable σ (E i).2 (E j).2)
include read

/-- A sum over a frame block of a function of the cube coordinate is `m` times the sum over the
    cube. -/
theorem sum_over_frame (f : (Fin e → Bool) → ℝ) : ∑ l, f (E l).2 = m * ∑ y, f y := by
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  simp

/-- Every row sum of a frame-form block is `δ m ∏ (1 + σ_s)`. -/
theorem rowSum_of_frame (i : D) : ∑ j, M i j = δ * m * ∏ s, (1 + σ s) := by
  simp only [read]
  rw [sum_over_frame M δ σ E read (fun y => δ * frameTable σ (E i).2 y), ← Finset.mul_sum,
    frameTable_rowSum]
  ring

/-- The entries of the powers of a frame-form block are given by the frame powers. -/
theorem pow_apply_of_frame : ∀ (n : ℕ) (i j : D),
    (M ^ (n + 1)) i j = δ ^ (n + 1) * m ^ n * framePow σ (n + 1) (E i).2 (E j).2 := by
  intro n
  induction n with
  | zero => intro i j; rw [zero_add, pow_one, read, framePow_one]; ring
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, read]
    rw [sum_over_frame M δ σ E read (fun y => δ ^ (n + 1) * m ^ n * framePow σ (n + 1) (E i).2 y *
      (δ * frameTable σ y (E j).2))]
    have : ∑ y, δ ^ (n + 1) * m ^ n * framePow σ (n + 1) (E i).2 y * (δ * frameTable σ y (E j).2) =
        δ ^ (n + 2) * m ^ n * ∑ y, framePow σ (n + 1) (E i).2 y * frameTable σ y (E j).2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, framePow_succ]
    ring

end Frame

/-- For values in `(0, 1)`, exactly one subset product equals one, and all subset products lie in
    `(0, 1]`. -/
theorem count_one_subsetProducts (X : Multiset ℝ) (hX : ∀ x ∈ X, 0 < x ∧ x < 1) :
    (subsetProducts X).count 1 = 1 ∧ ∀ p ∈ subsetProducts X, 0 < p ∧ p ≤ 1 := by
  induction X using Multiset.induction with
  | empty => rw [subsetProducts_zero]; simp
  | cons a X ih =>
    obtain ⟨c1, range⟩ := ih fun x hx => hX x (Multiset.mem_cons_of_mem hx)
    obtain ⟨a0, a1⟩ := hX a (Multiset.mem_cons_self a X)
    rw [subsetProducts_cons]
    refine ⟨?_, ?_⟩
    · rw [Multiset.count_add, c1, add_eq_left, Multiset.count_eq_zero]
      intro h
      obtain ⟨p, hp, hp1⟩ := Multiset.mem_map.mp h
      obtain ⟨p0, p1⟩ := range p hp
      have : a * p < 1 := by nlinarith
      exact this.ne hp1
    · intro p hp
      rcases Multiset.mem_add.mp hp with hp | hp
      · exact range p hp
      · obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.mp hp
        obtain ⟨p0, p1⟩ := range p' hp'
        exact ⟨mul_pos a0 p0, by nlinarith⟩

/-- A matrix with `R R = c R` has at most one positive eigenvalue. -/
theorem not_isPump_of_mul_self {C : Type} [Fintype C] [DecidableEq C] (R : Matrix C C ℝ) (c : ℝ)
    (h : R * R = c • R) : ¬ SymPlGH.FiniteType.IsPump R := by
  rintro ⟨-, psd, i, j, hi, hj, ne⟩
  have value (k : C) (hk : 0 < psd.isHermitian.eigenvalues k) :
      psd.isHermitian.eigenvalues k = c := by
    set v := ⇑(psd.isHermitian.eigenvectorBasis k)
    set lam := psd.isHermitian.eigenvalues k
    have ev : R *ᵥ v = lam • v := psd.isHermitian.mulVec_eigenvectorBasis k
    have two : (R * R) *ᵥ v = (lam * lam) • v := by
      rw [← Matrix.mulVec_mulVec, ev, Matrix.mulVec_smul, ev, smul_smul]
    rw [h, Matrix.smul_mulVec, ev, smul_smul] at two
    have vne : v ≠ 0 := by
      intro hv
      have := (psd.isHermitian.eigenvectorBasis).orthonormal.1 k
      rw [show (psd.isHermitian.eigenvectorBasis k : EuclideanSpace ℝ C) = 0 from by
        ext x; exact congrFun hv x] at this
      simp at this
    obtain ⟨x, hx⟩ := Function.ne_iff.mp vne
    have := congrFun two x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this hx
    have := mul_right_cancel₀ hx this
    nlinarith
  exact ne ((value i hi).trans (value j hj).symm)

end SymPlGH.Hardness.Sorted.Channel
