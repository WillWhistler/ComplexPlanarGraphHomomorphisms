module

public import SymPlGH.Evaluation.Ordinary.ClassAtomPermutation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code charge of a state whose passage permutes the atoms

See Section 17. If the
blocks of the passage of a state twist an operator `X` into `X'` (`X W_yᵀ = W_yᵀ X'`), the cabled
passage of the code pair sends `vec X ⊗ t` to `t ⊗ vec X'` (`cable_passes_twisted`). With the atom
permutation of the blocks (`exists_atom_perm`), the passage of the code pair past a state sends the
vector of each transposed atom `P_bᵀ` to that of `P_{σ b}ᵀ` (`stateCharge_passage`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open Matrix
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Abstract

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
  (h : CableLaws c)
include h

/-- If `X` and `X'` intertwine the transposed cable blocks of a state, then the cable passes the
    twisted pair, written entrywise. -/
theorem cable_passes_twisted {t : Y → ℂ} {X X' : Matrix (Fin n) (Fin n) ℂ}
    (hcomm : ∀ y, X * (cableBlock c t y)ᵀ = (cableBlock c t y)ᵀ * X') (y : Y) (x₁' x₂' : Fin n) :
    ∑ x₁, ∑ x₂, ∑ y', (∑ y'', c (y, x₁') (x₁, y'') * c (y'', x₂') (x₂, y')) *
        X x₁ x₂ * t y' = t y * X' x₁' x₂' := by
  have step1 : ∀ x₁, ∑ x₂, ∑ y', (∑ y'', c (y, x₁') (x₁, y'') *
        c (y'', x₂') (x₂, y')) * X x₁ x₂ * t y' =
      ∑ y'', c (y, x₁') (x₁, y'') * (X * (cableBlock c t y'')ᵀ) x₁ x₂' := by
    intro x₁
    simp only [cableBlock, cableW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    refine Finset.sum_congr rfl fun y'' _ => ?_
    ring
  simp only [step1, hcomm]
  have inner : ∀ z, ∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * cableW c t (y'', z) x₁ =
      if x₁' = z then t y else 0 := by
    intro z
    have e : ∀ x₁ y'', cableW c t (y'', z) x₁ = ∑ y', star (c (y', z) (x₁, y'')) * t y' := by
      intro x₁ y''
      simp only [cableW]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [h.symm]
    simp only [e, Finset.mul_sum]
    have swap : ∀ x₁, ∑ y'', ∑ y', c (y, x₁') (x₁, y'') * (star (c (y', z) (x₁, y'')) * t y') =
        ∑ y', t y' * (∑ y'', c (y, x₁') (x₁, y'') * star (c (y', z) (x₁, y''))) := by
      intro x₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      ring
    simp only [swap]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hc : ∀ y', ∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * star (c (y', z) (x₁, y'')) =
        if y = y' ∧ x₁' = z then 1 else 0 := by
      intro y'
      have h2 := congrFun (congrFun h.coisometry (y, x₁')) (y', z)
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq, Matrix.of_apply] using h2
    simp only [hc, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  calc ∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * ((cableBlock c t y'')ᵀ * X') x₁ x₂'
      = ∑ z, (∑ x₁, ∑ y'', c (y, x₁') (x₁, y'') * cableW c t (y'', z) x₁) * X' z x₂' := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, cableBlock, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = t y * X' x₁' x₂' := by
        simp only [inner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Abstract

section Pair

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- **The code charge of a state of the pair**: if the blocks of its passage permute the atoms by
`σ`, the cabled passage of the code pair sends the vector of `P_bᵀ` beside `t` to `t` beside the
vector of `P_{σ b}ᵀ`. -/
theorem stateCharge_passage {t : Fin n × Fin n → ℂ} (σ : C.A ≃ C.A)
    (hσ : ∀ y b, stateBlock D t y * C.P b = C.P (σ b) * stateBlock D t y)
    (b : C.A) (y : Fin n × Fin n) (x₁' x₂' : Fin n) :
    ∑ x₁, ∑ x₂, ∑ y', (∑ y'', pairCable D (y, x₁') (x₁, y'') * pairCable D (y'', x₂') (x₂, y')) *
        (C.P b)ᵀ x₁ x₂ * t y' = t y * (C.P (σ b))ᵀ x₁' x₂' := by
  have laws : CableLaws (pairCable D) := wordCable_laws D (codePK C) pair
  refine cable_passes_twisted laws (t := t) (fun y => ?_) y x₁' x₂'
  have := congrArg Matrix.transpose (hσ y b)
  simp only [Matrix.transpose_mul] at this
  exact this

end Pair

end SymPlGH.Evaluation.Ordinary
