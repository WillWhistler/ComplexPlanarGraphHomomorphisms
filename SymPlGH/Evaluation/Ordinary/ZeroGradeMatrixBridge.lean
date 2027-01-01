module

public import SymPlGH.Evaluation.Ordinary.GradeShiftCable
public import SymPlGH.Evaluation.Structural.CodeOpening
public import SymPlGH.Evaluation.Ordinary.ClassStateCodePass

/-!
# The passage of a state reads through the code: matrix form

See Section 17: bending the two V ports of W into an adjacent pair gives
`(W ⊗ I) Ω_V = Σ_i y_i ⊗ vec(W_i)`, which is fixed by `I_Y ⊗ P_K`. The code
projection fixes the vector of every element of the code (`codePK_vec_mem`), so the bent passage
`σ̃(z, (i, j)) = W_z(i, j)` of a state whose blocks lie in the code is fixed by `1 ⊗ P_K`
(`blockState_fixed`), and the passage is read through it by the code reader:
`W_z(e', e) = Σ_q σ̃(z, q) ρ(e', (q, e))` (`cableW_eq_reader`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The code projection fixes the vector of an atom. -/
theorem codePK_vec_atom (b : C.A) :
    codePK C *ᵥ (fun q : Fin n × Fin n => C.P b q.1 q.2) = fun q => C.P b q.1 q.2 := by
  funext ⟨i, j⟩
  have tr : ∀ a, ∑ q : Fin n × Fin n, star (C.P a q.1 q.2) * C.P b q.1 q.2 =
      if a = b then (C.d : ℂ) else 0 := by
    intro a
    have h := congrArg Matrix.trace (atom_mul_atom C a b)
    have e : ∀ x y, star (C.P a x y) = C.P a y x := fun x y => by
      have := congrFun (congrFun (C.herm a) y) x
      simpa [Matrix.conjTranspose_apply] using this
    have lhs : ∑ q : Fin n × Fin n, star (C.P a q.1 q.2) * C.P b q.1 q.2 = (C.P a * C.P b).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, e]
      rw [Finset.sum_comm]
    rw [lhs, h]
    split_ifs with hab
    · exact C.rank a
    · simp
  simp only [Matrix.mulVec, dotProduct, codePK, codeIso, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ q : Fin n × Fin n, C.P a i j / (Real.sqrt C.d : ℂ) *
      star (C.P a q.1 q.2 / (Real.sqrt C.d : ℂ)) * C.P b q.1 q.2 =
      C.P a i j / ((Real.sqrt C.d : ℂ) * (Real.sqrt C.d : ℂ)) *
        ∑ q : Fin n × Fin n, star (C.P a q.1 q.2) * C.P b q.1 q.2 := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
  simp only [this, tr, sqrt_d_sq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp [C.d_ne_zero]

/-- **The code projection fixes the vector of every element of the code.** -/
theorem codePK_vec_mem {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ C.code) :
    codePK C *ᵥ (fun q : Fin n × Fin n => X q.1 q.2) = fun q => X q.1 q.2 := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact codePK_vec_atom C b
  | zero =>
    show codePK C *ᵥ (0 : Fin n × Fin n → ℂ) = 0
    exact Matrix.mulVec_zero _
  | add x y _ _ hx hy =>
    have e : (fun q : Fin n × Fin n => (x + y) q.1 q.2) =
        (fun q => x q.1 q.2) + (fun q => y q.1 q.2) := rfl
    rw [e, Matrix.mulVec_add, hx, hy]
  | smul r x _ hx =>
    have e : (fun q : Fin n × Fin n => (r • x) q.1 q.2) = r • (fun q => x q.1 q.2) := rfl
    rw [e, Matrix.mulVec_smul, hx]

section Cable

variable {Y : Type} [Fintype Y] [DecidableEq Y] (c : Y × Fin n → Fin n × Y → ℂ)

/-- **The bent passage** of a state: `σ̃(z, (i, j)) = W_z(i, j)`. -/
def blockState (t : Y → ℂ) (p : Y × (Fin n × Fin n)) : ℂ := cableW c t (p.1, p.2.1) p.2.2

/-- The bent passage of a state with blocks in the code is fixed by `1 ⊗ P_K`. -/
theorem blockState_fixed {t : Y → ℂ} (hW : ∀ z, cableBlock c t z ∈ C.code) (z : Y)
    (q : Fin n × Fin n) :
    ∑ q', codePK C q q' * blockState c t (z, q') = blockState c t (z, q) := by
  have h := congrFun (codePK_vec_mem C (hW z)) q
  simpa [Matrix.mulVec, dotProduct, cableBlock, blockState] using h

/-- **The passage reads through the code**: `W_z(e', e) = Σ_q σ̃(z, q) ρ_K(e', (q, e))` for the
code reader `ρ_K = ρ (P_K ⊗ 1)`. -/
theorem cableW_eq_reader {t : Y → ℂ} (hW : ∀ z, cableBlock c t z ∈ C.code) (z : Y) (e' e : Fin n) :
    cableW c t (z, e') e = ∑ q, blockState c t (z, q) * codeReader C e' (q, e) := by
  have hr : ∀ q : Fin n × Fin n, codeReader C e' (q, e) = codePK C (e', e) q := by
    intro q
    simp only [codeReader, readerFull, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_and, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single e']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [hr]
  rw [show cableW c t (z, e') e = blockState c t (z, (e', e)) from rfl,
    ← blockState_fixed C c hW z (e', e)]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

end Cable

end SymPlGH.Evaluation.Ordinary
