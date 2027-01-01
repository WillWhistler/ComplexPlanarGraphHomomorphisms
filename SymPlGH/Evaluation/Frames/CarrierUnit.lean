module

public import SymPlGH.Evaluation.Frames.CarrierHomOpened
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids

/-!
# The unit carrier and the counit of a carrier (Lemma 13.19)

Lemma 13.19 (the unit object passes every code by the literal exchange), Lemma 15.16 (the caps of the carriers are
actual and natural for the old passages).

* `Carrier.unitC`: the carrier `ℂ` (coordinates `Unit`), passed by every code literally;
* `Carrier.hom_counit`: the row of ones `Y → ℂ` is natural exactly when the code passages have the
  carrier row sums;
* `Carrier.hom_unitor`: the left unitor `ℂ ⊗ Y → Y` is natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The unit carrier**: `ℂ`, passed by every code by the literal exchange. -/
def unitC : F.Carrier Unit where
  pass s := coordinateCodeExchange (D := F.X s) (X := Unit)
  unitary _ := literal_unitary
  magic _ := literal_magic
  braid s t := probeHalfBraid_self_literal_literal (F.cross s t)

variable {F}

/-- The blocks of the passage of the unit carrier are the scalars `1` on the diagonal and `0` off
    it. -/
theorem unitC_block (s : σ) (a b : F.X s) :
    passageBlock ((unitC F).pass s) a b = if a = b then 1 else 0 :=
  coordinateCodeExchange_block a b

/-- The row of ones. -/
def onesRow (Y : Type) : Matrix Unit Y ℂ := Matrix.of fun _ _ => 1

/-- **The counit of a carrier with row sums is natural.** -/
theorem hom_counit (P : F.Carrier Y) (hU : ∀ t, CarrierRowUnit (P.pass t)) :
    Hom P (unitC F) (onesRow Y) := by
  intro s a b
  ext u y
  rw [unitC_block]
  have h := hU s b a y
  simp only [Matrix.mul_apply, onesRow, of_apply, one_mul, mul_one]
  rw [h]
  by_cases e : a = b
  · subst e; simp
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    simp

/-- The left unitor `ℂ ⊗ Y → Y`. -/
def leftUnitorMat (Y : Type) [DecidableEq Y] : Matrix Y (Unit × Y) ℂ :=
  Matrix.of fun y p => if p.2 = y then 1 else 0

/-- **The left unitor is natural.** -/
theorem hom_unitor (P : F.Carrier Y) : Hom ((unitC F).tensor P) P (leftUnitorMat Y) := by
  intro s a b
  rw [tensor_pass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single b]
  · ext y ⟨u, y'⟩
    rw [unitC_block, ite_eq_left rfl]
    simp only [Matrix.mul_apply, leftUnitorMat, of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply]
    simp
  · intro h _ hh
    rw [unitC_block, ite_eq_right hh, zero_kronecker]
  · simp

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
