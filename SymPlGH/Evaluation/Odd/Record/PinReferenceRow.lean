module

public import SymPlGH.Evaluation.Odd.Record.TwistedRightMulComm
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth

/-!
# The reference row of the twisted pins and the moved centre slot (Lemma 15.17)

Lemma 15.17.

The twisted reference pin times a twisted pin is the reference pin or zero (`pin_reference_row`), and the slot
shift applied after its inverse is the identity on the labels (`RecordDatum.centre_slot_after_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

/-- If `F o F r` is `F o` for `r = o` and zero otherwise, the same holds after conjugating every `F
    r` by the complex slot actions of `g` and `g⁻¹`. -/
theorem pin_reference_row {L : ExactFieldPresentation} {R : RecordDatum L}
    (laws : R.Laws) (g : R.Perms) {T : Type} [DecidableEq T]
    (F : T → Matrix R.Reg R.Reg ℂ) (o : T)
    (ho : ∀ r, F o * F r = if o = r then F o else 0) :
    let A := (R.slotAction g).map L.complexEmbedding
    let B := (R.slotAction g⁻¹).map L.complexEmbedding
    ∀ r, A * F o * B * (A * F r * B) = if r = o then A * F o * B else 0 := by
  intro A B r
  have hBA : B * A = 1 := by
    unfold A B
    rw [← Matrix.map_mul, R.slotAction_inv_mul laws, Matrix.map_one _ (map_zero _) (map_one _)]
  calc
    _ = A * F o * (B * A) * F r * B := by simp only [Matrix.mul_assoc]
    _ = A * (F o * F r) * B := by rw [hBA, Matrix.mul_one, Matrix.mul_assoc A]
    _ = _ := by
      rw [ho]
      by_cases h : r = o
      · subst r
        simp
      · simp [h, Ne.symm h]

/-- Acting by `g` on the slot obtained by acting by `g⁻¹` on `k` returns `k`. -/
theorem centre_slot_after_shift {L : ExactFieldPresentation} {R : RecordDatum L}
    (s : R.sorts) (g : R.Perms) (k : Fin (R.slots s)) :
    g s ((sortLabels (R := R) s).act g⁻¹ k) = k := by
  show g s ((g⁻¹) s k) = k
  rw [Pi.inv_apply]
  exact Equiv.apply_symm_apply (g s) k

end SymPlGH.Evaluation.Odd.Record.RecordDatum
