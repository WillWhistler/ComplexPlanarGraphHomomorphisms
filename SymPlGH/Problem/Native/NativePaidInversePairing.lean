module

public import SymPlGH.Problem.Marked.MarkedOwnerTracePairing
public import SymPlGH.Problem.Native.NativeOwnerPaidTraceCup

/-!
# The genuine paid pairing of a bank label with its inverse

Use the original trace at the ordered inverse pair. Its mate is
the marked adjoint of the trace in the opposite order. The two
vacuum carriers have inverse pairing matrices on their own
occupied charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.NativeOwner CategoryTheory MonoidalCategory ExactPairing SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "Atom" => Fin C.split.blockCount
local notation "U" => (Chart.unit (R := R) (embed := embed))
local notation "zeroCut" => (MeasuredCut.empty (R := R) (embed := embed))
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed

omit [Nonempty I] in
/-- The opposite ordering of the exact same two trace factors
transposes the pairing matrix. -/
theorem inverseTracePairing_opposite (x inverse : D.Label) :
    D.inverseTracePairing inverse x = (D.inverseTracePairing x inverse)ᵀ := by
  ext a b
  rw [Matrix.transpose_apply,D.inverseTracePairing_entry,D.inverseTracePairing_entry,Matrix.trace_mul_comm]

omit [Nonempty I] in
private theorem inverse_copairing_read (x inverse : D.Label) :
    (D.inverseEvaluationRow inverse x)ᴴ =
      copairingColumn (D.inverseTracePairing x inverse)ᴴ := by
  ext ⟨a,b⟩ ⟨⟩
  change star (D.inverseTracePairing inverse x a b) = star (D.inverseTracePairing x inverse b a)
  rw [D.inverseTracePairing_opposite,Matrix.transpose_apply]

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual two bank charts have an exact pairing with literal
marked payments and the original trace read in each order. -/
theorem exists_paidInverseExactPairing_read
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {x : D.Label} {source : Source} (T : D.InverseBankVacuum probe x source) :
    let A := (D.labelChart x).1
    let M := (D.labelChart T.inverse).1
    ∃ dual : ExactPairing A M,
      letI := dual
      ((D.labelChart T.inverse).2.tensor (D.labelChart x).2).read U (ε_ A M) =
        D.inverseEvaluationRow x T.inverse ∧
      (U).read ((D.labelChart x).2.tensor (D.labelChart T.inverse).2) (η_ A M) =
        (D.inverseEvaluationRow T.inverse x)ᴴ ∧
      Nonempty (PaidMap ((D.labelCut T.inverse).tensor (D.labelCut x)) zeroCut (ε_ A M)) ∧
      Nonempty (PaidMap zeroCut ((D.labelCut x).tensor (D.labelCut T.inverse)) (η_ A M)) := by
  obtain ⟨ev,evRead⟩ := D.exists_placedTraceEvaluation x T.inverse
  obtain ⟨coev,coevRead,coevPay⟩ := D.exists_paidTraceCoevaluation x T.inverse
  let S := D.inverseTracePairing x T.inverse
  have inverse : Sᴴ * S = 1 ∧ S * Sᴴ = 1 := D.inverseTracePairing_unitary T
  let X := (D.labelChart x).2
  let Y := (D.labelChart T.inverse).2
  let pair := Chart.exactPairingOfRead X Y coev ev S Sᴴ evRead
    (coevRead.trans (D.inverse_copairing_read x T.inverse)) inverse.2 inverse.1
  exact ⟨pair,evRead,coevRead,D.exists_paidTraceEvaluation x T.inverse ev evRead,coevPay⟩

end SymPlGH.TwoSorted.NativeBankShoreData
