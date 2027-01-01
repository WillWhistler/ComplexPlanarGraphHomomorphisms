module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSeed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transport of the cup of the wire of the cell (Lemma 15.17)

Lemma 15.17 (the genuine dual `Wᵛ = F(Vᵛ)` and its cup), Lemma 15.17 (the transport to the openings of the base words).

The cup `𝟙 → Wᵛ W` of the wire of the cell (`cellCupW`) reads at the cell as the identity of the frame of the last two
slots tensored with the coordinate copairing (`cellLastRead_cellCupW`); its realization is actual, so it transports to
the identity of the reference tensored with the coordinate copairing (`cellTransport_cellCupW`), whose entries are
`δ_(y,y')` (`cellCupMat_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.ExtCY_2 Notation.AlphY Notation.CTY

/-- **The coordinate copairing of `Vᵛ` and `V`** with the empty word on `V`: the adjoint of the cap of the wire
reindexed by the right unitor on `V`. -/
abbrev cellCupMat : Matrix (Fin q × (Fin q × Unit)) Unit ℂ :=
  ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (Fin q))ᴴ) *
    (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ

/-- The entries of the coordinate copairing are `δ_(y,y')`. -/
theorem cellCupMat_apply (y y' : Fin q) : (cellCupMat (q := q)) (y, (y', ())) () = if y = y' then 1 else 0 :=
  copairing_unitor_apply y y'

/-- The realization of the cup of the wire of the cell is actual. -/
theorem realize_cellCupW_actual : (AlphY).realize (cellCupW Y).hom ∈ (EActY).actual :=
  Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (ExtCY).cup_actual

/-- **The cup of the wire of the cell transports to the identity of the reference tensored with the coordinate
copairing** (Lemma 15.17): its reading at the cell is the identity of the frame of the last two slots tensored with
the copairing, and its realization is actual. -/
theorem cellTransport_cellCupW :
    (CTY) (cellCupW Y) = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ cellCupMat (q := q) :=
  cellTransport_of_read Y rfl (realize_cellCupW_actual Y) (by exact cellLastRead_cellCupW Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
