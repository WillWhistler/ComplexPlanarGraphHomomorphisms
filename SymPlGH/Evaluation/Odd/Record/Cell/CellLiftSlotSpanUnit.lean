module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftSlotSpan
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedAppendNil
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transports of the identities of the vacuum lifts of the cell read only the slots of the cell (Section 15)

Lemmas 15.16 and 15.17.

* `realize_lift_id_vac`: the realized identity of a vacuum lift of the cell is the realized vacuum of its probe
  (`realize_lift_id`, the empty word beside it removed by `appendIso_nil_conj_four`);
* `copyTransport_lift_slotSpan`, `cellTransport_lift_slotSpan`: **the transport of the identity of each vacuum lift
  of the cell lies in the span of the readings of the slots of the cell beside matrices of the coordinates**, on the
  coordinates of the words of all the shores and on those of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FUnitY Notation.FVacY Notation.FVacEY Notation.FRngY
  Notation.FAlphY Notation.EDagY_cellCopy Notation.PSA Notation.CBaseY Notation.LObjY Notation.CTY Notation.FSidesY
  Notation.FObjY Notation.FBWY Notation.FWAY Notation.WL_2

/-- **The realized identity of a vacuum lift of the cell is the realized vacuum of its probe.** -/
theorem realize_lift_id_vac (x : Bool) :
    (FAlphY).realize (InducedCategory.Hom.hom (𝟙 (copyLiftLetter Y x))) =
      (FAlphY).realize (liftProbeVac Y x).hom := by
  have a := realize_lift_id Y x
  have b := (FExtY).appendIso_nil_conj_four WL[x] rfl ((FAlphY).realize (liftProbeVac Y x).hom)
  exact a.trans (b.trans ((Category.id_comp _).trans (Category.comp_id _)))

/-- The realized identity of a vacuum lift of the cell carried to the pair of the cell is the realized vacuum of its
probe. -/
theorem realize_liftAt_id_vac (x : Bool) :
    (FAlphY).realize (InducedCategory.Hom.hom
        (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x)))))) =
      (FAlphY).realize (liftProbeVac Y x).hom :=
  realize_lift_id_vac Y x

/-- **The realized identity of each vacuum lift of the cell, moved to the base words, reads only the slots of the
cell.** -/
theorem liftId_slotAct (x : Bool) :
    ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize (InducedCategory.Hom.hom
      (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x))))))) ∈ (PSA).actual := by
  have e := congrArg (fun φ => ReadWords.extHom (fun a => ((FRngY) a).j) φ ∈ (PSA).actual)
    (realize_liftAt_id_vac Y x)
  cases x
  · exact e.mpr (liftVac_slotActL Y)
  · exact e.mpr (liftVac_slotActR Y)

/-- **The transport of the identity of each vacuum lift of the cell lies in the span of the readings of the slots of
the cell beside matrices of the coordinates** (Lemmas 15.16 and 15.17). -/
theorem copyTransport_lift_slotSpan (x : Bool) :
    copyTransport Y (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x))))) ∈
      slotSpan Y.O (cellSlots Y) _ _ :=
  Fine.slotAct_wmat_mem (O := Y.O) (I := cellSlots Y) (liftId_slotAct Y x)

/-- **At the pair of the cell, the transport of the identity of a letter of the cell lies in the span when the transport
of the identity of the letter carried to the pair does** (`carriedAt_id_letter_exch` at the pair of the cell). -/
theorem cellTransport_letter_mem {I : ∀ s : Bool, Set (Fin (S.outer.slotCount Y.O.sort s))}
    (l : Bool ⊕ (Bool ⊕ Bool))
    (h : copyTransport Y (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of l))) ∈ slotSpan Y.O I _ _) :
    (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of l)) ∈
      slotSpan Y.O I _ _ := by
  have h' := (carriedAt_pair₀_iff Y _ _).mp (carriedAt_id_letter_exch Y (cellPair₀ Y) l)
  rw [← h']
  exact slotSpan_submatrix h _ _

/-- **The transport of the identity of each vacuum lift of the cell, on the coordinates of the cell, lies in the span
of the readings of the slots of the cell beside matrices of the coordinates** (Lemmas 15.16 and 15.17 at the
pair of the cell). -/
theorem cellTransport_lift_slotSpan (x : Bool) :
    (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of (Sum.inr (Sum.inr x)))) ∈
      slotSpan Y.O (cellSlots Y) _ _ :=
  cellTransport_letter_mem Y (Sum.inr (Sum.inr x)) (copyTransport_lift_slotSpan Y x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
