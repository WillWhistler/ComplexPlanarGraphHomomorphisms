module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldMeet
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedListMeet
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The ranges and meets of the copy words of lists of codes at position pairs (Section 15)

See Section 15.

* `copyWire_unitary`: a word of the letters `W`, `Wᵛ` of the cell carried to a pair is realized by a unitary;
* `copyCellWord_meet`: **for three families of cell words `Sw`, `Sw'`, `Sw''` over the codes, where each code either
  keeps its word in `Sw'` and has the word of the wires of its realization word in `Sw''`, or the other way round, the
  copy word of `Sw` at a list of codes at position pairs lies in the range of that of `Sw'`, and its range projection is
  the product of those of `Sw'` and `Sw''`** (`Realized.meet_of_choice`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.FAlphY Notation.AlphY Notation.PPY_cellPin

/-- **A word of the letters `W`, `Wᵛ` of the cell carried to a position pair is realized by a unitary.** -/
theorem copyWire_unitary (c : PPY) (l : List Bool) :
    (FAlphY).rproj (cellWordAtPair Y.M Y.O c (wireListWord Y l)) = 𝟙 _ :=
  (FAlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _) _
    (allLetters_cellWordAtPair Y c (wireListWord_wire Y l))

/-- The realization word of a carried cell word is that of the carried word of the wires of its realization word. -/
theorem copyWire_rword (c : PPY) (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    (FAlphY).rword (cellWordAtPair Y.M Y.O c U) =
      (FAlphY).rword (cellWordAtPair Y.M Y.O c (wireListWord Y ((AlphY).rword U))) := by
  have a := copy_rword_atPair Y c U
  have b := copy_rword_atPair Y c (wireListWord Y ((AlphY).rword U))
  have r := rword_wireListWord Y ((AlphY).rword U)
  exact a.trans (r.symm.trans b.symm)

/-- **The copy words of three families of cell words chosen code by code**: when each code either keeps its word in
`Sw'` and has the word of the wires of its realization word in `Sw''`, or the other way round, the copy word of `Sw` at
a list of codes at position pairs lies in the range of that of `Sw'`, and its range projection is the product of those
of `Sw'` and `Sw''`. -/
theorem copyCellWord_meet {τ : Type} (Sw Sw' Sw'' : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
    (hch : ∀ t, (Sw' t = Sw t ∧ Sw'' t = wireListWord Y ((AlphY).rword (Sw t))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword (Sw t)) ∧ Sw'' t = Sw t))
    (ps : List (τ × PPY)) :
    (∃ h, (FAlphY).RangeIn (copyCellWord Y Sw ps) (copyCellWord Y Sw' ps) h) ∧
      ∃ h h', (FAlphY).ProjMeet (copyCellWord Y Sw ps) (copyCellWord Y Sw' ps) (copyCellWord Y Sw'' ps) h h' := by
  have hT := fun a : τ × PPY => copyWire_rword Y a.2 (Sw a.1)
  have hTu := fun a : τ × PPY => copyWire_unitary Y a.2 ((AlphY).rword (Sw a.1))
  have hc : ∀ a : τ × PPY,
      (cellWordAtPair Y.M Y.O a.2 (Sw' a.1) = cellWordAtPair Y.M Y.O a.2 (Sw a.1) ∧
        cellWordAtPair Y.M Y.O a.2 (Sw'' a.1) =
          cellWordAtPair Y.M Y.O a.2 (wireListWord Y ((AlphY).rword (Sw a.1)))) ∨
      (cellWordAtPair Y.M Y.O a.2 (Sw' a.1) =
          cellWordAtPair Y.M Y.O a.2 (wireListWord Y ((AlphY).rword (Sw a.1))) ∧
        cellWordAtPair Y.M Y.O a.2 (Sw'' a.1) = cellWordAtPair Y.M Y.O a.2 (Sw a.1)) := fun a =>
    (hch a.1).imp
      (fun h => ⟨congrArg (cellWordAtPair Y.M Y.O a.2) h.1, congrArg (cellWordAtPair Y.M Y.O a.2) h.2⟩)
      (fun h => ⟨congrArg (cellWordAtPair Y.M Y.O a.2) h.1, congrArg (cellWordAtPair Y.M Y.O a.2) h.2⟩)
  have hW : ∀ (a : τ × PPY) (l : List (τ × PPY)), copyCellWord Y Sw (a :: l) =
      cellWordAtPair Y.M Y.O a.2 (Sw a.1) ⊗ copyCellWord Y Sw l := fun _ _ => rfl
  have hW' : ∀ (a : τ × PPY) (l : List (τ × PPY)), copyCellWord Y Sw' (a :: l) =
      cellWordAtPair Y.M Y.O a.2 (Sw' a.1) ⊗ copyCellWord Y Sw' l := fun _ _ => rfl
  have hU : ∀ (a : τ × PPY) (l : List (τ × PPY)), copyCellWord Y Sw'' (a :: l) =
      cellWordAtPair Y.M Y.O a.2 (Sw'' a.1) ⊗ copyCellWord Y Sw'' l := fun _ _ => rfl
  have h0 : copyCellWord Y Sw [] = 𝟙_ _ := rfl
  have h0' : copyCellWord Y Sw' [] = 𝟙_ _ := rfl
  have h0u : copyCellWord Y Sw'' [] = 𝟙_ _ := rfl
  have k := (FAlphY).meet_of_choice (fun a : τ × PPY => cellWordAtPair Y.M Y.O a.2 (Sw a.1))
    (fun a : τ × PPY => cellWordAtPair Y.M Y.O a.2 (Sw' a.1)) (fun a : τ × PPY => cellWordAtPair Y.M Y.O a.2 (Sw'' a.1))
    (fun a : τ × PPY => cellWordAtPair Y.M Y.O a.2 (wireListWord Y ((AlphY).rword (Sw a.1))))
    (copyCellWord Y Sw) (copyCellWord Y Sw') (copyCellWord Y Sw'') h0 h0' h0u hW hW' hU hT hTu hc ps
  exact k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
