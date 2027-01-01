module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalCompress
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostNewPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost

/-!
# The passage of a new code through the carrier of an extra word (Lemma 15.17)

For any family of new codes of Lemma 13.19, the carrier of the extra word of a list of letters of the cell passes a
new code by the cable of its half-passages through the charged letters of charge `±1` of the list, on the coordinates
of the base word (`cellExtraCarrier_pass_listCable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- The compression along the identity is the passage itself. -/
theorem compressBase_one {X Ω : Type} [Fintype X] [DecidableEq X] [Fintype Ω] [DecidableEq Ω]
    (A : Matrix (X × Ω) (Ω × X) ℂ) : compressBase (1 : Matrix Ω Ω ℂ) A = A := by
  simp [compressBase]

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw

/-- **The carrier of an extra word passes a new code by the cable of its half-passages through the charged letters of
the list**, on the coordinates of the base word (Lemma 15.17). -/
theorem cellExtraCarrier_pass_listCable (l : List Bool) (t : N.τ) :
    (cellExtraCarrier Y N R' X E l).pass (Sum.inr t) =
      reindexCarrierPassage (wireCoordEquiv Y l).symm
        (listCable (fun a => (chargedSel period N.V' N.W' (Charged.chargeOf period a)).pass (Sum.inr t))
          (wireKept period l)) := by
  have h := (cellExtraCarrier_pass_compress Y N R' X E l (Sum.inr t) (1 : Matrix (N.family.code (Sum.inr t)).H
    (N.family.code (Sum.inr t)).H ℂ) (by simp)
    (fun a => (chargedSel period N.V' N.W' (Charged.chargeOf period a)).pass (Sum.inr t))
    (fun a _ b _ => ⟨(compressBase_one _).symm, by simp [MatrixPassNatural]⟩)).1
  rw [compressBase_one] at h
  have he : (wireEquiv Y N R' X E l).symm.trans (X.cellWireListEquiv R' E l) = (wireCoordEquiv Y l).symm := by
    ext y
    apply (wireCoordEquiv Y l).injective
    rw [Equiv.trans_apply, wireCoordEquiv_cellWireListEquiv Y R' X E, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  rw [h, X.adjoinWireWordPassOf_cellWire R' E _ l, reindexCarrierPassage_reindexCarrierPassage, he]

end RNatCell

/-- The kept grade of the letter `W` (`false`, the grade `1`) or `Wᵛ` (`true`, the grade `N − 1`) of the cell. -/
def wireGrade (period : ℕ) [NeZero period] (b : Bool) : Charged.KeptGrade period :=
  if b then Charged.KeptGrade.last period else Charged.KeptGrade.one period

/-- **A new code passes the charged letter of a letter of the cell by its half-passage through the left carrier of
its kept grade.** -/
theorem FrobNewCodes.wireLetter_pass {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} [NeZero period]
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)} {S : ChargedSupportInputs D period pair}
    (N : FrobNewCodes S) (t : N.τ) (b : Bool) :
    (chargedSel period N.V' N.W' (Charged.chargeOf period (shoreDLetter period (wireLetter b)))).pass (Sum.inr t) =
      (N.passW (wireGrade period b)).pass t := by
  cases b
  · have e : chargedSel period N.V' N.W' (Charged.chargeOf period (shoreDLetter period (wireLetter false))) =
        N.W' (Charged.KeptGrade.one period).1 := by
      simp only [shoreDLetter, wireLetter, Charged.chargeOf_dletter, chargedSel, Charged.letterEquiv_letter,
        Degree.charge_one, Bool.false_eq_true, ite_false]
      rw [ZMod.val_one_eq_one_mod]
      rfl
    rw [e, FrobNewCodes.W'_pass_inr]
    rfl
  · have e : chargedSel period N.V' N.W' (Charged.chargeOf period (shoreDLetter period (wireLetter true))) =
        N.W' (Charged.KeptGrade.last period).1 := by
      simp only [shoreDLetter, wireLetter, Charged.chargeOf_dletter, chargedSel, Charged.letterEquiv_letter,
        Degree.charge_negOne, Bool.false_eq_true, ite_false]
      rw [Charged.negOne_val]
      rfl
    rw [e, FrobNewCodes.W'_pass_inr]
    rfl

end SymPlGH.Evaluation.Odd.Record
