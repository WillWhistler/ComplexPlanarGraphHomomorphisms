module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireExterior
public import SymPlGH.Evaluation.Odd.Record.Member.MemberExterior
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The exterior actions of the bend datum at the members below a corner

Lemmas 15.17 and 15.24.

At the bend datum the pieces are typed at each member of a family separately: at a member `e` the exterior actions
are those of the corner `e` (`Placement.bentExterior`) with the types of the pieces at `e`, and a common type `t`
for the pieces dead at `e` (`Placement.bentMemberExterior`). Every vacuum of a wire cell has the block dimension
`d_B` of the cell, so the block dimensions of all the types are `d_B`. Each member lies below the incidence of the
type of every piece (`Placement.prod_inc_bentMemberExterior`) when it lies below that of `t`; for the members below a
corner this holds for a type with the corner below its incidence (`Placement.prod_inc_of_below`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section FrobWirePlacement

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement

variable (Np : N.Placement)
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Ib_Wb_etc_bent Notation.Rwb_lawsb Notation.wW_dW_etc

variable {Np R' X E} {Cw : RecordDatum.WireCell (lawsb)} {Fl : Cw.vacua.FusedLetters} {hH : Cw.host = HW}
  {bp : Cw.vacua.BlockLetterActs dW} {ξ : X.L.K}
  {p' : ℕ} {baseM : Fin p' → Fin (Rwb).letters} {rdM : (Rwb).PieceReaders baseM}
  {hfl : ∀ a, Fl.fl (baseM a) = [(Rwb).dual dW, dW] ∨ Fl.fl (baseM a) = [dW, (Rwb).dual dW]}
  {F : Cw.vacua.wholeLifts.Atom → Prop} {ty : Cw.vacua.wholeLifts.Atom → Fin p' → Cw.vacua.WT} {t : Cw.vacua.WT}
  {hlive : ∀ e a, F e → RecordDatum.ocut (Rwb) e.1 (rdM a) ≠ 0 →
    (Rwb).prod e.1 (Cw.vacua.wholeLifts.inc (ty e a)) = e.1}

/-- **A member below a corner lies below every incidence above the corner.** -/
theorem prod_inc_of_below {c e w : (Rwb).Reg → X.L.K} (hw : (Rwb).prod c w = c) (he : (Rwb).prod e c = e) :
    (Rwb).prod e w = e := by
  have h1 := ((Rwb).prod_assoc (lawsb) e c w).trans (congrArg ((Rwb).prod e) hw)
  rw [he] at h1
  exact h1

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
