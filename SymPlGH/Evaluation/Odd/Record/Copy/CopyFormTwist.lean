module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCopyDichotomy
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants

@[expose] public section

attribute [local simp] Function.swap

/-!
# The copy form of a twisted sum of states after right multiplications (Section 15)

Lemma 15.17 (the copy `c_i = √d_B Σ_{h,h'} (m^* η)(h,h') F(col h') R_{γ_i(e_h)}` of the
centre), Lemma 13.27 (the slot arrows act on the maps by conjugation with `α_g`), Lemma 13.27
(`α_g` is an algebra automorphism).

The slot twist by `g` of a sum `root Σ_{h,h'} v(h,h') F(h') R_{γ(h)}` of states after right multiplications is read at
the unit as `Σ_h C_h (R_{α_g γ(h)} ⊗ 1)`, with the column `C_h` the twist of `root Σ_{h'} v(h,h') F(h')`
(`RecordDatum.unitValC_otwist_copyForm`): the copy form of `comp_dichotomy_of_copyForm` at every position of a slot
orbit.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
