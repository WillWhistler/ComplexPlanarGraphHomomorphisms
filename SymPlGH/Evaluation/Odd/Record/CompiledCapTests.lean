module

public import SymPlGH.Evaluation.Odd.Record.CompiledSupport
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameFibre
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestBridgeKeep
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLineTables

/-!
# The cap tests of one compilation from the slot lines of the entry verification (Section 15)

Lemmas 15.23, 15.17 and 15.24.

At the family of verification components of the entry calculation, with the passages of the slot lines and the cap
table across twists (`EntryTwist`), the slot line of an inserted compressed state (`StateTwistLawWP`), the block states
of the members the cuts of one uncut state (`VerFamily.FreshUniform`), even fresh spinors of the caps of a prescription
`Q` (`VerLetters.LetterCapsEven`) with nonempty inputs, and orthogonal minimal available projections:

* `EntryVerification.prefixCupDensities`: the densities of the partial cup systems of caps of `Q` at every member
  (`prefixCupDensitiesP_family`);
* `EntryVerification.capTestBridges`: their readings of the cap tests at the member of the reading, the cap test by
  `capTestBridge_keep` and the kernel test by its reading in the fibre (`VerificationData.CapTestSameBridge`);
* `EntryVerification.capTestFibrePrograms_of_twist`: the programs of the fibre tests (`capTestFibrePrograms_of_nz`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (J : V.TreeIndexFn) (Kc : V.CapKeyTableP)

/-- **The kernel test of the local cap order in the fibre** (Lemma 15.23 and Theorem 15.22), the second part of
`CapTestBridges`: before the `j`-th cap of a natural cap system of caps of `Q` after a flat tree state read on every
letter, at two labellings with the root `1`, the comp label before the cap `1` and nonzero states before the cap, the
kernel of the passed states is nonzero exactly when the members reached at the gap of the cap agree, the pieces of the
window agree and the kernel of the two fibre states on the window is nonzero. -/
def CapTestSameBridge (Q : Fin R.signature.coupons → Prop) (Fam : VerFamily V.toLetters) (i : Fam.ι) : Prop :=
  ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), Bend.IsFlatTreeState t →
    IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
    ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ), j < R.capCount c →
      R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
      R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
      (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) (j + 1)) →
      (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.rootStart s) (j + 1)) →
      ((∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) ≠ 0 ↔
        V.capGapMember Fam i (Expr.comp (Bend.readAll t) c) ℓ j =
          V.capGapMember Fam i (Expr.comp (Bend.readAll t) c) ℓ' j ∧
        (∀ p ∈ capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j,
          (V.capTestAt J Kc Fam i (Expr.comp (Bend.readAll t) c) ℓ j).1[p]? =
            (V.capTestAt J Kc Fam i (Expr.comp (Bend.readAll t) c) ℓ' j).1[p]?) ∧
        fibreKernelC V.blockCoeff (V.capTestAt J Kc Fam i (Expr.comp (Bend.readAll t) c) ℓ j)
          (V.capTestAt J Kc Fam i (Expr.comp (Bend.readAll t) c) ℓ' j)
          (capWindowPos (Expr.comp (Bend.readAll t) c) ℓ j) ≠ 0)

end VerificationData

section Entry

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {I : OddRecordInputs D period} (W : EntryVerification I) (ET : EntryTwist W.V)

end Entry

end SymPlGH.Evaluation.Odd.Record
