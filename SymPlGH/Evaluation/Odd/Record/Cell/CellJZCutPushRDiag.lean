module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPositionMapR
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The push-forward along the second position map on a diagonal sub-code (Lemma 15.17)

Lemma 15.17 (the two position maps at the end cut, kept; code maps natural for the
carriers), Lemma 15.17 (old naturality; the sub-code of one copy).

As `cellJZCutPushD` for the second position map `jzCutPosR`: the push-forward of the comparison code on the cut range,
read on the isometry `v` of the diagonal sub-code, to the code of the centre (`cellJZCutPushRD`); it intertwines the
half-passages through the left and the right carriers (`cellJZCutPushRD_passW`, `cellJZCutPushRD_passV`, also in the
form of the opened codes, `cellJZCutPushRD_openedW`, `cellJZCutPushRD_openedV`) and the inverse passages of the outer
codes (`cellJZCutPushRD_hom`, `cellJZCutPushRD_hO`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EActY Notation.CoY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm) {k : ℕ} (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) k)

/-- **The push-forward of the comparison code on the cut range, read on a diagonal sub-code, to the code of the
centre**: `(vᴴ f)ᴴ = fᴴ v` for the compressed reading `f` of the second position map on the cut range. -/
def cellJZCutPushRD : Matrix (zWordCode Y).codeR.H (Fin k) ℂ :=
  codePush Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) Dd.v

/-- **The push-forward on the diagonal sub-code intertwines the half-passages through the left carriers of the kept
grades** (Lemma 15.17). -/
theorem cellJZCutPushRD_passW (m : Charged.KeptGrade period) :
    MatrixPassNatural
      ((Y.jCutWordCode Dm n h hs).codeR.compressPass Dd.v
        (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m))
      (passWc Y (zWordCode Y) (centreLetterPasses Y) m) (Y.cellJZCutPushRD Dm n h hs hE Dd) := by
  have h₀ := Y.jzCutPosR_passWc Dm n h hs hE m
  have hZ := (passWc_laws Y (zWordCode Y) (centreLetterPasses Y) m).coiso
  have hJ := (passWc_laws Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m).iso
  have e := push_isometry_natural _ _ _ h₀ hZ hJ Dd.v Dd.v_iso (Y.jCutPassWc_keep Dm n h hs hE Dd m)
  exact e

/-- **The push-forward on the diagonal sub-code intertwines the half-passages through the right carriers of the kept
grades.** -/
theorem cellJZCutPushRD_passV (m : Charged.KeptGrade period) :
    MatrixPassNatural
      (restrictProbePassage (srcMat D m) ((Y.jCutWordCode Dm n h hs).codeR.compressPass Dd.v
        (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)))
      (restrictProbePassage (srcMat D m) (passWc Y (zWordCode Y) (centreLetterPasses Y) m))
      (Y.cellJZCutPushRD Dm n h hs hE Dd) :=
  (Y.cellJZCutPushRD_passW Dm n h hs hE Dd m).restrictProbe (srcMat D m)

variable (hper : 2 < period) (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))
  (HdJ : CellLetterData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE))

set_option maxHeartbeats 1000000 in
/-- **The push-forward on the diagonal sub-code is natural for the outer codes passing the two codes** (Lemma 15.17). -/
theorem cellJZCutPushRD_hom : CodeFamily.Carrier.Hom (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).codeCarrier
      (Y.jzOpenedZ hper Hz).codeCarrier (Y.cellJZCutPushRD Dm n h hs hE Dd) := by
  have hR := (rhat_oldNatural Y (g := Y.jzCutPosR Dm n h) (Y.jzCutPosHomR_actual Dm n h)).adjoint
  have hh := codeCarrier_hom_of_old (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ) (Y.jzOpenedZ hper Hz) hR
  exact CodeFamily.Carrier.Hom.of_eq hh
    (embR_push_eq Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) Dd.v)

set_option maxHeartbeats 400000 in
/-- **The push-forward on the diagonal sub-code is natural for the inverse passages of the outer codes through the two
codes** (Lemma 15.17): the input `hO` of `openedNewCodes_T_natural`. -/
theorem cellJZCutPushRD_hO (o : Bool) :
    MatrixPassNatural
      (oldMix S (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).code (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).word
        (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).emb o)ᴴ
      (oldMix S (Y.jzOpenedZ hper Hz).code (Y.jzOpenedZ hper Hz).word (Y.jzOpenedZ hper Hz).emb o)ᴴ
      (Y.cellJZCutPushRD Dm n h hs hE Dd) :=
  oldMix_adj_natural_of_hom (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ) (Y.jzOpenedZ hper Hz)
    (Y.cellJZCutPushRD_hom Dm n h hs hE Dd hper Hz HdJ) o

/-- **The half-passage squares in the form of the opened codes** (the inputs `hW`, `hV` of `centreSelector_central`,
`centreSelector_hpassG` at the codes of the cell). -/
theorem cellJZCutPushRD_openedW (m : Charged.KeptGrade period) :
    MatrixPassNatural ((Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).passW m) ((Y.jzOpenedZ hper Hz).passW m)
      (Y.cellJZCutPushRD Dm n h hs hE Dd) := by
  kernel_exact Y.cellJZCutPushRD_passW Dm n h hs hE Dd m

/-- The push-forward along the second position map on a diagonal sub-code is natural for the opened passages. -/
theorem cellJZCutPushRD_openedV (m : Charged.KeptGrade period) :
    MatrixPassNatural ((Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).passV m) ((Y.jzOpenedZ hper Hz).passV m)
      (Y.cellJZCutPushRD Dm n h hs hE Dd) := by
  kernel_exact Y.cellJZCutPushRD_passV Dm n h hs hE Dd m

end RNatCell

end SymPlGH.Evaluation.Odd.Record
