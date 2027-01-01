module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPositionMap
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZPushOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortDiag
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The push-forward of the comparison code on the cut range to the code of the centre, on a diagonal sub-code
(Lemma 15.17)

Lemma 15.17 (the first position map at the end cut, kept; a code map natural for the
carriers), Lemma 15.17 (old naturality; the sub-code of one copy).

The comparison code of the cell is the sub-code of the code on the cut range on an isometry `v` of its range kept by
the passages (`cellDiagLeftCode`). The push-forward along the first position map, read in `v`
(`cellJZCutPushD = codePush … v`), intertwines the half-passages of the sub-code and of the code of the centre through
the left and the right carriers (`cellJZCutPushD_passW`, `cellJZCutPushD_passV`) and the inverse passages of the outer
codes (`cellJZCutPushD_hom`, `cellJZCutPushD_hO`): the inputs `hW`, `hV`, `hO` of the centre selector lemmas at the
codes of the cell. Only the isometry and the kept range are used (`compressPass_isometry_natural`); the image of the
position map need not lie in the sub-code for these squares.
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

/-- **An isometry whose range is kept by a passage is natural from the compressed passage to the passage**:
`T (v ⊗ 1) = (1 ⊗ v) (1 ⊗ vᴴ) T (v ⊗ 1)`. -/
theorem compressPass_isometry_natural {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] {k : ℕ}
    (T : Matrix (Y × H) (H × Y) ℂ) (v : Matrix H (Fin k) ℂ) (hiso : vᴴ * v = 1)
    (hkeep : MatrixPassNatural T T (v * vᴴ)) :
    MatrixPassNatural (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) T v := by
  unfold MatrixPassNatural at hkeep ⊢
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ v) * (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (v * vᴴ)) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : T * ((v * vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (v ⊗ₖ (1 : Matrix Y Y ℂ)) = T * (v ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hiso, Matrix.mul_one]
  rw [e1, ← hkeep, e2]

/-- **The push-forward of a natural map read on an isometry with kept range is natural**: from
`T_J (R ⊗ 1) = (1 ⊗ R) T_Z` with unitary passages, `(Wᴴ R)ᴴ` intertwines `(1 ⊗ Wᴴ) T_J (W ⊗ 1)` and `T_Z`. -/
theorem push_isometry_natural {Y A B : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {k : ℕ} (TZ : Matrix (Y × A) (A × Y) ℂ) (TJ : Matrix (Y × B) (B × Y) ℂ) (R : Matrix B A ℂ)
    (h₀ : MatrixPassNatural TZ TJ R) (hZ : TZ * TZᴴ = 1) (hJ : TJᴴ * TJ = 1) (W : Matrix B (Fin k) ℂ)
    (hiso : Wᴴ * W = 1) (hkeep : MatrixPassNatural TJ TJ (W * Wᴴ)) :
    MatrixPassNatural (((1 : Matrix Y Y ℂ) ⊗ₖ Wᴴ) * TJ * (W ⊗ₖ (1 : Matrix Y Y ℂ))) TZ (Wᴴ * R)ᴴ := by
  have hm := (h₀.adjoint hZ hJ).mul (compressPass_isometry_natural TJ W hiso hkeep)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact hm

/-- A coisometry absorbs its projection: `v (vᴴ R) = R` when `v vᴴ = 1`. -/
theorem image_of_coiso {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] (v : Matrix A B ℂ) (R : Matrix A X ℂ)
    (h : v * vᴴ = 1) : v * (vᴴ * R) = R := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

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
centre**: `(vᴴ f)ᴴ = fᴴ v` for the compressed reading `f` of the first position map on the cut range. -/
def cellJZCutPushD : Matrix (zWordCode Y).codeR.H (Fin k) ℂ :=
  codePush Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) Dd.v

/-- The range of the sub-code is kept by the half-passages of the code on the cut range. -/
theorem jCutPassWc_keep (m : Charged.KeptGrade period) :
    MatrixPassNatural (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)
      (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m) (Dd.v * Dd.vᴴ) :=
  compress_keep (Y.jCutWordCode Dm n h hs).rangeIso Dd.Dm (Y.jCutWordCode Dm n h hs).code.P
    (Y.jCutWordCode Dm n h hs).rangeIso_range Dd.hPD _ (Dd.passKeep _)

/-- **The push-forward on the diagonal sub-code intertwines the half-passages through the left carriers of the kept
grades** (Lemma 15.17). -/
theorem cellJZCutPushD_passW (m : Charged.KeptGrade period) :
    MatrixPassNatural
      ((Y.jCutWordCode Dm n h hs).codeR.compressPass Dd.v
        (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m))
      (passWc Y (zWordCode Y) (centreLetterPasses Y) m) (Y.cellJZCutPushD Dm n h hs hE Dd) := by
  have h₀ := Y.jzCutPos_passWc Dm n h hs hE m
  have hZ := (passWc_laws Y (zWordCode Y) (centreLetterPasses Y) m).coiso
  have hJ := (passWc_laws Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m).iso
  have e := push_isometry_natural _ _ _ h₀ hZ hJ Dd.v Dd.v_iso (Y.jCutPassWc_keep Dm n h hs hE Dd m)
  exact e

/-- **The push-forward on the diagonal sub-code intertwines the half-passages through the right carriers of the kept
grades.** -/
theorem cellJZCutPushD_passV (m : Charged.KeptGrade period) :
    MatrixPassNatural
      (restrictProbePassage (srcMat D m) ((Y.jCutWordCode Dm n h hs).codeR.compressPass Dd.v
        (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)))
      (restrictProbePassage (srcMat D m) (passWc Y (zWordCode Y) (centreLetterPasses Y) m))
      (Y.cellJZCutPushD Dm n h hs hE Dd) :=
  (Y.cellJZCutPushD_passW Dm n h hs hE Dd m).restrictProbe (srcMat D m)

/-- **On the sub-code of the whole range the isometry is unitary**: when the rank of the sub-code is that of the code,
`v vᴴ = 1`. -/
theorem jCutDiag_v_coiso (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank) : Dd.v * Dd.vᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (finCongr hk)).mp Dd.v_iso

/-- **The first position map reads into the sub-code of the whole range**: `v vᴴ f = f` for the compressed reading
`f` of the first position map on the cut range. -/
theorem jCutDiag_image (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank) :
    HMul.hMul (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
      (HMul.hMul (show Matrix (Fin k) (Y.jCutWordCode Dm n h hs).codeR.H ℂ from Dd.vᴴ)
        (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))) =
      codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) := by
  have e := image_of_coiso (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) (Y.jCutDiag_v_coiso Dm n h hs hE Dd hk)
  exact e

variable (hper : 2 < period) (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))
  (HdJ : CellLetterData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE))

/-- **The diagonal sub-code of the comparison code on the cut range, as a new code realized in its opened word.** -/
abbrev jzCutOpenedD : OpenedCode S :=
  (cellDiagLeftCode Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) hper HdJ Dd).toOpenedCode Y.M
    Y.conj Y.keep Y.xfer

set_option maxHeartbeats 1000000 in
/-- **The push-forward on the diagonal sub-code is natural for the outer codes passing the two codes** (Lemma 15.17). -/
theorem cellJZCutPushD_hom : CodeFamily.Carrier.Hom (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).codeCarrier
      (Y.jzOpenedZ hper Hz).codeCarrier (Y.cellJZCutPushD Dm n h hs hE Dd) := by
  have hR := (rhat_oldNatural Y (g := Y.jzCutPos Dm n h) (Y.jzCutPosHom_actual Dm n h)).adjoint
  have hh := codeCarrier_hom_of_old (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ) (Y.jzOpenedZ hper Hz) hR
  exact CodeFamily.Carrier.Hom.of_eq hh
    (embR_push_eq Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) Dd.v)

set_option maxHeartbeats 400000 in
/-- **The push-forward on the diagonal sub-code is natural for the inverse passages of the outer codes through the two
codes** (Lemma 15.17): the input `hO` of `openedNewCodes_T_natural`. -/
theorem cellJZCutPushD_hO (o : Bool) :
    MatrixPassNatural
      (oldMix S (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).code (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).word
        (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).emb o)ᴴ
      (oldMix S (Y.jzOpenedZ hper Hz).code (Y.jzOpenedZ hper Hz).word (Y.jzOpenedZ hper Hz).emb o)ᴴ
      (Y.cellJZCutPushD Dm n h hs hE Dd) :=
  oldMix_adj_natural_of_hom (Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ) (Y.jzOpenedZ hper Hz)
    (Y.cellJZCutPushD_hom Dm n h hs hE Dd hper Hz HdJ) o

/-- **The half-passage squares in the form of the opened codes** (the inputs `hW`, `hV` of `centreSelector_central`,
`centreSelector_hpassG` at the codes of the cell). -/
theorem cellJZCutPushD_openedW (m : Charged.KeptGrade period) :
    MatrixPassNatural ((Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).passW m) ((Y.jzOpenedZ hper Hz).passW m)
      (Y.cellJZCutPushD Dm n h hs hE Dd) := by
  kernel_exact Y.cellJZCutPushD_passW Dm n h hs hE Dd m

/-- The push-forward on a diagonal sub-code is natural for the opened passages. -/
theorem cellJZCutPushD_openedV (m : Charged.KeptGrade period) :
    MatrixPassNatural ((Y.jzCutOpenedD Dm n h hs hE Dd hper HdJ).passV m) ((Y.jzOpenedZ hper Hz).passV m)
      (Y.cellJZCutPushD Dm n h hs hE Dd) := by
  kernel_exact Y.cellJZCutPushD_passV Dm n h hs hE Dd m

end RNatCell

end SymPlGH.Evaluation.Odd.Record
