module

public import SymPlGH.Paper.Section15CutsTestCrossCompareSelf
public import SymPlGH.Paper.Section15CutsTestC2Laws
public import SymPlGH.Paper.Section15CutsTestCopyLaws
public import SymPlGH.Paper.Section15CutsTestTwists
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortBridgeTestD
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms

/-!
# Section 15.12, clause (T0) at the cell: the comparison at independent positions at the test of a side

Lemmas 15.16 and 15.17, clause (T0) of Theorem 15.20.

At the codes of the cell at the sorts (the grade code, the code of the centre and the comparison codes on the cut
range), for the test `testCutStrand b` of a side carried to the pair of the cell:

* `testCutStrand_crossCompare`: **the comparison at independent positions**: at every code `t` and every position
  pair `d`, the `α`-conjugate at `d` of the host cable of the code through the square of the probe (`sortsHostA`) and
  the transported passage of the carried square through the word of the code at `d` agree after the `α`-conjugate of
  the projection of the code, on the carried total-zero pair moved past the word of the code at `d`. The inputs are
  the host comparisons at the carried passage of the grade code and of the centre (`StrandHostCableK`).

The test is a strand whose carried passages only depend on the realization words on the ranges, are natural for the
maps of words with an actual idempotent realization (the projection rule of `P_DD`) and carry the strand of the test
through the words of the wire (`testCutStrand_copyLaws`); its strand passes naturally the adjoints of the slot
conjugates of the inverse middle crossing (`testStrandPass_natural`, `jCutW_nat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.WuC Notation.ALc Notation.ARc Notation.WTl
  Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY Notation.FAlphY Notation.FCTY Notation.FBaseY
  Notation.FullCY

variable (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
  (comp : Fin 2 → CellSortCode Y)

set_option hygiene false in
local notation "SCz" => Y.cellSorts Hg Hz comp

set_option hygiene false in
local notation "TB" => Y.testCutStrand b

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) (TB).obj)

set_option hygiene false in
local notation "UDd" => cellWordAtPair Y.M Y.O d (SCz t).U

set_option hygiene false in
local notation "RHOEA" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (SCz t).U).symm.prodCongr
  (TB).copyCoords.symm)

set_option hygiene false in
local notation "ADd" => Y.O.res.α (pairSwap Y (cellPair₀ Y) d)

/-- The passages of a strand with its laws only depend on the realization words on the ranges. -/
theorem strandCopyLaws_rangeIn {A : Detectors.Alpha.AWords (LObjY)} {g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A}
    {Z : Detectors.Alpha.AWords (FObjY)} {eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)}
    {ec : Z ⟶ Z} {p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z} (hL : StrandCopyLaws Y A g Z eZ ec p)
    (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w') (hl : (FAlphY).RangeIn w w' h) :
    p w = (Z ◁ rwordCmp Y w w' h) ≫ p w' ≫ (rwordCmp Y w' w h.symm ▷ Z) :=
  hL.2.1 w w' h hl

/-- The passages of a strand with its laws carry the passages of the strand through the words of the wire. -/
theorem strandCopyLaws_carried {A : Detectors.Alpha.AWords (LObjY)}
    {g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A}
    {Z : Detectors.Alpha.AWords (FObjY)} {eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)}
    {ec : Z ⟶ Z} {p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z} (hL : StrandCopyLaws Y A g Z eZ ec p)
    (l : List Bool) : strandGV Y A (wireListWord Y l) (g (wireListWord Y l)) =
    (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y l)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)).symm.prodCongr eZ.symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)).symm)) := by
  kernel_exact hL.2.2.2.2.2.1 l

/-- **The strand of the test of a side passes naturally the adjoints of the slot conjugates of the inverse middle
crossing with an actual realization** (Lemma 15.16, `jCutW_nat` at the lift `P_DD` of the side). -/
theorem testStrandPass_jCut_adj (b : Bool) (d : PositionPair S.outer Y.O)
    (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶ (ExtCY).Q.obj ⊗ (ExtCY).P.obj) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm)
    (ψ : (RY).wire (Y.sortList (Y.gradeSortCode Hg)) ⟶ (RY).wire (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE)))
    (hψ : Y.SlotConj (cellExch Y d) (Y.jCutW Hg Dm n h hs hE).hom ψ.hom)
    (hf : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual) :
    ((TB).obj ◁ (AWY).adjoint ψ.hom) ≫ (TB).pass ((RY).wire (Y.sortList (Y.gradeSortCode Hg))).obj =
      (TB).pass ((RY).wire (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))).obj ≫ ((AWY).adjoint ψ.hom ▷ (TB).obj) := by
  have w0 := (Y.jCutW_nat Hg Dm n h hs hE (cellExch Y d) ψ hψ hf (.inr b)).adjoint
  rw [Detectors.Alpha.Realized.realize_adjoint] at w0
  kernel_exact Y.testStrandPass_natural b ((AWY).adjoint ψ.hom) w0

set_option maxHeartbeats 6400000 in
/-- **The comparison at independent positions at the test of a side** (clause (T0) of Theorem 15.20;
Lemmas 15.16 and 15.17): at the codes of the cell at the sorts with the comparison codes on the cut range, at every
code `t` and every position pair `d`, the `α_d`-conjugate of the host cable of the code through the square of the
probe and the transported passage of the carried square of the probe through the word of the code at `d` agree after
the `α_d`-conjugate of the projection of the code beside the square, on the carried total-zero pair moved past the
word of the code at `d`; from the host comparisons at the carried passage of the grade code and of the centre. -/
theorem testCutStrand_crossCompare (b : Bool)
    (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶ (ExtCY).Q.obj ⊗ (ExtCY).P.obj) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm) (hJ : comp = fun _ => Y.jCutSortCodeOld Dm n h hs hE)
    (hg : Y.StrandHostCableK (Y.gradeSortCode Hg) (Y.gradeLiftData Hg) (TB).copyObj (TB).copyCoords (TB).copyPass
      (Y.copyTestCut b))
    (hz : Y.StrandHostCableK (Y.centreSortCode Hz) (Y.centreLiftData Hz) (TB).copyObj (TB).copyCoords
      (TB).copyPass (Y.copyTestCut b))
    (t : RNatSort) (d : PositionPair S.outer Y.O) :
    (ADd ⊗ₖ (1 : Matrix (XA × WuC (SCz t)) (XA × WuC (SCz t)) ℂ)) * Y.sortsHostA (SCz) (TB).obj t *
        ((ADd)ᴴ ⊗ₖ (1 : Matrix (WuC (SCz t) × XA) (WuC (SCz t) × XA) ℂ)) *
      ((ADd ⊗ₖ (1 : Matrix (WuC (SCz t) × XA) (WuC (SCz t) × XA) ℂ)) * openWhiskerRight (XA) ((CTY) (SCz t).e) *
        ((ADd)ᴴ ⊗ₖ (1 : Matrix (WuC (SCz t) × XA) (WuC (SCz t) × XA) ℂ))) *
      (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (UDd))) Y.O.sort Y.O.res.ι)
        ((FCTY) (Y.copyTestCut b))).submatrix (RHOEA) (RHOEA) =
    ((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) ((TB).copyPass (UDd))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (SCz t).U).symm.prodCongr (TB).copyCoords.symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((TB).copyCoords.symm.prodCongr (copyBaseEquiv Y d (SCz t).U).symm)))ᴴ *
      ((ADd ⊗ₖ (1 : Matrix (WuC (SCz t) × XA) (WuC (SCz t) × XA) ℂ)) * openWhiskerRight (XA) ((CTY) (SCz t).e) *
        ((ADd)ᴴ ⊗ₖ (1 : Matrix (WuC (SCz t) × XA) (WuC (SCz t) × XA) ℂ))) *
      (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (UDd))) Y.O.sort Y.O.res.ι)
        ((FCTY) (Y.copyTestCut b))).submatrix (RHOEA) (RHOEA) := by
  have laws := kapp% @RNatCell.testCutStrand_copyLaws q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y b
  have hZ : copyBase Y (TB).copyObj = (CBaseY) (TB).obj := by
    kernel_exact copyBase_atPair Y (cellPair₀ Y) (Y.twoLetterWord b)
  have hi0 : copyTransport Y (Y.copyTestCut b) * copyTransport Y (Y.copyTestCut b) =
      copyTransport Y (Y.copyTestCut b) := by
    have hidem : Y.copyTestCut b ≫ Y.copyTestCut b = Y.copyTestCut b :=
      InducedCategory.hom_ext (Y.copyTestLift b).proj_idem
    rw [← copyTransport_comp Y (Y.copyTestCut b) (Y.copyTestCut b), hidem]
  have hcut : (copyTransport Y (Y.copyTestCut b)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (TB).copyCoords.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (TB).copyCoords.symm) = (CTY) (TB).cut := by
    kernel_exact Y.testCutStrand_copyCutReads b
  have hN := kapp% @RNatCell.strandRuleNat_of_laws q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).pass (TB).copyObj (TB).copyCoords
    (Y.copyTestCut b) (TB).copyPass laws
  have hR := kapp% @RNatCell.strandCopyLaws_rangeIn q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).pass (TB).copyObj (TB).copyCoords
    (Y.copyTestCut b) (TB).copyPass laws
  have hcar := kapp% @RNatCell.strandCopyLaws_carried q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).pass (TB).copyObj (TB).copyCoords
    (Y.copyTestCut b) (TB).copyPass laws
  cases t with
  | grade =>
    have hs1 := kapp% @RNatCell.strandCross_self q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).copyObj hZ (TB).copyCoords
      (by kernel_refl) (TB).copyPass (Y.copyTestCut b) (TB).cut hcut hi0 d (Y.gradeSortCode Hg) (Y.gradeLiftData Hg) hg
    have hs2 := kapp% @RNatCell.strandCross_at_pair q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).copyObj (TB).copyCoords (TB).copyPass
      (Y.copyTestCut b) d (Y.gradeSortCode Hg) hs1
    kernel_exact hs2
  | centre =>
    have hs1 := kapp% @RNatCell.strandCross_self q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).copyObj hZ (TB).copyCoords
      (by kernel_refl) (TB).copyPass (Y.copyTestCut b) (TB).cut hcut hi0 d (Y.centreSortCode Hz) (Y.centreLiftData Hz) hz
    have hs2 := kapp% @RNatCell.strandCross_at_pair q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).copyObj (TB).copyCoords (TB).copyPass
      (Y.copyTestCut b) d (Y.centreSortCode Hz) hs1
    kernel_exact hs2
  | comp j =>
    subst hJ
    have hs1 := kapp% @RNatCell.strandCross_jCut q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).pass (TB).copyObj hZ (TB).copyCoords
      (by kernel_refl) (TB).copyPass (Y.copyTestCut b) (TB).cut hcut hi0 hR hN hcar d Hg Dm n h hs hE
      (fun ψ hψ hf => Y.testStrandPass_jCut_adj Hg b d Dm n h hs hE ψ hψ hf) hg
    have hs2 := kapp% @RNatCell.strandCross_at_pair q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y (TB).obj (TB).copyObj (TB).copyCoords (TB).copyPass
      (Y.copyTestCut b) d (Y.jCutSortCodeOld Dm n h hs hE) hs1
    kernel_exact hs2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
