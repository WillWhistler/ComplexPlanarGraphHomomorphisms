module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineStrandIso
public import SymPlGH.Evaluation.Odd.Record.PairReadLactDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram of the labels on the strand of the cell (Lemmas 15.16 and 15.17)

Lemma 15.17 (the positive bends of the opened carriers are standard for the canonical module traces), Lemma 15.16
(`G` a scaled isometry).

With `U₀` the reading at the copied point pair of the realized fine host `F'` on the wire twin and `E` the trace form
of the legs on the strand:

* `probeRange_fineChartRd`: the rows of `U₀` lie in the range of the two probes, so `E U₀ = U₀`
  (with `strandGram_eq_probeRange`);
* `fineChartReal_comp_adjoint_corner`, `fineCorner_comp_adjoint`: `F' F'^† = lact e` on the fine host letter: the
  realizations of the probes and the two corner inclusions are isometries, the two corner coordinates have ranges `e`
  on the two letters, and `e` acts equally on both sides of the first letter (`cornerMap_gram_lact`);
* `fineChartRd_gram`: **`U₀ᴴ U₀ = 1`**, the reading of `lact e` at the copied point pair;
* `fineChartRd_iso`: **`U₀ᴴ E U₀ = 1`**, the premise `hiso` on the labels.
-/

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

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.F'Y Notation.tauY_cpLY_etc
  Notation.probeInclY_probeRangeY



section CornerGram

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The Gram of a corner map through two isometric corner inclusions** is the left action of the corner unit. -/
theorem cornerMap_gram_lact {X A L A' L' Bq Bp : BimCat F} (pj : X ⟶ A ⊗ L) (jR : A' ⟶ A) (jL : L' ⟶ L) (iB : A' ⟶ Bq)
    (iA : L' ⟶ Bp) (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (he : e ≫ e = e) (hc : UnitCommutes e A)
    (hB : iB ≫ BimCat.adj iB = 𝟙 _) (hA : iA ≫ BimCat.adj iA = 𝟙 _) (rR : BimCat.adj jR ≫ jR = unitLeft e A)
    (rL : BimCat.adj jL ≫ jL = unitLeft e L) (hp : pj ≫ BimCat.adj pj = 𝟙 X) :
    (pj ≫ BimCat.adj (jR ⊗ₘ jL) ≫ (iB ⊗ₘ iA)) ≫ BimCat.adj (pj ≫ BimCat.adj (jR ⊗ₘ jL) ≫ (iB ⊗ₘ iA)) =
      lact e X := by
  have aa : BimCat.adj (BimCat.adj (jR ⊗ₘ jL)) = jR ⊗ₘ jL :=
    BimCat.mat_injective (by rw [BimCat.mat_adj, BimCat.mat_adj, Matrix.conjTranspose_conjTranspose])
  have hG : (iB ⊗ₘ iA) ≫ BimCat.adj (iB ⊗ₘ iA) = 𝟙 _ := by
    rw [BimCat.adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom, hB, hA,
      MonoidalCategory.id_tensorHom_id]
  have hJ : BimCat.adj (jR ⊗ₘ jL) ≫ (jR ⊗ₘ jL) = unitLeft e (A ⊗ L) := by
    rw [BimCat.adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom, rR, rL]
    exact unitLeft_tensor_of_commutes he hc L
  rw [BimCat.adj_comp_bim', BimCat.adj_comp_bim', aa]
  simp only [Category.assoc]
  have ul : unitLeft e (A ⊗ L) = lact e (A ⊗ L) := rfl
  rw [reassoc_of% hG, reassoc_of% hJ, ul, ← Category.assoc, ← lact_natural, Category.assoc, hp,
    Category.comp_id]

end CornerGram

section RangeGeneric

variable {Cg : Type*} [Category Cg] [MonoidalCategory Cg] [Preadditive Cg] [Linear ℂ Cg]
  [MonoidalPreadditive Cg] [MonoidalLinear ℂ Cg] {dg : MonoidalDagger Cg}

/-- A map through an isometry is fixed by the range projection of the isometry. -/
theorem comp_range_of_iso {X₁ X₂ X₃ : Cg} (f : X₁ ⟶ X₂) (i : X₂ ⟶ X₃) (h : i ≫ dg.adjoint i = 𝟙 X₂) :
    (f ≫ i) ≫ (dg.adjoint i ≫ i) = f ≫ i := by
  rw [Category.assoc, ← Category.assoc i, h, Category.id_comp]

/-- A map followed by an isometry `r` and the conjugate `r† g r` is the map followed by `g` and `r`. -/
theorem comp_conj_of_iso {X₁ X₂ X₃ : Cg} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₂) (r : X₂ ⟶ X₃)
    (h : r ≫ dg.adjoint r = 𝟙 X₂) (hg : f ≫ g = f) : (f ≫ r) ≫ (dg.adjoint r ≫ g ≫ r) = f ≫ r := by
  rw [Category.assoc, ← Category.assoc r, h, Category.id_comp, ← Category.assoc, hg]

/-- A map followed by two isometries has the Gram of the map. -/
theorem comp_adjoint_of_isos {X₁ X₂ X₃ X₄ : Cg} (f : X₁ ⟶ X₂) (i : X₂ ⟶ X₃) (r : X₃ ⟶ X₄)
    (hi : i ≫ dg.adjoint i = 𝟙 X₂) (hr : r ≫ dg.adjoint r = 𝟙 X₃) :
    ((f ≫ i) ≫ r) ≫ dg.adjoint ((f ≫ i) ≫ r) = f ≫ dg.adjoint f := by
  rw [dg.adjoint_comp, dg.adjoint_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hr, reassoc_of% hi]

end RangeGeneric

set_option maxHeartbeats 1600000 in
/-- The realized fine host is fixed by the realized range of the two probes. -/
theorem fineChartReal_probeRange : (F'Y) ≫ (AlphY).realize (probeRange Y).hom = (F'Y) := by
  have h1 : (AlphY).rincl XW ≫ (EDagY).adjoint ((AlphY).rincl XW) = 𝟙 _ := (AlphY).rincl_iso XW
  have h2 : (inclTF) ≫ (EDagY).adjoint (inclTF) = 𝟙 _ :=
    tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso
  have hF := comp_range_of_iso (fineCornerY Y) (inclTF) h2
  exact comp_conj_of_iso (fineChartWord Y) ((EDagY).adjoint (inclTF) ≫ (inclTF)) ((AlphY).rincl XW) h1 hF

set_option maxHeartbeats 1600000 in
/-- **The rows of the reading of the realized fine host at the copied point pair lie in the range of the two probes**
(Lemmas 15.16 and 15.17). -/
theorem probeRange_fineChartRd (a : Y.strandIdx) (p : Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) :
    ∑ a', (cellPtRead Y).rd (probeRangeY) (cellPairPt S, a) (cellPairPt S, a') * fineChartRd Y a' p =
      fineChartRd Y a p := by
  have hR : (AlphY).realize (probeRange Y).hom ∈ (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (probeRange_actual Y)
  have e := cellRead_comp_pt Y (g := (F'Y)) (h := (AlphY).realize (probeRange Y).hom) (fineChartReal_actual Y) hR
    (T0Y) a
  have e2 : (CRc) ((F'Y) ≫ (AlphY).realize (probeRange Y).hom) (T0Y, a) (T0Y, p) = (CRc) (F'Y) (T0Y, a) (T0Y, p) := by
    rw [fineChartReal_probeRange Y]
  exact (e p).symm.trans e2


set_option maxHeartbeats 1600000 in
/-- `F' F'^† = G G^†` for the corner map `G`: the realizations of the probes are isometries. -/
theorem fineChartReal_comp_adjoint_corner :
    (F'Y) ≫ (EDagY).adjoint (F'Y) = fineCornerY Y ≫ (EDagY).adjoint (fineCornerY Y) := by
  have h1 : (AlphY).rincl XW ≫ (EDagY).adjoint ((AlphY).rincl XW) = 𝟙 _ := (AlphY).rincl_iso XW
  have h2 : (inclTF) ≫ (EDagY).adjoint (inclTF) = 𝟙 _ :=
    tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso
  exact comp_adjoint_of_isos (fineCornerY Y) (inclTF) ((AlphY).rincl XW) h2 h1

set_option maxHeartbeats 1600000 in
/-- **`G G^† = lact e` on the fine host letter**: the two corner inclusions are isometries, the
two corner coordinates have ranges `e`, and `e` acts equally on both sides of the first letter. -/
theorem fineCorner_comp_adjoint :
    fineCornerY Y ≫ (EDagY).adjoint (fineCornerY Y) = lact (PosEY) (Word.letter (Sum.inr (FPY))) := by
  have hP := cellPosE_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have he := congrArg InducedCategory.Hom.hom (cellPosE_idem Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
  have hB := cellIncB_iso Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hA := cellIncA_iso Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have rR := Y.M.cellSplitCalARight_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have rL := Y.M.cellSplitCalALeft_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hc := Y.M.posCommutes_calA_right Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR)
  rw [← hP] at rR rL hc
  apply InducedCategory.hom_ext
  exact cornerMap_gram_lact (PJY) (SplRY).j (SplLY).j _ _ _ he hc hB hA rR rL (ReadWords.projJ_iso _)

set_option maxHeartbeats 1600000 in
/-- **The reading of the realized fine host is an isometry on the labels**: `U₀ᴴ U₀ = 1`. -/
theorem fineChartRd_gram : (fineChartRd Y)ᴴ * fineChartRd Y = 1 := by
  have hpe := cellRead_cellPos_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
  have hpa := cell_extHom_cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hl := cellRead_lact_diag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) _ hpa hpe
    (u := Word.letter (Sum.inr (FPY))) (by unfold ExtCoiso; exact BimCat.rangeι_range _ _ _)
  have hA := cellRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (fineChartReal_actual Y)
  have hw := (fineChartReal_comp_adjoint_corner Y).trans (fineCorner_comp_adjoint Y)
  ext p p'
  have e := cellRead_comp_pt Y (g := (F'Y)) (h := (EDagY).adjoint (F'Y)) (fineChartReal_actual Y)
    ((EActY).adjoint_mem (fineChartReal_actual Y)) (T0Y) p p'
  have e2 : (CRc) ((F'Y) ≫ (EDagY).adjoint (F'Y)) (T0Y, p) (T0Y, p') =
      (CRc) (lact (PosEY) (Word.letter (Sum.inr (FPY)))) (T0Y, p) (T0Y, p') := by rw [hw]
  rw [Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans (e.symm.trans (e2.trans ?_))
  · rw [hA]
    rfl
  · rw [hl, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, ite_eq_left rfl, one_mul]
    rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
