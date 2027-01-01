module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineStrandGram
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block at the copied point pair of a map of the probes compressed by the corner map (Lemma 15.17)

Lemma 15.17 (the reading at the last pair of slots), Lemma 15.17 (the corner map
`G` of the fine host into the probes), Lemma 15.17 (frame coordinates for the trace).

At the cell (`RNatCell`), with `G = fineCornerY` and `G₀` its reading at the copied point pair (`cornerBlk`):

* `cornerBlk_gram`: **`G₀ᴴ G₀ = 1`**, since `G G^† = lact e` on the fine host letter and `e` reads as the identity at
  the copied point pair;
* `fineCornerY_conj_block`: **for every actual map `φ` of the two probes, the reading of `G φ G^†` at the copied point
  pair is `G₀ᴴ φ₀ G₀`**, `φ₀` the reading of `φ` at the copied point pair (`probeBlk`), since the reading is diagonal
  in the points and takes composites to products.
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
  Notation.probeInclY_probeRangeY Notation.CoY Notation.GdY

/-- **The reading of the corner map at the copied point pair.** -/
def cornerBlk :=
  Matrix.of fun c y => (CRc) (fineCornerY Y) (T0Y, c) (T0Y, y)

/-- **The reading of a map of the two probes at the copied point pair.** -/
def probeBlk (φ : (CoY) ⟶ (CoY)) :=
  Matrix.of fun c d => (CRc) φ (T0Y, c) (T0Y, d)

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- An entry of a conjugated matrix. -/
theorem conjBlk_apply {α β : Type} [Fintype α] (U : Matrix α β ℂ) (W : Matrix α α ℂ) (g y : β) :
    (Uᴴ * W * U) g y = ∑ c, star (U c g) * ∑ a, W c a * U a y := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

set_option maxHeartbeats 1600000 in
/-- **The reading of the corner map at the copied point pair is an isometry**: `G₀ᴴ G₀ = 1`. -/
theorem cornerBlk_gram : (cornerBlk Y)ᴴ * cornerBlk Y = 1 := by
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
    (fineCornerY_actual Y)
  have hw := fineCorner_comp_adjoint Y
  ext p p'
  have e := cellRead_comp_pt Y (g := fineCornerY Y) (h := GdY) (fineCornerY_actual Y)
    ((EActY).adjoint_mem (fineCornerY_actual Y)) (T0Y) p p'
  have e2 : (CRc) (fineCornerY Y ≫ GdY) (T0Y, p) (T0Y, p') =
      (CRc) (lact (PosEY) (Word.letter (Sum.inr (FPY)))) (T0Y, p) (T0Y, p') := by rw [hw]
  rw [Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans (e.symm.trans (e2.trans ?_))
  · rw [hA]
    rfl
  · rw [hl, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, ite_eq_left rfl, one_mul]

set_option maxHeartbeats 1600000 in
/-- **A map of the two probes compressed by the corner map reads at the copied point pair as `G₀ᴴ φ₀ G₀`**, for every
actual `φ`. -/
theorem fineCornerY_conj_block (φ : (CoY) ⟶ (CoY)) (hφ : φ ∈ (EActY).actual) :
    (Matrix.of fun g y => (CRc) (fineCornerY Y ≫ φ ≫ GdY) (T0Y, g) (T0Y, y) :
      Matrix (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY)))
        (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) ℂ) =
      (cornerBlk Y)ᴴ * probeBlk Y φ * cornerBlk Y := by
  have hG := fineCornerY_actual Y
  have hA := cellRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hG
  ext g y
  have e1 := cellRead_comp_pt Y hG hφ (T0Y)
  have e2 := cellRead_comp_pt Y ((EActY).comp_mem hG hφ) ((EActY).adjoint_mem hG) (T0Y) g y
  rw [Matrix.of_apply]
  rw [← Category.assoc]
  refine e2.trans (Eq.trans ?_ (conjBlk_apply _ _ g y).symm)
  refine Finset.sum_congr rfl fun c _ => ?_
  have hD : (CRc) (GdY) (T0Y, g) (T0Y, c) = star (cornerBlk Y c g) := by rw [hA]; rfl
  exact congrArg₂ (· * ·) hD (e1 c y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
