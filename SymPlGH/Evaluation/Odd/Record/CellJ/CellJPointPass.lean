module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterPasses
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairLetters
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pulled host point is passed by the pair of lifts as through the unit (Lemmas 15.17 and 15.16)

Lemmas 15.17 and 15.16 (the passages of the lifts are compressions of the cabled passages through the wires).

* `Detectors.Alpha.liftPairPass_ofUnit_of_wires`: a point of the word of two lifts passed as through the unit by the
  passages of the pair through `W` and `Wᵛ` is passed so through every word of the alphabet of the lifts;
* `cellJDiag_objNatural`: the diagonal of the centre is flipped by the passages of the two host letters through the
  wires (its parts are: the unit, the adjoint of the product, the vacuum and `Λ`);
* `RNatCell.jHostPoint_pass`: the host point pulled back to the lift word is passed by the pair of lifts through every
  word as through the unit.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
without_info_trees
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
without_info_trees
variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

without_info_trees
open scoped Notation.FL

/-- **A point of two lifts passed as through the unit through the wires is passed so through every word**
(Lemma 15.16): the passages of the lifts through the letters are compressions of their cabled passages through the
wires. -/
theorem liftPairPass_ofUnit_of_wires {x₁ x₂ : Ξ} (g : 𝟙_ C ⟶ aread (lobj X) (liftPairWord X x₁ x₂))
    (hu : ∀ b, ObjNatural (Passage.ofUnit (D.letter b))
      (((X x₁).letterPassage b).tensorLeft ((X x₂).letterPassage b)) g) :
    ∀ v, Detectors.ObjNatural (Passage.ofUnit (aread (lobj X) v)) (liftPairPass real ru X hru fix hut law x₁ x₂ v) g :=
  objNatural_pairWord_unit ((FL).letters x₁) ((FL).letters x₂) g
    (fun l => objNatural_pairRestrict_unit _ _ _ ((liftAlphabet real ru X hru fix).ι_iso l)
      ((FL).rule x₁ l) ((FL).rule x₂ l) g (objNatural_cablePair_unit D _ _ g hu _))

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

without_info_trees
open scoped Notation.Shc
without_info_trees
open scoped Notation.actc
without_info_trees
open scoped Notation.ExtC
without_info_trees
open scoped Notation.EDagC
without_info_trees
open scoped Notation.UReal_cellJ
without_info_trees
open scoped Notation.Real_cellJ
without_info_trees
open scoped Notation.Retr
without_info_trees
open scoped Notation.URet
without_info_trees
open scoped Notation.Hut_cellJ
without_info_trees
open scoped Notation.PLift
without_info_trees
open scoped Notation.PFam
without_info_trees
open scoped Notation.Co
without_info_trees
open scoped Notation.CrossE
without_info_trees
open scoped Notation.muC
without_info_trees
open scoped Notation.etaC
without_info_trees
open scoped Notation.Ev
without_info_trees
open scoped RNatCell.Notation.Lam

without_info_trees
open scoped Notation.QP

/-- **A whiskered natural map is natural for the tensor of the passages.** -/
theorem objNatural_whiskerRight' {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞} {A B Z : 𝒞} {p : Passage dg A Z}
    {p' : Passage dg B Z} {f : A ⟶ B} (hf : Detectors.ObjNatural p p' f) (q : Passage dg B Z) :
    Detectors.ObjNatural (p.tensorLeft q) (p'.tensorLeft q) (f ▷ B) := by
  have hq : Detectors.ObjNatural q q (𝟙 B) := by
    unfold Detectors.ObjNatural
    simp
  have h := Detectors.ObjNatural.tensor hf hq
  rw [MonoidalCategory.tensorHom_id] at h
  exact h

set_option maxHeartbeats 400000 in
/-- **The adjoint of the host product is natural for the passages of the host letter.** -/
theorem cellJHostComul_objNatural (b : Bool) :
    Detectors.ObjNatural (QP b) ((QP b).tensorLeft (QP b)) ((EDagC).adjoint (muC)) :=
  (cellJHostMul_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz b).adjoint

set_option maxHeartbeats 400000 in
/-- **The vacuum on two host letters is natural for the passages of the host letters.** -/
theorem cellJVacE2_objNatural (b : Bool) :
    Detectors.ObjNatural ((QP b).tensorLeft (QP b)) ((QP b).tensorLeft (QP b)) ((Ev) ⊗ₘ (Ev)) :=
  Detectors.ObjNatural.tensor
    (cellJVacE_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (cellJVacE_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

set_option maxHeartbeats 400000 in
/-- **`Λ` on the first of two host letters is natural for the passages of the host letters.** -/
theorem cellJLambdaW_objNatural (b : Bool) :
    Detectors.ObjNatural ((QP b).tensorLeft (QP b)) ((QP b).tensorLeft (QP b)) ((Lam) ▷ (Co)) :=
  objNatural_whiskerRight' (cellLambda_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz b) (QP b)

set_option maxHeartbeats 1000000 in
/-- **The diagonal of the centre is flipped by the passages of the two host letters through the wires**
(Lemma 15.17): the unit is flipped, the product, the vacuum and `Λ` are natural. -/
theorem cellJDiag_objNatural (b : Bool) :
    Detectors.ObjNatural (Passage.ofUnit ((ExtC).letter b)) ((QP b).tensorLeft (QP b))
      (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz) := by
  have hη := cellJHostUnit_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw b
  have hA := cellJHostComul_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw hVe hpe hVz b
  have hB := cellJVacE2_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw b
  have hC := cellJLambdaW_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz b
  have h := (hη.comp (hA.comp hB)).comp hC
  exact h

without_info_trees
open scoped Notation.PLL
without_info_trees
open scoped Notation.Incl_cellJ

set_option maxHeartbeats 1000000 in
/-- **A multiple of the diagonal pulled back to the lift word is passed by the pair of lifts through every word as
through the unit** (Lemma 15.17). -/
theorem cellJDiag_pass (r : ℂ) :
    ∀ v, Detectors.ObjNatural (Passage.ofUnit (Detectors.Alpha.aread (Detectors.Alpha.lobj (PLift)) v))
      (Detectors.Alpha.liftPairPass (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (PLift) (URet)
        (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
        (Hut) (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
          r₀ hr₀ hw h_vv lxfer) true false v)
      ((r • cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz) ≫ (EDagC).adjoint (Incl)) := by
  have hw : ∀ b, Detectors.ObjNatural (Passage.ofUnit ((ExtC).letter b)) (PLL b)
      ((r • cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz) ≫ (EDagC).adjoint (Incl)) := fun b =>
    (Detectors.objNatural_smul r (cellJDiag_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz b)).comp
      (cellJIncl_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw hVe hpe hVz b).adjoint
  exact Detectors.Alpha.liftPairPass_ofUnit_of_wires _ _ _ _ _ _ _ _ hw

namespace RNatCell

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.QPY

without_info_trees
open scoped Notation.JRgY

without_info_trees
open scoped Notation.RawY

without_info_trees
open scoped Notation.InclY

without_info_trees
open scoped Notation.PLiftY

without_info_trees
open scoped Notation.UReal

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.PFixY

without_info_trees
open scoped Notation.PLawY

without_info_trees
open scoped Notation.PSymmY

without_info_trees
open scoped Notation.PairW

without_info_trees
open scoped Notation.PLL


without_info_trees
open scoped Notation.HY

without_info_trees
variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
without_info_trees
open scoped Notation.DgY

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.dBY

without_info_trees
open scoped Notation.etaY

without_info_trees
open scoped Notation.CoY

without_info_trees
open scoped Notation.PLL

/-- **The pulled host point is passed by the pair of lifts through every word as through the unit** (Lemma 15.17).
-/
theorem jHostPoint_pass :
    type_of% (cellJDiag_pass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
      (Y.jHostR c₀ / Y.jScale n)) :=
  cellJDiag_pass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
      (Y.jHostR c₀ / Y.jScale n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
