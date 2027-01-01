module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamPadding
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacLaws
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftLaws
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftRetract
public import SymPlGH.Evaluation.Odd.Detectors.PaddingReadsComp
public import SymPlGH.Evaluation.Odd.Fine.TotalZeroVacuum
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The vacuum lift as a splitting of the total-zero lift of its shore (Section 15)

Lemma 15.16 (the total-zero lifts of both chains, with their tensor products, units, duals, the structural arrows
made natural by the anchor rule (products, coproducts, units, counits and crossings), their adjoints and the induced
crossings, generate a symmetric C*-tensor category, and linear combinations, direct sums and the splitting of
intertwining projections keep these properties; the vacuum lift of one letter, the total-zero lift of two; the anchor
rule with the unit anchor).

On the chain datum of a cell `c₀` with the projection letters (`famExt`), at a full corner, at every shore `k`: the
vacuum lift `X` lies in the total-zero lift `Z` of its shore after the unit of the probe on the first letter, and the
inclusion `u := ι_X ≫ (η ⊗ 1) ≫ ι_Zᵛ` is a split monomorphism natural for the crossings in both arguments. So the
symmetry of the crossings of the total-zero lifts gives that of the vacuum lifts.

* `liftCross_pair_reindex`: the symmetry of the crossings of two lifts of a family read along a map of the indices;
* `tensor_rightUnitorConj`, `famVac_coord_inl`, `famVac_coord_inr`: the coordinate identity `P_DD (P₀ ⊗ P₀) = P₀ ⊗ P₀`
  read through the right unitor of the second letter, at the left and at the mirror shores;
* `famVac_tensor_proj`: **the vacuum pair lies in the total-zero lift**: `(P₀ ⊗ P₀¹) ≫ Z.proj = P₀ ⊗ P₀¹` on `P²`,
  read by the padded presentations (`famLift_readsL_inl`, `famVacLift_readsL_inl`, …), which determine the maps;
* `famVacIns_proj`: **after the unit of the first letter the vacuum lift lies in the total-zero lift**;
* `famVacU_V`: the inclusion `u` of the vacuum lift into the total-zero lift (`Detectors.Alpha.retractIncl`) has the
  left inverse through the retraction of the unit (`Detectors.Alpha.retractProj`);
* `famBoth_fix`, `famBoth_law`: the total-zero and the vacuum lifts of all the shores in one family, `inl k` the
  total-zero lift and `inr k` the vacuum lift of the shore `k`, fix the tensors of units and satisfy the anchor law;
* `famVacU_objNatural`, `famVac_left_natural`: the inclusion intertwines the passages of the two lifts through every
  word, so their crossings through every lift (first argument);
* `famVac_right_natural`: **(Lemma 15.16) with the unit anchor at each of the three pieces of `u`**:
  the crossing of every
  lift through the vacuum lift is carried to its crossing through the total-zero lift (second argument);
* `famVacLifts_symm_of`: **(Section 15) for every pair of vacuum lifts** from that of the total-zero lifts.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Reindex

without_info_trees
variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc]
  [MonoidalLinear ℂ Cc] {dd : MonoidalDagger Cc} {act : ActualClass dd} {Dc : ChainData dd act} {Pk : Type}
  {Sc : Pk → Dc.ProbeSide} [Dc.FamilyLaws Sc] (real : ∀ b, ProbeRealization Dc (Sc b))

/-- **The symmetry of the crossings of two lifts, read along a map of the indices**: the crossing of `x` through `y`
only depends on the lifts at `x`, `y` and the probe of `y`, so a symmetry of the lifts `X ∘ f` at `x`, `y` is the
symmetry of the lifts `X` at `f x`, `f y`. -/
theorem liftCross_pair_reindex {Ξ Ξ' : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (Sc (side x))) (f : Ξ' → Ξ)
    (x y : Ξ') (x₀ y₀ : Ξ) (hx : f x = x₀) (hy : f y = y₀)
    (h : Detectors.Alpha.liftCross (side := fun z => side (f z)) real (fun z => X (f z)) x y ≫
      Detectors.Alpha.liftCross (side := fun z => side (f z)) real (fun z => X (f z)) y x = 𝟙 _) :
    Detectors.Alpha.liftCross real X x₀ y₀ ≫ Detectors.Alpha.liftCross real X y₀ x₀ = 𝟙 _ := by
  subst hx hy
  exact h

end Reindex

/-- **A tensor of two maps fixed by a map of `X ⊗ X` is fixed by its reading on `X ⊗ (X ⊗ 𝟙)`** through the right
unitor of the second factor. -/
theorem tensor_rightUnitorConj {X : SymPlGH.Evaluation.Frames.Coord} {f g : X ⟶ X} {Q : X ⊗ X ⟶ X ⊗ X}
    (h : (f ⊗ₘ g) ≫ Q = f ⊗ₘ g) :
    (f ⊗ₘ ((ρ_ X).hom ≫ g ≫ (ρ_ X).inv)) ≫ rightUnitorConj Q = f ⊗ₘ ((ρ_ X).hom ≫ g ≫ (ρ_ X).inv) := by
  have e : f ⊗ₘ ((ρ_ X).hom ≫ g ≫ (ρ_ X).inv) = (X ◁ (ρ_ X).hom) ≫ (f ⊗ₘ g) ≫ (X ◁ (ρ_ X).inv) := by
    simp only [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  rw [e]
  simp only [rightUnitorConj, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    reassoc_of% h]

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

without_info_trees
local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
open scoped Notation.VacLift

without_info_trees
open scoped Notation.VacE

without_info_trees
open scoped Notation.VacPow

without_info_trees
open scoped Notation.UReal

without_info_trees
set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

/-! ### The vacuum pair inside the total-zero lift -/

/-- **The coordinate identity `P_DD (P₀ ⊗ P₀) = P₀ ⊗ P₀` at a left shore**, read through the right unitor of the second
letter. -/
theorem famVac_coord_inl (j : Fin (M.outerFamily.slotCount O.sort true)) :
    (Coord.ofMat (X := ((Pad) (.inl j)).toPaddingData.Xo) (Y := ((Pad) (.inl j)).toPaddingData.Xo)
        (d.vacuumProj false) ⊗ₘ famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j) ≫
      famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j) =
    Coord.ofMat (X := ((Pad) (.inl j)).toPaddingData.Xo) (Y := ((Pad) (.inl j)).toPaddingData.Xo)
        (d.vacuumProj false) ⊗ₘ famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j :=
  tensor_rightUnitorConj (Coord.hom_ext (d.totalZeroPair_mul_vacuum false))

/-- **The coordinate identity `P̄_DD (P₀ ⊗ P₀) = P₀ ⊗ P₀` at a mirror shore**, read through the right unitor of the
second letter. -/
theorem famVac_coord_inr (l : Fin (M.outerFamily.slotCount O.sort false)) :
    (Coord.ofMat (X := ((Pad) (.inr l)).toPaddingData.Xo) (Y := ((Pad) (.inr l)).toPaddingData.Xo)
        (d.vacuumProj true) ⊗ₘ famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l) ≫
      famPDDΦ M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l) =
    Coord.ofMat (X := ((Pad) (.inr l)).toPaddingData.Xo) (Y := ((Pad) (.inr l)).toPaddingData.Xo)
        (d.vacuumProj true) ⊗ₘ famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l :=
  tensor_rightUnitorConj (Coord.hom_ext (d.totalZeroPair_star_mul_vacuum true))

/-- **The vacuum pair lies in the total-zero lift at a left shore**: `(P₀ ⊗ P₀¹) Z.proj = P₀ ⊗ P₀¹` on `P²`, read by the
left padded presentations of `P²`, which determine the maps. -/
theorem famVac_tensor_proj_inl (j : Fin (M.outerFamily.slotCount O.sort true)) :
    ((VacE) (.inl j) ⊗ₘ (VacPow) (.inl j)) ≫ ((Lift) (.inl j)).proj = (VacE) (.inl j) ⊗ₘ (VacPow) (.inl j) := by
  have hE : ((Pad) (.inl j)).ReadsL ((VacE) (.inl j))
      (Coord.ofMat (X := ((Pad) (.inl j)).toPaddingData.Xo) (Y := ((Pad) (.inl j)).toPaddingData.Xo)
        (d.vacuumProj false)) :=
    PaddingPresentations.readsL_congr
      (famVacE_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
      ((Fm).toShores.extPadding_readsL O.res hV hp (Act) ((Cut) (.inl j)) ((CutPass) (.inl j)) (.inl j)
        ((Cutι) (.inl j)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
        (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j)) (M.leftVacuum d).hom
        (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true j)))
  have hP : (PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) 1).ReadsL ((VacPow) (.inl j))
      (famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j) :=
    PaddingPresentations.readsL_congr
      (famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inl j)).symm
      (famVacLift_readsL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
  have hT : (PaddingPresentations.power ((Sides) (.inl j)) ((Pad) (.inl j)) 2).ReadsL
      ((VacE) (.inl j) ⊗ₘ (VacPow) (.inl j))
      (Coord.ofMat (X := ((Pad) (.inl j)).toPaddingData.Xo) (Y := ((Pad) (.inl j)).toPaddingData.Xo)
        (d.vacuumProj false) ⊗ₘ famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j) :=
    PaddingPresentations.readsL_tensor hE hP
  have hZ := famLift_readsL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j
  exact PaddingPresentations.eq_of_readsL
    (PaddingPresentations.readsL_of_eq (PaddingPresentations.readsL_comp hT hZ)
      (famVac_coord_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j)) hT

/-- **The vacuum pair lies in the total-zero lift at a mirror shore.** -/
theorem famVac_tensor_proj_inr (l : Fin (M.outerFamily.slotCount O.sort false)) :
    ((VacE) (.inr l) ⊗ₘ (VacPow) (.inr l)) ≫ ((Lift) (.inr l)).proj = (VacE) (.inr l) ⊗ₘ (VacPow) (.inr l) := by
  have hE : ((Pad) (.inr l)).ReadsL ((VacE) (.inr l))
      (Coord.ofMat (X := ((Pad) (.inr l)).toPaddingData.Xo) (Y := ((Pad) (.inr l)).toPaddingData.Xo)
        (d.vacuumProj true)) :=
    PaddingPresentations.readsL_congr
      (famVacE_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
      ((Fm).toShores.extPadding_readsL O.res hV hp (Act) ((Cut) (.inr l)) ((CutPass) (.inr l)) (.inr l)
        ((Cutι) (.inr l)) (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
        (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l)) (M.rightVacuum d).hom
        (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false l)))
  have hP : (PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) 1).ReadsL ((VacPow) (.inr l))
      (famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l) :=
    PaddingPresentations.readsL_congr
      (famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inr l)).symm
      (famVacLift_readsL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
  have hT : (PaddingPresentations.power ((Sides) (.inr l)) ((Pad) (.inr l)) 2).ReadsL
      ((VacE) (.inr l) ⊗ₘ (VacPow) (.inr l))
      (Coord.ofMat (X := ((Pad) (.inr l)).toPaddingData.Xo) (Y := ((Pad) (.inr l)).toPaddingData.Xo)
        (d.vacuumProj true) ⊗ₘ famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l) :=
    PaddingPresentations.readsL_tensor hE hP
  have hZ := famLift_readsL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l
  exact PaddingPresentations.eq_of_readsL
    (PaddingPresentations.readsL_of_eq (PaddingPresentations.readsL_comp hT hZ)
      (famVac_coord_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l)) hT

/-- **The vacuum pair lies in the total-zero lift at every shore.** -/
theorem famVac_tensor_proj : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL,
    ((VacE) k ⊗ₘ (VacPow) k) ≫ ((Lift) k).proj = (VacE) k ⊗ₘ (VacPow) k
  | .inl j => famVac_tensor_proj_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j
  | .inr l => famVac_tensor_proj_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l

/-- **After the unit of the first letter the vacuum lift lies in the total-zero lift** of its shore: the vacuum fixes
the unit of the probe (`vunit`), so `ι_X ≫ (η ⊗ 1) = ι_X ≫ (η ⊗ 1) ≫ (P₀ ⊗ P₀¹)`. -/
theorem famVacIns_proj (vunit : ∀ k, ((Sides) k).probe.unit ≫ (VacE) k = ((Sides) k).probe.unit)
    (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ((VacLift) k).incl ≫ Detectors.Alpha.unitIns ((Sides) k) 1 ≫ ((Lift) k).proj =
      ((VacLift) k).incl ≫ Detectors.Alpha.unitIns ((Sides) k) 1 :=
  Detectors.Alpha.unitIns_proj ((Sides) k) ((VacLift) k).incl (vunit k)
    ((congrArg (fun f => ((VacLift) k).incl ≫ f)
      (famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k)).symm.trans
      ((VacLift) k).incl_comp_proj)
    (famVac_tensor_proj M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ k)

/-! ### The split inclusion of the vacuum lift into the total-zero lift -/

/- `VU k`: the inclusion of the vacuum lift of the shore `k` into its total-zero lift, `ι_X ≫ (η ⊗ 1) ≫ ι_Zᵛ`
(`Detectors.Alpha.retractIncl`). -/
without_info_trees
set_option hygiene false in
local notation "VU" k => Detectors.Alpha.retractIncl ((Sides) k) ((VacLift) k).incl ((Lift) k).incl

/- `VV k`: the left inverse of `VU k` through the retraction of the unit of the probe, `ι_Z ≫ (r ⊗ 1) ≫ λ ≫ ι_Xᵛ`
(`Detectors.Alpha.retractProj`). -/
without_info_trees
set_option hygiene false in
local notation "VV" k => Detectors.Alpha.retractProj ((Sides) k) ((VacLift) k).incl ((Lift) k).incl
  ((UReal) k).retract

/-- **The inclusion of the vacuum lift into the total-zero lift is a split monomorphism.** -/
theorem famVacU_V (vunit : ∀ k, ((Sides) k).probe.unit ≫ (VacE) k = ((Sides) k).probe.unit)
    (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (VU k) ≫ (VV k) = 𝟙 _ :=
  Detectors.Alpha.unitIns_split ((Sides) k) ((VacLift) k).incl ((VacLift) k).incl_iso ((Lift) k).incl
    ((UReal) k).unit_retract
    (famVacIns_proj M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ vunit k)

/-- **The inclusion intertwines the passages of the vacuum lift and of the total-zero lift through every word**: the
inclusion of the vacuum lift, the inserted unit and the adjoint inclusion of the total-zero lift each intertwine them
(`TotalZeroLift.incl_objNatural`, `unitIns_objNatural`, `TotalZeroLift.inclAdj_objNatural`). -/
theorem famVacU_objNatural (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (T : List Bool) :
    ObjNatural (((VacLift) k).wordPassage T) (((Lift) k).wordPassage T)
      (VU k) :=
  (((VacLift) k).incl_objNatural T).comp
    ((Detectors.Alpha.unitIns_objNatural ((Sides) k) (ChainData.FamilyLaws.laws (D := Ext) (S := Sides) k) 1 T).comp
      (((Lift) k).inclAdj_objNatural T))

/-! ### The vacuum lifts and the total-zero lifts in one family -/

/- `Both`: the total-zero lifts and the vacuum lifts of all the shores in one family, `inl k` the total-zero lift and
`inr k` the vacuum lift of the shore `k` (a recursor on the sum, so that it reduces on constructors). -/
without_info_trees
set_option hygiene false in
local notation "Both" => fun (x : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  Sum.rec (motive := fun x => TotalZeroLift ((Sides) (Sum.elim id id x))) (fun k => (Lift) k)
    (fun k => (VacLift) k) x

/-- The projections of the lifts of the family fix the tensors of units (`famLifts_fix` and the fixing of the units by
the vacua, `vfix`). -/
theorem famBoth_fix
    (vfix : ∀ k, ((Sides) k).unitPow ((VacLift) k).n ≫ ((VacLift) k).proj = ((Sides) k).unitPow ((VacLift) k).n) :
    ∀ x, ((Sides) (Sum.elim id id x)).unitPow ((Both) x).n ≫ ((Both) x).proj =
      ((Sides) (Sum.elim id id x)).unitPow ((Both) x).n :=
  fun x => Sum.rec (motive := fun x => ((Sides) (Sum.elim id id x)).unitPow ((Both) x).n ≫ ((Both) x).proj =
      ((Sides) (Sum.elim id id x)).unitPow ((Both) x).n)
    (fun k => M.famLift_fix d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
      (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
      (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
      (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
      (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
      (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) k) vfix x

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The anchor laws of the lifts of the family** (Lemma 15.16): `famLift_anchorLaw` and `famVacLift_anchorLaw`. -/
theorem famBoth_law (lxfer : LocalToFine D period M.X hl hr) :
    ∀ x, Detectors.Alpha.AnchorLaw ((Both) x).wordPassage
  | .inl k => famLift_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw h_vv c₀ lxfer k
  | .inr k => famVacLift_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ lxfer k

/-! ### The crossings along the inclusion -/

/-- **First argument**: the crossings of the vacuum lift and of the total-zero lift of a shore through every lift of
the family are intertwined by the inclusion. -/
theorem famVac_left_natural (k : Fin (Fm).hR ⊕ Fin (Fm).hL)
    (w : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) :
    ((VU k) ▷ ((Both) w).range) ≫
        Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := Sum.elim id id) (fun k => ((UReal) k).toReal)
          (Both) (.inl k) w =
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := Sum.elim id id) (fun k => ((UReal) k).toReal)
          (Both) (.inr k) w ≫
        (((Both) w).range ◁ (VU k)) :=
  Detectors.Alpha.liftCross_left_natural (D := Ext) (S := Sides) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (Both) (x := .inr k) (z := .inl k) _
    (famVacU_objNatural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ k) w

section
include l₀ hl₀ r₀ hr₀ h_vv
set_option maxHeartbeats 400000 in
/-- **Second argument, Lemma 15.16 with the unit anchor at each of the three pieces of the inclusion**: the inclusion of
the vacuum lift into the first power of the probe, the inserted unit and the adjoint inclusion of the total-zero lift
carry the product state of the words to the product state and are actual, so the crossing of every lift of the family
through the vacuum lift is carried to its crossing through the total-zero lift. -/
theorem famVac_right_natural (lxfer : LocalToFine D period M.X hl hr)
    (vfix : ∀ k, ((Sides) k).unitPow ((VacLift) k).n ≫ ((VacLift) k).proj = ((Sides) k).unitPow ((VacLift) k).n)
    (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (y : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) :
    (((Both) y).range ◁ (VU k)) ≫
        Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := Sum.elim id id) (fun k => ((UReal) k).toReal)
          (Both) y (.inl k) =
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := Sum.elim id id) (fun k => ((UReal) k).toReal)
          (Both) y (.inr k) ≫
        ((VU k) ▷ ((Both) y).range) :=
  Detectors.Alpha.liftCross_right_natural_three (D := Ext) (S := Sides) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Both) (fun k => ((UReal) k).unit_retract)
    (famBoth_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ vfix)
    (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famBoth_law M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer) y (x := .inr k) (z := .inl k)
    (U₂ := .tensor (.of (.inr (.inl k))) .unit)
    (U₃ := .tensor (.of (.inr (.inl k))) (.tensor (.of (.inr (.inl k))) .unit))
    ((VacLift) k).incl (Detectors.Alpha.unitIns ((Sides) k) 1) ((Lift) k).inclAdj
    (Detectors.Alpha.lstate_incl (D := Ext) (S := Sides) (side := Sum.elim id id) (Both)
      (famBoth_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ vfix) (.inr k))
    (Detectors.Alpha.unitPow_unitIns ((Sides) k) 1) rfl ((VacLift) k).incl_actual
    (Detectors.Alpha.unitIns_actual ((Sides) k) 1 (Detectors.Alpha.side_unit_actual (D := Ext) (S := Sides) k))
    ((Lift) k).inclAdj_actual

end

/-! ### The symmetry of the crossings of the vacuum lifts -/

section
include l₀ hl₀ r₀ hr₀ h_vv
set_option maxHeartbeats 400000 in
/-- **(Section 15) for every pair of vacuum lifts** (the same lift, two lifts of different sorts,
two lifts of one sort at
different positions), from the symmetry of the crossings of the total-zero lifts of their shores (`hZ`): the inclusions
are split monomorphisms natural in both arguments (`Detectors.Alpha.liftCross_symm_of_retract`). -/
theorem famVacLifts_symm_of (lxfer : LocalToFine D period M.X hl hr)
    (vunit : ∀ k, ((Sides) k).probe.unit ≫ (VacE) k = ((Sides) k).probe.unit)
    (vfix : ∀ k, ((Sides) k).unitPow ((VacLift) k).n ≫ ((VacLift) k).proj = ((Sides) k).unitPow ((VacLift) k).n)
    (hZ : Detectors.Alpha.LiftSymm (D := Ext) (S := Sides)
      (side := fun x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL) =>
        Sum.elim id id (Sum.inl (ofLex x) : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)))
      (fun k => ((UReal) k).toReal)
      (fun x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL) =>
        (Both) (Sum.inl (ofLex x) : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)))) :
    Detectors.Alpha.LiftSymm (D := Ext) (S := Sides) (side := id) (fun k => ((UReal) k).toReal) (VacLift) :=
  fun a b => Detectors.Alpha.liftCross_symm_of_retract (D := Ext) (S := Sides) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (Both) (x := .inr a) (x' := .inr b) (z := .inl a) (z' := .inl b)
    (VU a) (VV a)
    (VU b) (VV b)
    (famVacU_V M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ vunit a)
    (famVacU_V M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ vunit b)
    (famVac_right_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ lxfer vfix b (.inl a))
    (famVac_right_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ lxfer vfix a (.inl b))
    (famVac_left_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ a (.inr b))
    (famVac_left_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ b (.inr a))
    (liftCross_pair_reindex (fun k => ((UReal) k).toReal) (Both)
      (fun x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL) =>
        (Sum.inl (ofLex x) : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)))
      (toLex a) (toLex b) (.inl a) (.inl b) rfl rfl (hZ (toLex a) (toLex b)))

end

end SymPlGH.Evaluation.Odd.Record
