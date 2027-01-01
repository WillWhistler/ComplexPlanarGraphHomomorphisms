module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPointReads
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The code of the centre at the cell, read at the copied point pair (Section 15)

Section 15 (`e = l p` the image of the copied points; the host at `e` is the cut opening of
`C_0` over `eK⁺`), Lemma 15.17 (the range `Z` of the twist-corrected centre projection of `B`, with the product
multiplied by `d_B^(1/2)` and the unit divided by `d_B^(1/2)`, is an actual even code; the reading at the last pair of
slots).

For two vacua of lifts with the native twist and a natural projection `e` of the unit with its components
(`Detectors.Alpha.LiftCentres`):

* `liftHost_lact_eq_ract`: `e` acts equally on both sides of the host;
* `LiftCentres.cutCentre_adjoint`: the cut of the centre projection by `e` is self-adjoint, the sum of the centre
  projections of the range vacua of the components;
* `LiftCentres.lact_column`: the column of the host acts by `d_B⁻¹` on the cut by `e`;
* `liftVacuaNative_unit_eq`: the unit of the host is the product of the square roots of the scales times the unscaled
  unit.

At the cell, the code of the centre of the twisted host cut by the position `e = l p` of the cell
(`cellCentreRange`) has the product `a • m₀` and the unit `b • η₀`, `a = √d_B k_t k_f`, `a b = 1`
(`cellCentre_mul_eq`, `cellCentre_unit_eq`, `cellCentre_ab`); its projection absorbs both actions of `e`
(`cellCentreRange_lact`, `cellCentreRange_ract`), so it reads at the copied point pair (`cellCentreReads`) as a code on
the coordinates of the base word of the host (`cellCentreCode`). `RNatCell.zCode` is this code at the cell of a support
pair.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section CentreCode

without_info_trees
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **A closed arrow natural for the strands of the lifts acts equally on both sides of the host.** -/
theorem liftHost_lact_eq_ract {o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))}
    (hnat : ∀ p, (liftStrand real ru X hru fix hut law p).Natural o) :
    lact o (liftHost real ru X hru fix hut law V symm).obj = ract o (liftHost real ru X hru fix hut law V symm).obj :=
  Fine.unitCommutes_tensor
    (lact_eq_ract o (fun Y => (liftStrand real ru X hru fix hut law true).pass Y) (hnat true)
      ((liftStrand real ru X hru fix hut law true).unit))
    (lact_eq_ract o (fun Y => (liftStrand real ru X hru fix hut law false).pass Y) (hnat false)
      ((liftStrand real ru X hru fix hut law false).unit))

/-- **The unit of the host with the native twist** is the product of the square roots of the scales of the two vacua
times the unscaled unit. -/
theorem liftVacuaNative_unit_eq :
    (liftVacuaNative real ru X hru fix hut law V symm).host.unit =
      (RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) •
        ((λ_ (𝟙_ (AWords (lobj X)))).inv ≫
          (((wordChain X (side true)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
            ((wordChain X (side false)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V false).ιW))) := by
  change (λ_ (𝟙_ (AWords (lobj X)))).inv ≫ ((V true).alg.unit ⊗ₘ (V false).alg.unit) = _
  rw [tensorHom_eq_smul (LiftVacuum.alg_unit (V true)) (LiftVacuum.alg_unit (V false)), Linear.comp_smul]
  rfl

/-- **The unscaled unit of the host is actual.** -/
theorem liftVacuaNative_unit₀_actual :
    ((λ_ (𝟙_ (AWords (lobj X)))).inv ≫
      (((wordChain X (side true)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
        ((wordChain X (side false)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V false).ιW))) ∈
      (aWordsAct act (lobj X)).actual :=
  (aWordsAct act (lobj X)).comp_mem (ChainData.leftUnitor_inv_actual (act := aWordsAct act (lobj X)) _)
    (actual_tensorHom (aWordsAct act (lobj X)) (V true).unit₀_actual (V false).unit₀_actual)

namespace LiftCentres

without_info_trees
variable {real ru X hru fix hut law V symm} {e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))}
  (Cn : LiftCentres real ru X hru fix hut law V symm e)

include Cn in
/-- **The cut of the centre projection by `e` is self-adjoint**: it is the sum of the centre projections of the range
vacua of the components of `e` (Lemma 15.17). -/
theorem cutCentre_adjoint :
    (AWords.dagger d (lobj X)).adjoint ((liftHost real ru X hru fix hut law V symm).cutCentre e) =
      (liftHost real ru X hru fix hut law V symm).cutCentre e := by
  have hsum : (liftHost real ru X hru fix hut law V symm).cutCentre e =
      ∑ i, sepMorW (AWords.dagger d (lobj X)) (Cn.Vr i).mul (Cn.Vr i).unit (Cn.Vr i).self := by
    rw [VacuumPassage.cutCentre_eq, Cn.cover, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lift_rangeCentre_centre real ru X hru fix hut law V symm (Cn.proj i) (Cn.natural i) (Cn.Vr i) (Cn.mul_eq i)
      (Cn.unit_eq i) (Cn.self_eq i)]
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (Cn.Vr i).centre_adjoint

include Cn in
/-- **The column of the host acts by `d_B⁻¹` on the cut by `e`** (Lemma 15.17). -/
theorem lact_column :
    lact e (liftHost real ru X hru fix hut law V symm).obj ≫ liftColumn real ru X hru fix hut law V symm =
      ((Cn.dB : ℂ))⁻¹ • lact e (liftHost real ru X hru fix hut law V symm).obj := by
  rw [Cn.cover, Preadditive.sum_comp, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Cn.column i

end LiftCentres

end CentreCode

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The unscaled product and unit of the host -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section HostScaled

without_info_trees
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The unscaled twisted product of the host**: the native twist followed by the unscaled products of the two
vacua. -/
noncomputable def liftHostMul₀ :
    (liftHost real ru X hru fix hut law V symm).obj ⊗ (liftHost real ru X hru fix hut law V symm).obj ⟶
      (liftHost real ru X hru fix hut law V symm).obj :=
  SymPlGH.Evaluation.Odd.Fine.twist (V true).alg.obj (V false).alg.obj
      (liftVacPassages real ru X hru fix hut law V).nativeTwist ≫
    ((((V true).ιW ⊗ₘ (V true).ιW) ≫ (wordChain X (side true)).mul ≫
        (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
      (((V false).ιW ⊗ₘ (V false).ιW) ≫ (wordChain X (side false)).mul ≫
        (AWords.dagger d (lobj X)).adjoint (V false).ιW))

/-- **The unscaled unit of the host**: the tensor product of the unscaled units of the two vacua. -/
noncomputable def liftHostUnit₀ : 𝟙_ (AWords (lobj X)) ⟶ (liftHost real ru X hru fix hut law V symm).obj :=
  (λ_ (𝟙_ (AWords (lobj X)))).inv ≫
    (((wordChain X (side true)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
      ((wordChain X (side false)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V false).ιW))

/-- The multiplication of the lifted host is the product of the range constants of the two codes
    times the unscaled multiplication. -/
theorem liftHost_mul_eq :
    (liftHost real ru X hru fix hut law V symm).mul =
      (RangeClosure.k (V true).s * RangeClosure.k (V false).s) • liftHostMul₀ real ru X hru fix hut law V symm := by
  unfold liftHostMul₀
  exact liftVacuaNative_mul_eq real ru X hru fix hut law V symm

/-- The unit of the lifted host is the product of the range constants of the two codes times the
    unscaled unit. -/
theorem liftHost_unit_eq :
    (liftHost real ru X hru fix hut law V symm).unit =
      (RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) • liftHostUnit₀ real ru X hru fix hut law V symm := by
  unfold liftHostUnit₀
  exact liftVacuaNative_unit_eq real ru X hru fix hut law V symm

/-- The unscaled product of the host is actual. -/
theorem liftHostMul₀_actual :
    liftHostMul₀ real ru X hru fix hut law V symm ∈ (aWordsAct act (lobj X)).actual := by
  unfold liftHostMul₀
  exact liftVacuaNative_mul₀_actual real ru X hru fix hut law V

/-- The unscaled unit of the host is actual. -/
theorem liftHostUnit₀_actual :
    liftHostUnit₀ real ru X hru fix hut law V symm ∈ (aWordsAct act (lobj X)).actual := by
  unfold liftHostUnit₀
  exact liftVacuaNative_unit₀_actual X V

/-- The left action of an actual closed arrow is actual. -/
theorem lact_aWords_actual {e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))} (he : e ∈ (aWordsAct act (lobj X)).actual)
    (Y : AWords (lobj X)) : lact e Y ∈ (aWordsAct act (lobj X)).actual :=
  (aWordsAct act (lobj X)).comp_mem (ChainData.leftUnitor_inv_actual (act := aWordsAct act (lobj X)) Y)
    ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerRight_mem Y he)
      ((aWordsAct act (lobj X)).leftUnitor_mem Y))

/-- **The unscaled product of the code of the centre cut by `e`**: `(e' ⊗ e') m₀ e'`, `e' = e · Z`. -/
noncomputable def liftCutMul₀ (e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) :
    (liftHost real ru X hru fix hut law V symm).obj ⊗ (liftHost real ru X hru fix hut law V symm).obj ⟶
      (liftHost real ru X hru fix hut law V symm).obj :=
  ((liftHost real ru X hru fix hut law V symm).cutCentre e ⊗ₘ (liftHost real ru X hru fix hut law V symm).cutCentre e) ≫
    liftHostMul₀ real ru X hru fix hut law V symm ≫ (liftHost real ru X hru fix hut law V symm).cutCentre e

/-- **The unscaled unit of the code of the centre cut by `e`**: `η₀ e`. -/
noncomputable def liftCutUnit₀ (e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) :
    𝟙_ (AWords (lobj X)) ⟶ (liftHost real ru X hru fix hut law V symm).obj :=
  liftHostUnit₀ real ru X hru fix hut law V symm ≫ lact e (liftHost real ru X hru fix hut law V symm).obj

without_info_trees
variable {e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))} (he : e ∈ (aWordsAct act (lobj X)).actual)
  (hZ : (liftHost real ru X hru fix hut law V symm).regular.loopProj ∈ (aWordsAct act (lobj X)).actual)

include he hZ in
/-- The centre projection cut by an actual closed arrow is actual. -/
theorem liftCutCentre_actual :
    (liftHost real ru X hru fix hut law V symm).cutCentre e ∈ (aWordsAct act (lobj X)).actual :=
  (aWordsAct act (lobj X)).comp_mem (lact_aWords_actual X he _) hZ

include he hZ in
/-- The unscaled product of the code of the centre cut by an actual closed arrow is actual. -/
theorem liftCutMul₀_actual : liftCutMul₀ real ru X hru fix hut law V symm e ∈ (aWordsAct act (lobj X)).actual :=
  (aWordsAct act (lobj X)).comp_mem
    (actual_tensorHom (aWordsAct act (lobj X)) (liftCutCentre_actual real ru X hru fix hut law V symm he hZ)
      (liftCutCentre_actual real ru X hru fix hut law V symm he hZ))
    ((aWordsAct act (lobj X)).comp_mem (liftHostMul₀_actual real ru X hru fix hut law V symm)
      (liftCutCentre_actual real ru X hru fix hut law V symm he hZ))

/-- The inverse square root and the square root of a positive scale multiply to one. -/
theorem rangeClosure_k_mul_k' {s : ℝ} (hs : 0 < s) : RangeClosure.k s * RangeClosure.k' s = 1 := by
  rw [RangeClosure.k, RangeClosure.k', ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne',
    Complex.ofReal_one]

end HostScaled

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The code of the centre at the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "AAct" => Detectors.Alpha.aWordsAct (EActC) (LObj)

without_info_trees
open scoped Notation.HostL

without_info_trees
open scoped Notation.Pos

without_info_trees
open scoped Notation.Cen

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
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-- **The position of the cell acts equally on both sides of the twisted host** (Lemma 15.16). -/
theorem cellHost_comm : lact (Pos) (HostL).obj = ract (Pos) (HostL).obj :=
  Detectors.Alpha.liftHost_lact_eq_ract (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm
    (cellLastPos_natural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw)

/-- **The code of the centre at the cell** (Lemma 15.17): the range passage on the range of the centre projection of
the twisted host cut by the position `e = l p` of the cell, with the product scaled by `√d_B`. -/
noncomputable def cellCentreRange (Cn : Cen) : RangePassage (AW) (HostL).obj :=
  (HostL).centreRange
    (cellLastPos_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).idem
    (cellHost_comm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm)
    Cn.cutCentre_adjoint Cn.dB Cn.dB_pos Cn.lact_column

/-- **The unscaled product of the code of the centre**: `(e ⊗ e) m₀ e`. -/
abbrev cellCentreMul₀ : (HostL).obj ⊗ (HostL).obj ⟶ (HostL).obj :=
  Detectors.Alpha.liftCutMul₀ (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm (Pos)

/-- **The unscaled unit of the code of the centre**: `η₀ p`. -/
abbrev cellCentreUnit₀ : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ (HostL).obj :=
  Detectors.Alpha.liftCutUnit₀ (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm (Pos)

/-- **The scale of the product of the code of the centre**: `√d_B` times the inverse square roots of the scales of the
two vacua. -/
noncomputable def cellCentreA (Cn : Cen) : ℂ :=
  ((Real.sqrt Cn.dB : ℝ) : ℂ) * (RangeClosure.k ((Vac) true).s * RangeClosure.k ((Vac) false).s)

/-- **The scale of the unit of the code of the centre**: `1/√d_B` times the square roots of the scales of the two
vacua. -/
noncomputable def cellCentreB (Cn : Cen) : ℂ :=
  (((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹ * (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s)

/-- The multiplication of the centre range of the cell is `cellCentreA`. -/
theorem cellCentre_mul_eq (Cn : Cen) :
    (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm Cn).mul =
      cellCentreA M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
        symm Cn •
        cellCentreMul₀ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          vacLaw symm :=
  VacuumPassage.centreRange_mul_scaled _ _ _ _ _ _ _
    (Detectors.Alpha.liftHost_mul_eq (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm)

/-- The unit of the centre range of the cell is `cellCentreB`. -/
theorem cellCentre_unit_eq (Cn : Cen) :
    (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm Cn).unit =
      cellCentreB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
        symm Cn •
        cellCentreUnit₀ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          vacLaw symm :=
  VacuumPassage.centreRange_unit_scaled _ _ _ _ _ _ _
    (Detectors.Alpha.liftHost_unit_eq (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm)

/-- The two scales of the code of the centre multiply to one. -/
theorem cellCentre_ab (Cn : Cen) :
    cellCentreA M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm
        Cn *
      cellCentreB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
        symm Cn = 1 := by
  have ht : 0 < ((Vac) true).s := by
    change (0 : ℝ) < (((cellVacScale M d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d true))
  have hf : 0 < ((Vac) false).s := by
    change (0 : ℝ) < (((cellVacScale M d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hf
  have h3 := VacuumPassage.sqrt_scale_ne Cn.dB Cn.dB_pos
  unfold cellCentreA cellCentreB
  calc ((Real.sqrt Cn.dB : ℝ) : ℂ) * (RangeClosure.k ((Vac) true).s * RangeClosure.k ((Vac) false).s) *
        ((((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹ * (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s))
      = (((Real.sqrt Cn.dB : ℝ) : ℂ) * (((Real.sqrt Cn.dB : ℝ) : ℂ))⁻¹) *
          ((RangeClosure.k ((Vac) true).s * RangeClosure.k' ((Vac) true).s) *
            (RangeClosure.k ((Vac) false).s * RangeClosure.k' ((Vac) false).s)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ h3, h1, h2, one_mul, one_mul]

/-- The position of the cell is actual. -/
theorem cellPos_actual : (Pos) ∈ (AAct).actual :=
  cellPosE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

/-- The projection onto the centre of the twisted host is actual (`cellLastCentreN_actual`). -/
theorem cellLoopProj_actual : (HostL).regular.loopProj ∈ (AAct).actual :=
  cellLastCentreN_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    vacLaw symm

/-- **The projection of the code of the centre is actual**: the left action of the position followed by the loop
projection of the twisted host. -/
theorem cellCentreE_actual : ((HostL).cutCentre (Pos)).hom ∈ (EActC).actual :=
  Detectors.Alpha.liftCutCentre_actual (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm
    (cellPos_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellLoopProj_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)

/-- The unscaled product of the code of the centre is actual. -/
theorem cellCentreMul₀_actual :
    (cellCentreMul₀ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm).hom ∈ (EActC).actual :=
  Detectors.Alpha.liftCutMul₀_actual (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm
    (cellPos_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellLoopProj_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)

/-- The unscaled unit of the host is actual on the words with projection letters. -/
theorem cellHostUnit₀_actual :
    (Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac)
      symm).hom ∈ (EActC).actual :=
  Detectors.Alpha.liftHostUnit₀_actual (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm

/-- **The projection of the code of the centre absorbs the left action of the position** (Section 15). -/
theorem cellCentreRange_lact (Cn : Cen) :
    lact (Pos) (HostL).obj ≫ (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      d l₀ hl₀ r₀ hr₀ hw vacLaw symm Cn).e =
      (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        vacLaw symm Cn).e :=
  VacuumPassage.lact_cutCentre (HostL)
    (cellLastPos_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).idem

/-- **The projection of the code of the centre absorbs the right action of the position**: the position acts equally
on both sides of the twisted host (`cellHost_comm`). -/
theorem cellCentreRange_ract (Cn : Cen) :
    ract (Pos) (HostL).obj ≫ (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      d l₀ hl₀ r₀ hr₀ hw vacLaw symm Cn).e =
      (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        vacLaw symm Cn).e :=
  VacuumPassage.ract_cutCentre (HostL)
    (cellLastPos_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).idem
    (cellHost_comm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm)

/-- The projection of the code of the centre is actual. -/
theorem cellCentreRange_e_actual (Cn : Cen) :
    (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm Cn).e.hom ∈ (EActC).actual :=
  cellCentreE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
    symm

/-- **The code of the centre at the cell, read at the copied point pair** (Lemma 15.17): on the
coordinates `Y₀` of the base word of the host, the projection `P₀`, the product `a • m₀` and the unit `b • η₀` read
from the code of the centre cut by the position of the cell, `a = √d_B k_t k_f` and `b = a⁻¹`. -/
noncomputable def cellCentreCode (h_vv : V * Vᴴ = 1) (Cn : Cen) : FrobCode :=
  cellRangeCode M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (cellCentreRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm Cn)
    (cellCentre_mul_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm Cn)
    (cellCentre_unit_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm Cn)
    (cellCentre_ab M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm Cn)
    (Pos)
    (cellPosE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellRead_cellPos_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (cellCentreRange_e_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw vacLaw symm Cn)
    (cellCentreMul₀_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)
    (cellHostUnit₀_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)
    (cellCentreRange_lact M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm Cn)
    (cellCentreRange_ract M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm Cn)
    rfl

end SymPlGH.Evaluation.Odd.Record

/-! ### The code of the centre of the cell of a support pair -/

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (X : RNatCell S C finite)

/-- **The code `Z` of the centre of the cell** (Lemma 15.17): the code of the centre of the twisted host of
the two vacuum lifts, cut by the position of the cell and read at the copied point pair of the last two slots, for the
whole reference and a choice of the components with their range vacua and one block dimension `d_B`. -/
noncomputable def zCode : FrobCode :=
  cellCentreCode X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm X.h_vv (Classical.choice X.nonempty_centres)

end SymPlGH.Evaluation.Odd.Record.RNatCell
