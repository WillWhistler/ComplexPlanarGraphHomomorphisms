module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundle
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacNativeCross
public import SymPlGH.Evaluation.Odd.Fine.TwistCompress
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostColumn

/-!
# The twisted vacuum of the cell inside the host `P_t ⊗_τ P_f` (Lemmas 15.17 and 15.16)

Lemma 15.17 (the vacuum `A_0 ⊗_τ D_0` of the host `C = P_t ⊗_τ P_f`), Lemma 15.16 (the passage of the
host through itself), Lemma 15.17 (the projection `Λ` onto the crossed commutant, made of the
separability tensor, the two actions and the passage), Lemma 15.17 (`Λ_0 = Z`).

The twisted vacuum of the cell (`cellLastHostN`) lives on the word `U` of the two vacuum letters; the host of the
comparison code (`cellJHost`) lives on the word `P_t P_f` of the two probes. At the cell of the last pair of slots:

* `cellProbeWord`, `cellHostIncl`: the word of the two probes, read as the host `Q ⊗ P`, and **the inclusion
  `ι = ι_t ⊗ ι_f : U → P_t P_f` of the vacuum letters**, an isometry with range projection the vacuum `e = E_t ⊗ E_f`
  of the host (`cellHostIncl_iso`, `cellHostIncl_proj`);
* `cellNativeTwist_hom`: the native twist of the two vacua is the joint crossing compressed by the inclusions;
* `cellHostMul₀_hom`, `cellHostMul_hom`, `cellHostUnit_hom`: **the product and the unit of the twisted vacuum are the
  product and the unit of the host compressed to the vacuum**, up to the scales `k_t k_f`, `k'_t k'_f`;
* `cellHostIncl_vacPass`: **the inclusion carries the self-passage of the twisted vacuum to the passage of the vacuum
  through the host** (`cellJVacPass`);
* `cellHostMul_closed`: the product of the host keeps the vacuum;
* `cellLambda_incl`, `cellLambda_lift`: **the projection `Λ` onto the crossed commutant of the host restricts along `ι`
  to the projection onto the centre of the twisted vacuum**: `ι Λ = Λ_U ι` and `ι Λ ι^* = Λ_U`;
* `cellCentreLift_e_lambda`, `cellCentreLift_e_vac`: the centre projection `Z` of the twisted vacuum is fixed by `Λ`
  restricted to `U` (Lemma 15.17, `Λ_0 = Z`) and by the vacuum of the host restricted to `U` (`Z ⊂ B`).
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
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The unscaled product of the host, read in the opened category**, for any reading `τ₀` of the native twist:
the middle exchange through `τ₀` followed by the compressed products of the two probes. -/
theorem liftHostMul₀_hom_of {τ₀ : (X false).range ⊗ (X true).range ⟶ (X true).range ⊗ (X false).range}
    (h : (liftVacPassages real ru X hru fix hut law V).nativeTwist.hom = τ₀) :
    (liftHostMul₀ real ru X hru fix hut law V symm).hom =
      SymPlGH.Evaluation.Odd.Fine.twist (X true).range (X false).range τ₀ ≫
        ((((V true).ι ⊗ₘ (V true).ι) ≫ (S (side true)).probe.mul ≫ d.adjoint (V true).ι) ⊗ₘ
          (((V false).ι ⊗ₘ (V false).ι) ≫ (S (side false)).probe.mul ≫ d.adjoint (V false).ι)) := by
  subst h
  rfl

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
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
open scoped RNatCell.Notation.BraidedN

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped Notation.CentreN

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped RNatCell.Notation.VacE

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped RNatCell.Notation.Vp

without_info_trees
open scoped RNatCell.Notation.Lam

without_info_trees
open scoped Notation.Mul₀

without_info_trees
open scoped Notation.Unit₀

without_info_trees
open scoped Notation.PW_cellHost

without_info_trees
open scoped Notation.ιU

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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-! ### The inclusion of the vacuum letters into the probes -/

/-- **The word of the two probes** `P_t P_f`, read as the host `Q ⊗ P`. -/
abbrev cellProbeWord : Detectors.Alpha.AWords (LObj) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))

/-- **The inclusion of the vacuum letters into the probes**, `ι_t ⊗ ι_f`, a map of words. -/
abbrev cellHostIncl : (HostN).obj ⟶ (PW) :=
  InducedCategory.homMk (Incl)

/-- The inclusion of the vacuum letters into the host is an isometry. -/
theorem cellVacIncl_iso : (Incl) ≫ (EDagC).adjoint (Incl) = 𝟙 _ := by
  have h := Fine.tensorIncl_iso (EDagC)
    (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
    (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
  exact h

/-- The range projection of the inclusion of the vacuum letters is the vacuum of the host. -/
theorem cellJVacIncl_proj : (EDagC).adjoint (Incl) ≫ (Incl) = (Ev) := by
  have h := Fine.tensorIncl_proj (EDagC) ((IncC) true) ((IncC) false)
  exact h.trans (congrArg₂ (· ⊗ₘ ·) (cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots d l₀ hl₀ r₀ hr₀ hw true)
    (cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false))

/-- **The inclusion of the vacuum letters is an isometry of words.** -/
theorem cellHostIncl_iso : (ιU) ≫ (AW).adjoint (ιU) = 𝟙 _ :=
  InducedCategory.hom_ext (cellVacIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
      l₀ hl₀ r₀ hr₀ hw)

/-- **The range projection of the inclusion of the vacuum letters is the vacuum of the host.** -/
theorem cellHostIncl_proj : ((AW).adjoint (ιU) ≫ (ιU)).hom = (Ev) :=
  cellJVacIncl_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-! ### The product and the unit -/

/-- The inclusion of a vacuum letter is fixed by the vacuum. -/
theorem cellLastι_fix (x : Bool) : (IncC) x ≫ (EDagC).adjoint ((IncC) x) ≫ (IncC) x = (IncC) x := by
  rw [← Category.assoc, cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw x, Category.id_comp]

/-- **The joint crossing keeps the vacuum of the host on the vacuum letters** (Section 15). -/
theorem cellCross_vac :
    ((IncC) false ⊗ₘ (IncC) true) ≫ (CrossE) ≫
        (((EDagC).adjoint ((IncC) true) ≫ (IncC) true) ⊗ₘ ((EDagC).adjoint ((IncC) false) ≫ (IncC) false)) =
      ((IncC) false ⊗ₘ (IncC) true) ≫ (CrossE) :=
  Fine.cross_keep ((IncC) true) ((IncC) false) _ _ (CrossE)
    (cellVacJoint_ruleL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
        hpe hVz)
    (cellVacJoint_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
        hpe hVz)
    (cellLastι_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
        (cellLastι_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)

include h_vv lxfer in
/-- **The native twist of the two vacua is the joint crossing compressed to the vacuum letters** (Section 15). -/
theorem cellNativeTwist_hom :
    ((Detectors.Alpha.liftVacPassages (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw
      (Vac)).nativeTwist).hom =
      ((IncC) false ⊗ₘ (IncC) true) ≫ (CrossE) ≫ ((EDagC).adjoint ((IncC) true) ⊗ₘ (EDagC).adjoint ((IncC) false)) :=
  cellVacLiftCross_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz

set_option maxHeartbeats 2000000 in
include h_vv lxfer in
/-- **The unscaled product of the twisted vacuum is the product of the host compressed to the vacuum**
(Lemma 15.17). -/
theorem cellHostMul₀_hom : (Mul₀).hom = ((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ (EDagC).adjoint (Incl) := by
  have h := Fine.twistedMul_incl' (EDagC) ((IncC) true) ((IncC) false) (CrossE) (ExtC).Q.mul (ExtC).P.mul
    (cellCross_vac M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz)
  have nt := cellNativeTwist_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw vacLaw h_vv lxfer hVe hpe hVz
  have e1 := Detectors.Alpha.liftHostMul₀_hom_of (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm nt
  exact e1.trans h.symm

include h_vv lxfer in
/-- **The product of the twisted vacuum is the product of the host compressed to the vacuum**, scaled by `k_t k_f`
(`cellJk`). -/
theorem cellHostMul_hom :
    (HostN).mul.hom = cellJk M d • (((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ (EDagC).adjoint (Incl)) := by
  have h := congrArg InducedCategory.Hom.hom
    (cellHost_mul_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
        symm)
  have h0 := cellHostMul₀_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw vacLaw symm h_vv lxfer hVe hpe hVz
  exact h.trans (congrArg (fun z => cellJk M d • z) h0)

/-- **The unscaled unit of the twisted vacuum is the unit of the host compressed to the vacuum.** -/
theorem cellHostUnit₀_hom : (Unit₀).hom = (etaC) ≫ (EDagC).adjoint (Incl) := by
  have h := Fine.twistedUnit_incl (EDagC) ((IncC) true) ((IncC) false) (ExtC).Q.unit (ExtC).P.unit
  exact h.symm

/-- The scale of the units of the vacua: the product `k'_t k'_f`. -/
abbrev cellJk' : ℂ :=
  RangeClosure.k' ((cellVacScale M d true : ℝ)⁻¹) * RangeClosure.k' ((cellVacScale M d false : ℝ)⁻¹)

/-- **The unit of the twisted vacuum is the unit of the host compressed to the vacuum**, scaled by `k'_t k'_f`. -/
theorem cellHostUnit_hom : (HostN).unit.hom = cellJk' M d • ((etaC) ≫ (EDagC).adjoint (Incl)) := by
  have h := congrArg InducedCategory.Hom.hom
    (Detectors.Alpha.liftHost_unit_eq (D := ExtC) (S := (ExtC).side) (side := id)
      (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
      (Hut) vacLaw (Vac) symm)
  have h0 := cellHostUnit₀_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw vacLaw symm
  exact h.trans (congrArg (fun z => cellJk' M d • z) h0)

/-- The scales of the product and of the unit of the vacua multiply to one. -/
theorem cellJkVac_mul : cellJk M d * cellJk' M d = 1 := by
  have ht : (0 : ℝ) < (cellVacScale M d true : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d true))
  have hf : (0 : ℝ) < (cellVacScale M d false : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hf
  unfold cellJk cellJk'
  linear_combination (RangeClosure.k ((cellVacScale M d false : ℝ)⁻¹) *
    RangeClosure.k' ((cellVacScale M d false : ℝ)⁻¹)) * h1 + h2

/-- The scale of the product of the vacua is real. -/
alias cellJkVac_conj := SymPlGH.Evaluation.Odd.Record.cellJk_conj

/-! ### The self-passage -/

set_option maxHeartbeats 2000000 in
include h_vv lxfer in
/-- **The inclusion of the vacuum letters carries the self-passage of the twisted vacuum to the passage of the vacuum
through the host** (Lemmas 15.16 and 15.17). -/
theorem cellHostIncl_vacPass :
    ((Incl) ⊗ₘ (Incl)) ≫ (Vp) = (HostN).self.map.hom ≫ ((Incl) ⊗ₘ (Incl)) := by
  have nat : ∀ p : Bool, (Detectors.Alpha.liftStrand (D := ExtC) (S := (ExtC).side) (side := id)
      (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
      (Hut) vacLaw p).Natural (((Vac) true).ιW ⊗ₘ ((Vac) false).ιW) := fun p =>
    DetectorPassage.natural_tensorHom
      (((Vac) true).ιW_natural (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract)
        (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw p)
      (((Vac) false).ιW_natural (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract)
        (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw p)
  have hN := DetectorPassage.cable_natural (nat true) (nat false)
  have hpas := congrArg InducedCategory.Hom.hom hN
  simp only [InducedCategory.comp_hom, Detectors.Alpha.AWords.whiskerLeft_hom,
    Detectors.Alpha.AWords.whiskerRight_hom, Detectors.Alpha.AWords.tensorHom_hom] at hpas
  have hs := congrArg InducedCategory.Hom.hom (cellLastHostN_self_map M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm)
  have hc := Fine.incl_conj_passage (Incl) ((EDagC).adjoint (Incl)) (cellVacIncl_iso M xfer O hV hp pDL pAR pL1 pLv
      pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) _ _ hpas
  rw [hs]
  exact hc

/-! ### The projection onto the crossed commutant restricted to the vacuum -/

set_option maxHeartbeats 2000000 in
/-- The product of the host keeps the vacuum on the vacuum letters. -/
theorem cellHostMul_closed :
    ((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ (EDagC).adjoint (Incl) ≫ (Incl) = ((Incl) ⊗ₘ (Incl)) ≫ (muC) := by
  have hcl : ∀ x : Bool, ((IncC) x ⊗ₘ (IncC) x) ≫ ((ExtC).side x).probe.mul ≫
      ((EDagC).adjoint ((IncC) x) ≫ (IncC) x) = ((IncC) x ⊗ₘ (IncC) x) ≫ ((ExtC).side x).probe.mul := fun x => by
    have hc : (((VacE) x ⊗ₘ 𝟙 _) ≫ ((ExtC).side x).probe.mul ≫ (VacE) x) =
        ((VacE) x ⊗ₘ (VacE) x) ≫ ((ExtC).side x).probe.mul :=
      congrArg InducedCategory.Hom.hom ((Vac) x).closure.closed
    have pr := cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw x
    have hi : (IncC) x ≫ (VacE) x = (IncC) x :=
      (congrArg (fun z => (IncC) x ≫ z) pr).symm.trans (cellLastι_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
          positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)
    exact (congrArg (fun z => ((IncC) x ⊗ₘ (IncC) x) ≫ ((ExtC).side x).probe.mul ≫ z) pr).trans
      (Fine.incl_mul_closed ((IncC) x) _ _ hi hc)
  have h := Fine.twistedMul_incl_closed ((IncC) true) ((IncC) false) ((EDagC).adjoint ((IncC) true))
    ((EDagC).adjoint ((IncC) false)) (CrossE) (ExtC).Q.mul (ExtC).P.mul
    (cellCross_vac M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz) (hcl true) (hcl false)
  have hpr := Fine.tensorIncl_proj (EDagC) ((IncC) true) ((IncC) false)
  have h' : ((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ ((((EDagC).adjoint ((IncC) true) ≫ (IncC) true)) ⊗ₘ
      ((EDagC).adjoint ((IncC) false) ≫ (IncC) false)) = ((Incl) ⊗ₘ (Incl)) ≫ (muC) := h
  exact (congrArg (fun z => ((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ z) hpr).trans h'

set_option maxHeartbeats 2000000 in
include h_vv lxfer in
/-- **The projection `Λ` onto the crossed commutant of the host restricts along the inclusion of the vacuum letters to
the projection onto the centre of the twisted vacuum** (Lemma 15.17): `ι Λ = Λ_U ι`. -/
theorem cellLambda_incl : (Incl) ≫ (Lam) = (CentreN).hom ≫ (Incl) := by
  have hC : (CentreN).hom = SymPlGH.Evaluation.Symmetric.sepMorW (EDagC) (HostN).mul.hom (HostN).unit.hom
      (HostN).self.map.hom :=
    congrArg InducedCategory.Hom.hom (cellLastCentreN_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm)
  have hsc : cellJk' M d * (starRingEnd ℂ) (cellJk M d) * cellJk M d * cellJk M d = cellJk M d * cellJk M d := by
    rw [cellJkVac_conj]
    have h1 := cellJkVac_mul M d
    linear_combination (cellJk M d * cellJk M d) * h1
  have hcl := (congrArg (fun z => ((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ z) (cellJVacIncl_proj M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).symm).trans
    (cellHostMul_closed M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
        hpe hVz)
  have g := Fine.lambdaShape_incl_scaled (EDagC) (Incl) (cellVacIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (Ev) (cellJVacIncl_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1
      pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (etaC) (muC) (Vp) (HostN).self.map.hom (cellHostIncl_vacPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm h_vv lxfer) hcl
    (cellJk M d * cellJk M d) (cellJk M d) (cellJk' M d) (HostN).mul.hom (HostN).unit.hom
    (cellHostMul_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
        symm h_vv lxfer hVe hpe hVz) (cellHostUnit_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm) hsc
  exact g.trans (congrArg (fun z => z ≫ (Incl)) hC.symm)

end SymPlGH.Evaluation.Odd.Record
