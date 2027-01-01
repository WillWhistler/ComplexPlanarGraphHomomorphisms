module

public import SymPlGH.Paper.Section15PiecesChartSummandPlaceLift
public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalanceLeft
public import SymPlGH.Paper.Section15EqualLabelsPrintedUnit
public import SymPlGH.Paper.Section15Lemma1572BundlePairCrossings
public import SymPlGH.Paper.Section15StepsBundlesCoarseActions
public import SymPlGH.Paper.Section15StepsBundlesCoarseFree
public import SymPlGH.Paper.Section15StepsBundlesCoarseCable
public import SymPlGH.Paper.Section15StepsBundlesThetaNumberings
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable
public import SymPlGH.Paper.Section15StepsLiftsRuleL3Centres
public import SymPlGH.Evaluation.Odd.Codes.CopyRowAction
public import SymPlGH.Evaluation.Odd.Codes.OuterImageLaws
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedMergeNatural

/-!
# The coarse labels act naturally on `𝔄̲` (Lemma 15.72, Step 8; Lemma 15.58 (11c))

The coarse label `e_h` of the sort `b` acts on the bundle `𝔄̲` of the grade-zero algebra by the left action of the
point `γ_k(e_h)` of `𝒪` at the number `k` of the sort (`coarseLabelFun`). By (11c) this is the left multiplication by
`a(γ_k(e_h))`, `a(α) = u^♮(α)` (Lemma 15.58 (vi)); so the action is the regular action of `𝔄̲` read through the map
`a ∘ γ_k` from the coarse code. The points at one number of `𝒪` are orthogonal self-adjoint idempotents adding up to
the unit, and the left action of `𝒪` is a homomorphism; so the action is a dagger action of the COPY code. The map
`a ∘ γ_k` commutes with the passages: the points at one number pass the codes as the label wire does, `u_∅` is a map of
the carriers of the codes and the lifted unit `f̲` intertwines the passages of the codes through the two bundles
(Lemma 15.57); and for a bundle `Z̲`, `R̲_{𝔄,Z} (a ⊗ 1) = (1 ⊗ a) τ_Z` (Lemma 15.58 (vi)), `τ_Z` the passage of the
coarse numbers through `Z̲`, which carries the points at one number as the code of that number passes `Z̲`. With the
naturality of the bundled product (Lemma 15.58), the action is natural for every passage.

* `coarseLabelCols`: the points `γ_k(e_h)` as the columns of a map from the coarse code to `𝒪`;
* `coarseLabelAct_eq_through`: the action is the regular action of `𝔄̲` read through `a ∘ γ_k`;
* `coarseLabelAct_placeAction`, `coarseLabelAct_natural`, `coarseLabelAct_natural_cross`: the three laws;
* `coarseLabelActLaws_holds`: **`CoarseLabelActLaws` for both sorts**.

Paper: Lemma 15.72 (Step 8); Lemma 15.58 (11c); Lemmas 15.57, 15.67; Lemma 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The points at one number pass a carrier by the blocks of the code -/

section Generic

variable {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the slots through a carrier carries the points at a number as the code of the number passes**:
`τ (γ_k ⊗ 1) = (1 ⊗ γ_k) P_{s_k}`. -/
theorem framePassage_mul_slotCols (P : F.Carrier Y) {N : ℕ} (s : Fin N → Bool) (k : Fin N) :
    F.framePassage P s * (slotCols F s k ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ slotCols F s k) * P.pass (s k) := by
  ext ⟨y₁, v⟩ ⟨a, y₃⟩
  have e := congrFun (FrameChain.framePassage_elem_slotPoint F P s y₁ y₃ k a) v
  simp only [Matrix.mulVec, dotProduct, strandBlock, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  have l : (F.framePassage P s * (slotCols F s k ⊗ₖ (1 : Matrix Y Y ℂ))) (y₁, v) (a, y₃) =
      ∑ t, F.framePassage P s (y₁, v) (t, y₃) * slotPoint F s k a t := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single y₃ (fun y _ hy => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hy])
      (by simp)]
    simp [Matrix.kroneckerMap_apply, slotCols]
  have r : (((1 : Matrix Y Y ℂ) ⊗ₖ slotCols F s k) * P.pass (s k)) (y₁, v) (a, y₃) =
      ∑ a', slotPoint F s k a' v * P.pass (s k) (y₁, a') (a, y₃) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y₁
      (fun y _ hy => Finset.sum_eq_zero fun a' _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hy)]) (by simp)]
    simp [Matrix.kroneckerMap_apply, slotCols]
  rw [l, r, e]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [passageBlock]
  ring

/-- Three maps intertwining four operators in a chain intertwine the first and the last. -/
theorem mul_chain3_of {X₁ X₂ X₃ X₄ : Type} [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄]
    {P₁ : Matrix X₁ X₁ ℂ} {P₂ : Matrix X₂ X₂ ℂ} {P₃ : Matrix X₃ X₃ ℂ} {P₄ : Matrix X₄ X₄ ℂ}
    {F₁ : Matrix X₁ X₂ ℂ} {F₂ : Matrix X₂ X₃ ℂ} {F₃ : Matrix X₃ X₄ ℂ}
    (h₁ : P₁ * F₁ = F₁ * P₂) (h₂ : P₂ * F₂ = F₂ * P₃) (h₃ : P₃ * F₃ = F₃ * P₄) :
    P₁ * (F₁ * F₂ * F₃) = F₁ * F₂ * F₃ * P₄ := by
  calc P₁ * (F₁ * F₂ * F₃) = P₁ * F₁ * F₂ * F₃ := by simp only [Matrix.mul_assoc]
    _ = F₁ * (P₂ * F₂) * F₃ := by rw [h₁]; simp only [Matrix.mul_assoc]
    _ = F₁ * F₂ * (P₃ * F₃) := by rw [h₂]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₃]; simp only [Matrix.mul_assoc]

/-- **A passage carried through two intertwiners, inverted**: from `R (A ⊗ 1) = (1 ⊗ A) τ` and
`τ (G ⊗ 1) = (1 ⊗ G) S`, with `R`, `τ`, `S` unitary, `R^* (1 ⊗ A G) = (A G ⊗ 1) S^*`. -/
theorem adj_cross_comp {Y L T X : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L] [Fintype T]
    [DecidableEq T] [Fintype X] [DecidableEq X] (R : Matrix (Y × L) (L × Y) ℂ) (τ : Matrix (Y × T) (T × Y) ℂ)
    (S : Matrix (Y × X) (X × Y) ℂ) (A : Matrix L T ℂ) (G : Matrix T X ℂ)
    (hA : R * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * τ) (hR : Rᴴ * R = 1) (hτ : τ * τᴴ = 1)
    (hτ' : τᴴ * τ = 1) (hG : τ * (G ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ G) * S) (hS : S * Sᴴ = 1) :
    Rᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (A * G)) = ((A * G) ⊗ₖ (1 : Matrix Y Y ℂ)) * Sᴴ := by
  have h1 := adj_of_intertwine R _ _ τ hA hR hτ
  have h2 := adj_of_intertwine τ _ _ S hG hτ' hS
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ (A * G)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * ((1 : Matrix Y Y ℂ) ⊗ₖ G) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : ((A * G) ⊗ₖ (1 : Matrix Y Y ℂ)) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (G ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "aA" => HMul.hMul (zeroAlgFl M xfer roots conj keep positive d hpc)
  (unitBundleLift M xfer roots conj keep positive d hpc)

/-! ### The coarse labels as points of `𝒪` -/

theorem coarseLabelFun_false (a : (shoreFamily M).X false) :
    coarseLabelFun M xfer roots conj keep positive d lxfer hpc false a = slotPoint (shoreFamily M) bundleSort 0 a := by
  funext z
  show (∑ b', bundlePoint (F := shoreFamily M) a b') z = _
  simp only [bundlePoint_eq, Finset.sum_apply, ← Finset.mul_sum]
  have h1 : ∑ b' : (shoreFamily M).X true, slotPoint (shoreFamily M) bundleSort 1 b' z = 1 := by
    simp [slotPoint]
  rw [h1, mul_one]

theorem coarseLabelFun_true (b' : (shoreFamily M).X true) :
    coarseLabelFun M xfer roots conj keep positive d lxfer hpc true b' = slotPoint (shoreFamily M) bundleSort 1 b' := by
  funext z
  show (∑ a, bundlePoint (F := shoreFamily M) a b') z = _
  simp only [bundlePoint_eq, Finset.sum_apply, ← Finset.sum_mul]
  have h0 : ∑ a : (shoreFamily M).X false, slotPoint (shoreFamily M) bundleSort 0 a z = 1 := by
    simp [slotPoint]
  rw [h0, one_mul]

/-- **The points of one number of `𝒪` are orthogonal idempotents.** -/
theorem coarseLabelFun_mul (b : Bool) (h h' : ((Fp).code (Sum.inl b)).H) :
    (shoreFamily M).frameProd bundleSort (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h)
        (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h') =
      if h = h' then coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h else 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [frameProd_bundleSort hM]
  funext z
  cases b
  · simp only [ite_apply, Pi.zero_apply, coarseLabelFun_false, slotPoint]
    split_ifs <;> simp_all
  · simp only [ite_apply, Pi.zero_apply, coarseLabelFun_true, slotPoint]
    split_ifs <;> simp_all

/-- **The points of one number of `𝒪` add up to the unit.** -/
theorem coarseLabelFun_sum (b : Bool) :
    ∑ h : ((Fp).code (Sum.inl b)).H, coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h =
      (shoreFamily M).frameUnit bundleSort := by
  cases b
  · simp only [coarseLabelFun_false]
    funext z
    simp [slotPoint, CodeFamily.frameUnit, Finset.sum_apply]
  · simp only [coarseLabelFun_true]
    funext z
    simp [slotPoint, CodeFamily.frameUnit, Finset.sum_apply]

/-- **The left multiplication by a point of one number of `𝒪` is self-adjoint.** -/
theorem coarseLabelFun_herm (b : Bool) (h : ((Fp).code (Sum.inl b)).H) :
    (leftMulM ((shoreFamily M).frameMul bundleSort) (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h))ᴴ =
      leftMulM ((shoreFamily M).frameMul bundleSort) (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  cases b
  · rw [coarseLabelFun_false]
    exact leftMulM_bundleSort_slotPoint_herm hM 0 h
  · rw [coarseLabelFun_true]
    exact leftMulM_bundleSort_slotPoint_herm hM 1 h

/-- **The coarse labels of the sort `b` as columns**: the map `e_h ↦ γ_k(e_h)` from the coarse code to `𝒪`. -/
def coarseLabelCols (b : Bool) : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).X b) ℂ :=
  Matrix.of fun z h => coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h z

theorem coarseLabelCols_false :
    coarseLabelCols M xfer roots conj keep positive d lxfer hpc false = slotCols (shoreFamily M) bundleSort 0 := by
  ext z h
  simp only [coarseLabelCols, slotCols, Matrix.of_apply, coarseLabelFun_false]

theorem coarseLabelCols_true :
    coarseLabelCols M xfer roots conj keep positive d lxfer hpc true = slotCols (shoreFamily M) bundleSort 1 := by
  ext z h
  simp only [coarseLabelCols, slotCols, Matrix.of_apply, coarseLabelFun_true]

/-- **The coarse labels pass the codes as the label wire does.** -/
theorem coarseLabelCols_hom (b : Bool) :
    Carrier.Hom ((shoreFamily M).lineCarrier b) (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort)
      (coarseLabelCols M xfer roots conj keep positive d lxfer hpc b) := by
  cases b
  · rw [coarseLabelCols_false]
    exact slotCols_hom (shoreFamily M) bundleSort 0
  · rw [coarseLabelCols_true]
    exact slotCols_hom (shoreFamily M) bundleSort 1

/-- **The passage of the coarse numbers through a carrier carries the coarse labels of the sort `b`** as the code `b`
passes the carrier. -/
theorem framePassage_mul_coarseLabelCols {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y)
    (b : Bool) :
    (shoreFamily M).framePassage Pc bundleSort *
        (coarseLabelCols M xfer roots conj keep positive d lxfer hpc b ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ coarseLabelCols M xfer roots conj keep positive d lxfer hpc b) * Pc.pass b := by
  cases b
  · rw [coarseLabelCols_false]
    exact framePassage_mul_slotCols Pc bundleSort 0
  · rw [coarseLabelCols_true]
    exact framePassage_mul_slotCols Pc bundleSort 1

/-! ### The action as the regular action read through `a ∘ γ_k` -/

/-- **The map `a ∘ γ_k` from the coarse code of the sort `b` to `𝔄̲`**: `e_h ↦ a(γ_k(e_h)) = f̲ u_∅ γ_k(e_h)`. -/
def coarseLabelLift (b : Bool) : Matrix (BA).L ((shoreFamily M).X b) ℂ :=
  HMul.hMul (HMul.hMul (zeroAlgFl M xfer roots conj keep positive d hpc) (unitBundleLift M xfer roots conj keep positive d hpc))
    (coarseLabelCols M xfer roots conj keep positive d lxfer hpc b)



set_option maxHeartbeats 1600000 in
/-- **The action of the coarse labels is the regular action of `𝔄̲` read through `a ∘ γ_k`** ((11c)). -/
theorem coarseLabelAct_eq_through (b : Bool) :
    coarseLabelAct M xfer roots conj keep positive d lxfer hpc b =
      actionThrough (K := (Fp).code (Sum.inl b)) (K' := zeroAlgCode M xfer roots conj keep positive d hpc)
        (coarseLabelLift M xfer roots conj keep positive d lxfer hpc b : Matrix (BA).L ((Fp).code (Sum.inl b)).H ℂ)
        (zeroAlgCode M xfer roots conj keep positive d hpc).m := by
  ext y ⟨h, z⟩
  have e := congrFun (congrFun (zeroAlg_bimL_eq M xfer roots conj keep positive d hpc
    (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h)) y) z
  rw [lmulVecM_apply] at e
  refine e.trans ?_
  simp only [actionThrough, Matrix.of_apply, zeroAlgRel, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    coarseLabelCols, coarseLabelLift]

/-! ### The laws -/

set_option maxHeartbeats 1600000 in
/-- **The coarse labels act by a dagger action of the coarse code.** -/
theorem coarseLabelAct_placeAction (b : Bool) :
    ((Fp).code (Sum.inl b)).PlaceAction (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b) := by
  have hK := FrobCodeFamily.sum_code_inl_isCopy (shoreFamily M)
    (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
    (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) b
  have hm : ∀ g h h' : ((Fp).code (Sum.inl b)).H,
      ((Fp).code (Sum.inl b)).m g (h, h') = if h = g ∧ h' = g then 1 else 0 := by
    intro g h h'
    rw [hK.2.1]
    rfl
  have hη : ∀ h : ((Fp).code (Sum.inl b)).H, ((Fp).code (Sum.inl b)).η h () = 1 := by
    intro h
    rw [hK.2.2]
    rfl
  have hcup : ∀ h c : ((Fp).code (Sum.inl b)).H, ((Fp).code (Sum.inl b)).cup h c = if h = c then 1 else 0 :=
    fun h c => FrobCode.cup_of_isCopy hK h c
  have hps : ∀ x : ((Fp).code (Sum.inl b)).H, placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b) x =
      (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b x) :=
    placeSlice_coarseLabelAct M xfer roots conj keep positive d lxfer hpc b
  refine ⟨fun h h' => ?_, ?_, fun h => ?_⟩
  · have hr : ∑ g, ((Fp).code (Sum.inl b)).m g (h, h') •
        placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b) g =
        ∑ g, (if h = g ∧ h' = g then (1 : ℂ) else 0) •
          (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b g) :=
      Finset.sum_congr rfl fun g _ => by rw [hm g h h', hps g]
    refine Eq.trans ?_ hr.symm
    rw [hps h, hps h', ← (BA).base.Λ.bim.l_mul]
    have ep : prodVec ((shoreFamily M).frameMul bundleSort)
        (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h)
        (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h') =
        (shoreFamily M).frameProd bundleSort (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h)
          (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h') := rfl
    rw [ep, coarseLabelFun_mul]
    by_cases hh : h = h'
    · subst hh
      simp
    · rw [ite_eq_right hh, bimod_l_zero]
      symm
      exact Finset.sum_eq_zero fun g _ => by rw [ite_eq_right fun e => hh (e.1.trans e.2.symm), zero_smul]
  · have hr : ∑ h, ((Fp).code (Sum.inl b)).η h () •
        placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b) h =
        ∑ h, (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h) :=
      Finset.sum_congr rfl fun h _ => by rw [hη h, one_smul, hps h]
    refine hr.trans ?_
    rw [← bimod_l_sum, coarseLabelFun_sum, (BA).base.Λ.bim.l_unit]
  · have hr : ∑ c, ((Fp).code (Sum.inl b)).cup h c •
        placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b) c =
        (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h) := by
      rw [Finset.sum_eq_single h (fun c _ hc => by rw [hcup, ite_eq_right (Ne.symm hc), zero_smul])
        (fun hn => absurd (Finset.mem_univ h) hn), hcup, ite_eq_left rfl, one_smul, hps]
    refine Eq.trans ?_ hr.symm
    refine (congrArg Matrix.conjTranspose (hps h)).trans ?_
    exact (BA).base.Λ.bim.l_adj _ _ (coarseLabelFun_herm M xfer roots conj keep positive d lxfer hpc b h)

set_option maxHeartbeats 1600000 in
/-- **`a ∘ γ_k` intertwines the passages of the coarse codes** through the code of `b` and through `𝔄̲`. -/
theorem coarseLabelLift_codePass (u b : Bool) (a c : (shoreFamily M).X u) :
    HMul.hMul (passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d (BA)).pass u) a c)
        (coarseLabelLift M xfer roots conj keep positive d lxfer hpc b) =
      HMul.hMul (coarseLabelLift M xfer roots conj keep positive d lxfer hpc b)
        (passageBlock ((shoreFamily M).cross u b) a c) := by
  have h1 := codeCarrier_pass_natural M xfer roots conj keep positive d (B := U0) (B₁ := BA)
    (zeroAlgBundle_unit_F0 M xfer roots conj keep positive d hpc) (zeroAlgFl M xfer roots conj keep positive d hpc)
    (zeroAlgFl_spec M xfer roots conj keep positive d hpc) u a c
  have h2 := unitLift_hom M xfer roots conj keep positive d hpc lxfer u a c
  have h3 := coarseLabelCols_hom M xfer roots conj keep positive d lxfer hpc b u a c
  have h := mul_chain3_of h1 h2 h3
  exact h

set_option maxHeartbeats 1600000 in
/-- **`a ∘ γ_k` carries the passage of a bundle through the code of `b` to its passage through `𝔄̲`**:
`R̲_{Z,𝔄} (1 ⊗ a γ_k) = (a γ_k ⊗ 1) P_b(Z̲)^*` (Lemma 15.58 (vi)). -/
theorem coarseLabelLift_cross
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (b : Bool) :
    bundleCross M xfer roots conj keep positive d Z (BA) *
        ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ coarseLabelLift M xfer roots conj keep positive d lxfer hpc b) =
      (coarseLabelLift M xfer roots conj keep positive d lxfer hpc b ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) *
        ((bundleCodeCarrier M xfer roots conj keep positive d Z).pass b)ᴴ := by
  set Pz := bundleCodeCarrier M xfer roots conj keep positive d Z with hPz
  have hA : bundleCross M xfer roots conj keep positive d (BA) Z * (aA ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ aA) * bundleTauPair M xfer roots conj keep positive d Z := by
    refine matrix_ext_prodVec fun α y => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prod, Matrix.one_mulVec]
    exact bundleUnitMap_cross M xfer roots conj keep positive d hpc lxfer (BA) Z
      (zeroAlgBundle_unit_F0 M xfer roots conj keep positive d hpc) (zeroAlgFl M xfer roots conj keep positive d hpc)
      (zeroAlgFl_spec M xfer roots conj keep positive d hpc) α y
  have hτ : bundleTauPair M xfer roots conj keep positive d Z = (shoreFamily M).framePassage Pz bundleSort :=
    longTau_eq_framePassage M xfer roots conj keep positive d bundleSort hpc Z.X Z.i Z.hi Z.hii (Pt := 1) bundleSort
  have hU := Corner.bundleCross_unitary M xfer roots conj keep positive d (BA) Z lxfer
  rw [hτ] at hA
  have hGc := framePassage_mul_coarseLabelCols M xfer roots conj keep positive d lxfer hpc Pz b
  rw [Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z (BA) lxfer]
  exact adj_cross_comp _ _ _ _ _ hA hU.1 (framePassage_mul_adj Pz) (framePassage_adj_mul Pz) hGc (Pz.unitary b).2

set_option maxHeartbeats 1600000 in
/-- **The coarse labels act naturally on `𝔄̲` for the passage of every code of the family**, with line the passage of
that code through the coarse code. -/
theorem coarseLabelAct_natural (b : Bool) (t : Bool ⊕ PartCIndex) :
    PassReaderNatural
      ((bundleObjectCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (BA)).pass t)
      ((Fp).T t (Sum.inl b)) (placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b)) := by
  rw [coarseLabelAct_eq_through]
  refine passReaderNatural_through
    (passReaderNatural_of_tensorHom (bundleJointCarrier_productMap_hom M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) (BA)
      (zeroAlgU_spec M xfer roots conj keep positive d hpc) (zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc)
      (zeroAlgMl_spec M xfer roots conj keep positive d hpc)) t) ?_
  rcases t with u | j
  · intro a c
    exact coarseLabelLift_codePass M xfer roots conj keep positive d lxfer hpc u b a c
  · intro a c
    exact passageBlock_natural_of
      (coarseLabelLift_cross M xfer roots conj keep positive d lxfer hpc
        ((partCFamily M xfer roots conj keep positive d hpc) j).B b) a c

set_option maxHeartbeats 1600000 in
/-- **The coarse labels act naturally on `𝔄̲` for the passage of every lift through `𝔄̲`**, with line the inverse
passage of the coarse code through the lift. -/
theorem coarseLabelAct_natural_cross (b : Bool) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    PassReaderNatural (bundleCross M xfer roots conj keep positive d Z (BA))
      ((bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z).pass (Sum.inl b))ᴴ
      (placeSlice (coarseLabelAct M xfer roots conj keep positive d lxfer hpc b)) := by
  rw [coarseLabelAct_eq_through]
  have hN : PassReaderNatural (bundleCross M xfer roots conj keep positive d Z (BA))
      (bundleCross M xfer roots conj keep positive d Z (BA))
      (placeSlice (zeroAlgCode M xfer roots conj keep positive d hpc).m) := by
    have k := passReaderNatural_of_onePassHom (C := bundleCross M xfer roots conj keep positive d Z (BA))
      (Lz := bundleCross M xfer roots conj keep positive d Z (BA)) (N := (zeroAlgCode M xfer roots conj keep positive d hpc).m)
      (bundleCross_productMap_onePass M xfer roots conj keep positive d lxfer Z (BA)
        (zeroAlgU_spec M xfer roots conj keep positive d hpc) (zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc)
        (zeroAlgMl_spec M xfer roots conj keep positive d hpc))
    have e : placeSlice (zeroAlgCode M xfer roots conj keep positive d hpc).m =
        fun x => Matrix.of fun y' y => (zeroAlgCode M xfer roots conj keep positive d hpc).m y' (x, y) := by
      funext x
      ext y' y
      rfl
    rw [e]
    exact k
  exact passReaderNatural_through hN
    (passageBlock_natural_of (coarseLabelLift_cross M xfer roots conj keep positive d lxfer hpc Z b))

/-- **`CoarseLabelActLaws`** (Lemma 15.72, Step 8; (11c)): the coarse labels of either sort act on `𝔄̲` by a natural
dagger action. -/
theorem coarseLabelActLaws_holds (b : Bool) : CoarseLabelActLaws M xfer roots conj keep positive d lxfer hpc b :=
  ⟨coarseLabelAct_placeAction M xfer roots conj keep positive d lxfer hpc b,
    coarseLabelAct_natural M xfer roots conj keep positive d lxfer hpc b,
    coarseLabelAct_natural_cross M xfer roots conj keep positive d lxfer hpc b⟩

end SymPlGH.Paper.Section15Steps
