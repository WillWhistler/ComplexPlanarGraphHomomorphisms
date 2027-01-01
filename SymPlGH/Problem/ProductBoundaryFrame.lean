module

public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead
public import SymPlGH.Problem.SplitGraphBoundaryFrame
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.OrientedBinaryFrame
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.TypedBoundaryPadding
public import SymPlGH.Problem.Actual.ActualBinaryLabelInsertion
public import SymPlGH.Problem.Actual.ActualTwinIndicators
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# Finite ordered type for moment products

A product boundary is read from an actual native graph using
one of finitely many diagonal boundary gauges. The native
graphs use only the two actual twin tests, structural equality
and the oriented interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH PlanarHom.MultiGraph SymPlGH.OrderedVertexPathRefinement
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d n : ℕ} (D : TwinPhaseCompletionData F l r c d)
    (word : Fin n → Bool)

/-- The native palette of the split: the identity, the native oriented tables and the two native
    twin indicators. -/
abbrev splitNativePalette : Set (Matrix (Fin (l+r)) (Fin (l+r)) F.K) :=
  insert 1 (Set.range D.nativeOrientedTable ∪ {D.leftNativeTwinIndicator,D.rightNativeTwinIndicator})

/-- The physical class map is surjective. -/
theorem physicalClass_surjective (reduced : D.HasReducedCore) :
    Function.Surjective D.physicalClass := by
  rintro (i | j)
  · obtain ⟨a,ha⟩ := reduced.leftSurjective i
    exact ⟨finSumFinEquiv (.inl a),by simp [phasedBlockClass,ha]⟩
  · obtain ⟨b,hb⟩ := reduced.rightSurjective j
    exact ⟨finSumFinEquiv (.inr b),by simp [phasedBlockClass,hb]⟩

/-- The linear read of a boundary tensor through the colour pick: zero off the shore word, and
    otherwise the tensor at the picked colours divided by the product of the physical phases raised
    to the degrees. -/
def splitBoundaryRead (pick : Fin c ⊕ Fin d → Fin (l+r)) (degree : Fin n → Fin D.period) :
    ((Fin n → Fin (l+r)) → F.K) →ₗ[F.K] ((Fin n → Fin c ⊕ Fin d) → F.K) where
  toFun tensor pins :=
    if ∀ i, shoreSide (pins i) = word i then
      (∏ i, D.numberedPhysicalPhase (pick (pins i)) ^ (degree i).val)⁻¹ * tensor (pick ∘ pins)
    else 0
  map_add' a b := by
    funext pins
    by_cases fits : ∀ i, shoreSide (pins i) = word i <;> simp [fits,mul_add]
  map_smul' x a := by
    funext pins
    by_cases fits : ∀ i, shoreSide (pins i) = word i <;> simp [fits,mul_left_comm]

namespace OrderedMomentSplit

variable {D word} {H : D.MomentBoundary (word := word)} (S : D.OrderedMomentSplit H)

/-- The native edge labels of the split graph: oriented tables on the core edges and twin tests on
    the block edges. -/
def nativeLabels : Edge S.trimming S.ordering → Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  S.blocks.labels S.trimming (fun _ => D.nativeOrientedTable 0)
    (fun v => D.nativeTwinTest (orderedGraphShore H.input.graph H.ports (.inr v)))

/-- The boundary value of the split graph with its native labels. -/
def nativeBoundary : (Fin n → Fin (l+r)) → F.K :=
  boundaryGraphValue (reindexOrderedPorts (graph S.trimming S.ordering) (boundary S.ordering))
    S.nativeLabels (fun _ => 1)

set_option maxHeartbeats 450000 in
/-- The native boundary is an ordered boundary graph value of the split palette. -/
theorem nativeBoundary_mem : S.nativeBoundary ∈ orderedBoundaryGraphValues D.splitNativePalette n := by
  refine ⟨_,_,inferInstance,inferInstance,_,⟨S.drawing⟩,S.nativeLabels,?_,rfl⟩
  apply S.blocks.labels_mem S.trimming D.splitNativePalette
    (fun _ => D.nativeOrientedTable 0)
    (fun v => D.nativeTwinTest (orderedGraphShore H.input.graph H.ports (.inr v)))
  · intro e
    exact Set.mem_insert_of_mem _ (Or.inl ⟨0,rfl⟩)
  · intro v
    apply Set.mem_insert_of_mem
    apply Or.inr
    unfold nativeTwinTest
    split <;> simp
  · unfold splitNativePalette
    apply Set.mem_insert_iff.mpr
    left
    ext i j
    by_cases same : i = j <;> simp [Matrix.one_apply,same]

/-- The degrees of the exposed ports modulo the period. -/
def exposedDegrees : Fin n → Fin D.period :=
  fun i => ⟨S.blocks.coreGraph.selectedDegree Finset.univ (.inl i) % D.period,
    Nat.mod_lt _ D.period_pos⟩

private theorem phasePower_mod (x : Fin (l+r)) (degree : ℕ) :
    D.numberedPhysicalPhase x ^ degree = D.numberedPhysicalPhase x ^ (degree % D.period) := by
  nth_rewrite 1 [← Nat.mod_add_div degree D.period]
  rw [pow_add,pow_mul,D.numberedPhysicalPhase_pow_period,one_pow,mul_one]

set_option maxHeartbeats 650000 in
/-- Removing the full exposed phase recovers the class tensor with
the known zeroth-moment factors. -/
theorem nativeBoundary_read (Z : D.UniformZerothMoments) (bare : H.UnmarkedTerminals)
    (pick : Fin c ⊕ Fin d → Fin (l+r)) (chosen : ∀ x, D.physicalClass (pick x) = x) :
    D.splitBoundaryRead word pick S.exposedDegrees S.nativeBoundary =
      @SMul.smul F.K ((Fin n → Fin c ⊕ Fin d) → F.K) inferInstance (scalar (H := H) Z) H.tensor := by
  funext pins
  by_cases fits : ∀ i, shoreSide (pins i) = word i
  · have picked : D.physicalClass ∘ (pick ∘ pins) = pins :=
      funext fun i => chosen (pins i)
    let gauge := ∏ i, D.numberedPhysicalPhase (pick (pins i)) ^ (S.exposedDegrees i).val
    have nonzero : gauge ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (D.physicalPhase_ne_zero _))
    change (if _ then gauge⁻¹ * S.nativeBoundary (pick ∘ pins) else 0) =
      scalar (H := H) Z * (show F.K from H.tensor pins)
    rw [ite_eq_left fits]
    have literal := D.pinnedNativeSplit_eq_productMoments S.trimming S.blocks
      (orderedGraphShore H.input.graph H.ports)
      (orderedGraphShore_source H.input.graph H.ports)
      (orderedGraphShore_target H.input.graph H.ports)
      (fun v => Nat.succ_pos _) (pick ∘ pins)
    have ordered := pinnedPlaneGraphValue_eq_orderedBoundaryValue (graph S.trimming S.ordering)
      S.nativeLabels (boundary S.ordering) (pick ∘ pins)
    have read : S.nativeBoundary (pick ∘ pins) =
        (∏ i : Fin n, D.numberedPhysicalPhase ((pick ∘ pins) i) ^
          S.blocks.coreGraph.selectedDegree Finset.univ (.inl i)) *
        ∑ f : PrivateSites H → Fin c ⊕ Fin d,
          let a := Sum.elim (D.physicalClass ∘ (pick ∘ pins)) f
          (∏ e, D.forwardClassBlock (a ((splitHost H).src e)) (a ((splitHost H).dst e))) *
            ∏ v, ∏ i, D.physicalClassMoment (f v) (S.size v i) := by
      refine Eq.trans ?_ (ordered.symm.trans (Eq.trans ?_ (literal.trans ?_)))
      · simp only [nativeBoundary,boundaryGraphValue,Finset.prod_const_one,one_mul]
        refine Finset.sum_congr (Finset.ext fun a => by simp only [Finset.mem_univ]) ?_
        intro f _
        exact Finset.prod_congr (Finset.ext fun e => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
      · simp only [nativeLabels,pinnedPlaneGraphValue]
        exact Finset.sum_congr (Finset.ext fun a => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
      · congr 1
        exact Finset.sum_congr (Finset.ext fun a => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
    have phases :
        (∏ i : Fin n, D.numberedPhysicalPhase ((pick ∘ pins) i) ^
          S.blocks.coreGraph.selectedDegree Finset.univ (.inl i)) = gauge := by
      apply Finset.prod_congr rfl
      intro i _
      exact phasePower_mod (D := D) _ _
    rw [picked,phases] at read
    rw [read,S.classSum_eq_weightedRead pins fits,S.weightedRead_eq_tensor Z bare,
      ← mul_assoc,inv_mul_cancel₀ nonzero,one_mul]
  · change (if ∀ i, shoreSide (pins i) = word i then _ else (0 : F.K)) =
      scalar (H := H) Z * (show F.K from H.tensor pins)
    simp only [ite_eq_right fits,ResidueBoundaryGadget.tensor]
    exact (mul_zero (scalar (H := H) Z)).symm

end OrderedMomentSplit

set_option maxHeartbeats 950000 in
/-- A finite physical split frame at the same arity gives finite
ordered unmarked rays for the completed product language. -/
theorem finite_unmarkedCompletedProductRays_of_nativeFrame
    (reduced : D.HasReducedCore)
    (Z : D.UniformZerothMoments)
    (couponPositive : 0 < D.couponExponent) (periodic : ∀ i j, D.core i j ^ D.couponExponent = 1)
    (finite : (projectiveRay F.K '' orderedBoundaryGraphValues D.splitNativePalette n).Finite) :
    (ResidueBoundaryGadget.unmarkedRays D.completedPalette word).Finite := by
  choose pick chosen using D.physicalClass_surjective reduced
  rw [← D.phaseLoosened_fullMomentPalette_eq]
  unfold ResidueBoundaryGadget.unmarkedRays
  apply finite_projectiveRay_of_linear_cover (orderedBoundaryGraphValues D.splitNativePalette n) _
    (D.splitBoundaryRead word pick) finite
  rintro f ⟨G,bare,live,rfl⟩
  obtain ⟨H,scale,left,right,reaches,ports,leftMarks,rightMarks,value⟩ :=
    ResidueBoundaryGadget.exists_strong_tensor_reachingBoundary_with_markRows
      D.fullMomentPalette D.couponExponent G periodic
  have unmarked : H.UnmarkedTerminals := by
    constructor
    · intro v atPort
      rw [leftMarks]
      apply bare.1
      obtain ⟨i,read⟩ := atPort
      exact ⟨i,(ports i).symm.trans (congrArg (Sum.map left right) read)⟩
    · intro v atPort
      rw [rightMarks]
      apply bare.2
      obtain ⟨i,read⟩ := atPort
      exact ⟨i,(ports i).symm.trans (congrArg (Sum.map left right) read)⟩
  obtain ⟨H',same,unmarked',⟨S⟩⟩ := D.exists_orderedMomentSplit_after_padding H reaches couponPositive periodic
  have scaleLive : scale ≠ 0 := by
    intro zero
    apply live
    rw [value,zero,zero_smul]
  refine ⟨S.exposedDegrees,S.nativeBoundary,S.nativeBoundary_mem,?_⟩
  let output : (Fin n → Fin c ⊕ Fin d) → F.K := H'.tensor
  let original : (Fin n → Fin c ⊕ Fin d) → F.K := G.tensor
  let coeff : F.K := scale
  have scaled : original = coeff • output :=
    value.trans (congrArg (fun z : (Fin n → Fin c ⊕ Fin d) → F.K => coeff • z) same.symm)
  change projectiveRay F.K original = _
  rw [scaled,projectiveRay_smul_nonzero F.K coeff (show coeff ≠ 0 from scaleLive)]
  have reading := S.nativeBoundary_read Z (unmarked' unmarked) pick chosen
  change _ = OrderedMomentSplit.scalar (H := H') Z • output at reading
  rw [reading,projectiveRay_smul_nonzero F.K _
    (OrderedMomentSplit.scalar_ne_zero (H := H') Z)]

variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
