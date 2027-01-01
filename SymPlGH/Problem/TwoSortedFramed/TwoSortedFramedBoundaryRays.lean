module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryWordShift

/-!
# Finite rays of the graded and framed open languages

The terminal gauge ranges over finitely many exponent patterns at
each ordered typed word. The same graph realizes the forward
comparison. The reverse comparison uses actual realizations of the
private tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

namespace ResidueBoundaryGadget

/-- Nonzero actual values with open terminals. The private vertices
may carry arbitrary legal products. -/
def unmarkedNonzeroTensors (R : ResiduePalette P) (word : Fin n → Bool) :
    Set ((Fin n → Fin l ⊕ Fin r) → P.field.K) :=
  {f | ∃ G : ResidueBoundaryGadget R word, G.UnmarkedTerminals ∧ G.tensor ≠ 0 ∧ G.tensor = f}

/-- The projective rays of the nonzero boundary tensors of unmarked gadgets with the given word. -/
def unmarkedRays (R : ResiduePalette P) (word : Fin n → Bool) :
    Set (Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :=
  projectiveRay P.field.K '' unmarkedNonzeroTensors R word

/-- The rays of the boundary tensors of unmarked gadgets with the given word and charge. -/
def unmarkedRaysAt (R : ResiduePalette P) (word : Fin n → Bool) (charge : ChargeWord R word) :
    Set (Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :=
  {ray | ∃ G : ResidueBoundaryGadget R word,
    G.UnmarkedTerminals ∧ G.charge = charge ∧ G.tensor ≠ 0 ∧ projectiveRay P.field.K G.tensor = ray}

/-- Unmarked rays are rays. -/
theorem unmarkedRays_subset_rays (R : ResiduePalette P) (word : Fin n → Bool) :
    unmarkedRays R word ⊆ rays R word := by
  rintro _ ⟨_,⟨G,_,live,rfl⟩,rfl⟩
  exact ⟨G,live,rfl⟩

/-- The unmarked rays are finite exactly when they are finite for every charge word. -/
theorem unmarkedRays_finite_iff_all_charges (R : ResiduePalette P) (word : Fin n → Bool) :
    (unmarkedRays R word).Finite ↔ ∀ charge : ChargeWord R word, (unmarkedRaysAt R word charge).Finite := by
  have allCharges : unmarkedRays R word = ⋃ charge : ChargeWord R word, unmarkedRaysAt R word charge := by
    ext ray
    constructor
    · rintro ⟨_,⟨G,bare,live,rfl⟩,rfl⟩
      exact Set.mem_iUnion.mpr ⟨G.charge,G,bare,rfl,live,rfl⟩
    · intro h
      obtain ⟨_,G,bare,_,live,eq⟩ := Set.mem_iUnion.mp h
      exact ⟨G.tensor,⟨G,bare,live,rfl⟩,eq⟩
  rw [allCharges]
  exact ⟨fun finite charge => finite.subset (Set.subset_iUnion _ charge),Set.finite_iUnion⟩

/-- The local-period padding keeps the exposed rows empty. -/
theorem phaseLoosened_unmarkedRays_eq (R : ResiduePalette P) (period : ℕ)
    (word : Fin n → Bool) (periodic : ∀ x y, P.block x y ^ period = 1) :
    unmarkedRays (R.phaseLoosened period) word = unmarkedRays R word := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨G,bare,live,rfl⟩,rfl⟩
    obtain ⟨H,c,left,right,ports,marksLeft,marksRight,value⟩ :=
      exists_strong_tensor_with_markRows R period G periodic
    have unmarked : H.UnmarkedTerminals := by
      constructor
      · intro v h
        obtain ⟨i,hi⟩ := h
        rw [marksLeft]
        apply bare.1
        exact ⟨i,(ports i).symm.trans (congrArg (Sum.map left right) hi)⟩
      · intro v h
        obtain ⟨i,hi⟩ := h
        rw [marksRight]
        apply bare.2
        exact ⟨i,(ports i).symm.trans (congrArg (Sum.map left right) hi)⟩
    have cLive : c ≠ 0 := fun zero => live (value.trans (by rw [zero,zero_smul]))
    have HLive : H.tensor ≠ 0 := fun zero => live (value.trans (by rw [zero,smul_zero]))
    refine ⟨H.tensor,⟨H,unmarked,HLive,rfl⟩,?_⟩
    exact (projectiveRay_smul_nonzero P.field.K c cLive H.tensor).symm.trans
      (congrArg (projectiveRay P.field.K) value.symm)
  · rintro _ ⟨_,⟨G,bare,live,rfl⟩,rfl⟩
    let weak : ResidueBoundaryGadget (R.phaseLoosened period) word :=
      ⟨G.input,G.ports,G.typed,G.ordered,R.phaseLoosened_lawOffBoundary period G.input _ G.legal⟩
    exact ⟨weak.tensor,⟨weak,bare,live,rfl⟩,rfl⟩

end ResidueBoundaryGadget

namespace FramedProductData

variable (D : FramedProductData P R)

open SymPlGH.TwoSorted.ResidueBoundaryGadget

/-- One fixed terminal gauge is a linear map on the physical read. -/
def exposedGaugeLinear (pattern : Fin n → Fin D.leftPeriod × Fin D.rightPeriod) :
    ((Fin n → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin n → Fin l ⊕ Fin r) → P.field.K) where
  toFun f colour := D.exposedGauge pattern colour * f colour
  map_add' f g := by funext colour; simp [mul_add]
  map_smul' a f := by funext colour; simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]

private def removeExposedGaugeLinear (pattern : Fin n → Fin D.leftPeriod × Fin D.rightPeriod) :
    ((Fin n → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin n → Fin l ⊕ Fin r) → P.field.K) where
  toFun f colour := (D.exposedGauge pattern colour)⁻¹ * f colour
  map_add' f g := by funext colour; simp [mul_add]
  map_smul' a f := by funext colour; simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]

set_option backward.isDefEq.respectTransparency false in
/-- The same-graph forward translation recovers every original
ray from a framed ray and a pattern of terminal degrees. -/
theorem finite_unmarkedOriginalRays_of_finite_framedRays
    (finite : (unmarkedRays D.residuePalette word).Finite) :
    (unmarkedRays R word).Finite := by
  let framed : Set ((Fin n → Fin l ⊕ Fin r) → P.field.K) :=
    unmarkedNonzeroTensors (P := D.presentation) D.residuePalette word
  change (projectiveRay P.field.K '' framed).Finite at finite
  unfold unmarkedRays
  apply finite_projectiveRay_of_linear_cover framed _ D.removeExposedGaugeLinear finite
  rintro _ ⟨G,bare,live,rfl⟩
  obtain ⟨H,unmarked,read⟩ := D.exists_framedBoundary_of_original G bare
  let pattern := D.boundaryGaugePattern G
  have compare : G.tensor = D.removeExposedGaugeLinear pattern H.tensor := by
    funext colour
    change G.tensor colour = (D.exposedGauge pattern colour)⁻¹ * _
    have h : (H.tensor colour : P.field.K) = _ := read colour
    rw [h,← mul_assoc,inv_mul_cancel₀ (D.exposedGauge_ne_zero pattern colour),one_mul]
  have liveH : H.tensor ≠ 0 := fun zero => live (compare.trans (by rw [zero,map_zero]))
  exact ⟨pattern,H.tensor,⟨H,unmarked,liveH,rfl⟩,congrArg (projectiveRay P.field.K) compare⟩

set_option backward.isDefEq.respectTransparency false in
/-- A supplied actual reverse placement gives finite framed rays
from finite original product rays. The single scalar is common to
the whole open tensor. -/
theorem finite_unmarkedFramedRays_of_realization
    (finite : (unmarkedRays R word).Finite)
    (realize :
      ∀ H : ResidueBoundaryGadget D.residuePalette word, H.UnmarkedTerminals →
        ∃ G : ResidueBoundaryGadget R word, G.UnmarkedTerminals ∧
          ∃ scalar : P.field.K, (H.tensor : (Fin n → Fin l ⊕ Fin r) → P.field.K) =
            scalar • D.exposedGaugeLinear (D.boundaryGaugePattern H) G.tensor) :
    (unmarkedRays D.residuePalette word).Finite := by
  let framed : Set ((Fin n → Fin l ⊕ Fin r) → P.field.K) :=
    unmarkedNonzeroTensors (P := D.presentation) D.residuePalette word
  change (projectiveRay P.field.K '' framed).Finite
  unfold unmarkedRays at finite
  apply finite_projectiveRay_of_linear_cover _ framed D.exposedGaugeLinear finite
  rintro _ ⟨H,bare,live,rfl⟩
  obtain ⟨G,unmarked,scalar,read⟩ := realize H bare
  have liveG : G.tensor ≠ 0 := fun zero => live (read.trans (by rw [zero,map_zero,smul_zero]))
  have liveScalar : scalar ≠ 0 := fun zero => live (read.trans (by rw [zero,zero_smul]))
  have sameRay := (congrArg (fun f : (Fin n → Fin l ⊕ Fin r) → P.field.K =>
      projectiveRay P.field.K f) read).trans
    (projectiveRay_smul_nonzero P.field.K scalar liveScalar
      (D.exposedGaugeLinear (D.boundaryGaugePattern H) G.tensor))
  exact ⟨D.boundaryGaugePattern H,G.tensor,⟨G,unmarked,liveG,rfl⟩,sameRay⟩

/-- Actual word-generated shifts give the same finite-type
condition in both grade conventions at each ordered boundary. -/
theorem finite_unmarkedFramedRays_iff_of_wordShift (S : FramedProductShiftWords D) :
    (unmarkedRays D.residuePalette word).Finite ↔ (unmarkedRays R word).Finite := by
  refine ⟨D.finite_unmarkedOriginalRays_of_finite_framedRays,fun finite => ?_⟩
  apply D.finite_unmarkedFramedRays_of_realization finite
  intro H bare
  obtain ⟨G,unmarked,read⟩ := S.exists_originalBoundary_of_framed H bare
  refine ⟨G,unmarked,1,?_⟩
  rw [one_smul]
  exact funext read

/-- Framed word shifts and the exact entry period also identify the
raw types in the phase-loosened local language at all its charges. -/
theorem finite_localUnmarkedRays_iff_of_wordShift (S : FramedProductShiftWords D)
    (period : ℕ) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    (∀ charge : ChargeWord (D.residuePalette.phaseLoosened period) word,
      (unmarkedRaysAt (D.residuePalette.phaseLoosened period) word charge).Finite) ↔
    (unmarkedRays R word).Finite := by
  rw [← unmarkedRays_finite_iff_all_charges,
    phaseLoosened_unmarkedRays_eq D.residuePalette period word periodic]
  exact D.finite_unmarkedFramedRays_iff_of_wordShift S

end FramedProductData
end SymPlGH.TwoSorted
