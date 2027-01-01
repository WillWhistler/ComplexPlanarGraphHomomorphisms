module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.Run

/-!
# The data with full marginals

See Section 15.

The spinor list of the reduced data (`fullSpinors`) keeps the compressed spinors with full one-site
marginals and replaces the others by zero: it has full marginals (`fullSpinors_full`) and actual
densities in the corner collection (`fullSpinors_actual`). At the corner word reached by the passes
every block of both states is full, so the overlap of the compressed pair over the reduced list is the
overlap of the given pair (`overlap_fullSpinors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix Factor Compress ResCorners
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Full

variable (C : ActualCollection L S conj) (spinors : SpinorList L S)

/-- A compressed spinor has full one-site marginals. -/
def IsFullIdx (n : Fin (chis C spinors).size) : Prop :=
  ∀ j : Fin ((chis C spinors).sites n).length, ∃ c : (Kc C).E.K,
    blockMarginal (chis C spinors) (Kc C).conjE n j ((Kc C).S'.spin ((chis C spinors).sites n)[j]) = c • 1

/-- **The reduced spinor list**: the compressed spinors with full marginals, the others replaced by
zero. -/
def fullSpinors : SpinorList (Kc C).E (Kc C).S' := by
  classical
  exact { size := (chis C spinors).size
          sites := (chis C spinors).sites
          coeff := fun n ℓ => if IsFullIdx C spinors n then (chis C spinors).coeff n ℓ else 0 }

/-- At a full index, the full spinors agree with the compressed spinors. -/
theorem fullSpinors_coeff_of (n : Fin (chis C spinors).size) (h : IsFullIdx C spinors n) :
    (fullSpinors C spinors).coeff n = (chis C spinors).coeff n := by
  classical
  funext ℓ
  change (if IsFullIdx C spinors n then (chis C spinors).coeff n ℓ else 0) = _
  simp only [h, ↓reduceIte]

/-- At an index that is not full, the full spinors vanish. -/
theorem fullSpinors_coeff_not (n : Fin (chis C spinors).size) (h : ¬ IsFullIdx C spinors n) :
    (fullSpinors C spinors).coeff n = fun _ => 0 := by
  classical
  funext ℓ
  change (if IsFullIdx C spinors n then (chis C spinors).coeff n ℓ else 0) = _
  simp only [h, ↓reduceIte]

/-- **The reduced spinors have full marginals.** -/
theorem fullSpinors_full : FullMarginals (fullSpinors C spinors) (Kc C).conjE := by
  classical
  intro n j
  by_cases h : IsFullIdx C spinors n
  · obtain ⟨c, hc⟩ := h j
    refine ⟨c, Eq.trans ?_ hc⟩
    unfold blockMarginal
    rw [fullSpinors_coeff_of C spinors n h]
    rfl
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    unfold blockMarginal
    ext a b
    simp [fullSpinors_coeff_not C spinors n h]

/-- **The reduced spinors have actual densities.** -/
theorem fullSpinors_actual (hsp : C.SpinorsActual spinors) :
    (Cc C).SpinorsActual (fullSpinors C spinors) := by
  classical
  intro n
  by_cases h : IsFullIdx C spinors n
  · obtain ⟨c, hc, hmem⟩ := compressed_actual C hsp n
    refine ⟨c, hc, ?_⟩
    have e : densityVector (fullSpinors C spinors) (Kc C).conjE n = densityVector (chis C spinors) (Kc C).conjE n := by
      unfold densityVector
      rw [fullSpinors_coeff_of C spinors n h]
      rfl
    rw [e]
    exact hmem
  · refine ⟨1, one_ne_zero, Or.inr ?_⟩
    rw [one_smul]
    ext y u
    simp [densityVector, fullSpinors_coeff_not C spinors n h]

end Full

section Overlap

variable {C : ActualCollection L S conj} {spinors : SpinorList L S} (hsp : C.SpinorsActual spinors)
  (c0 : Fin (Kc C).S'.types) {raw : RawProductPair S spinors.size}
  (valid : OverlapValid (spinors.map (Kc C).ι) raw)

/-- The compressed block at the corner word is the block key. -/
theorem cBlock_eq {cw : List (Fin (Kc C).S'.types)} (β : Block spinors.size)
    (hlen : (readC c0 cw β.2).length = (spinors.sites β.1).length) :
    (cBlock (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι) (czOf C c0 cw) β).1 = blockKey spinors c0 β hlen := by
  unfold cBlock blockKey keyFn
  dsimp only
  congr 1
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  have hj : j.val < β.2.length := by rw [← length_readC c0 cw β.2, hlen]; exact j.2
  change czOf C c0 cw (β.2.getD j.val 0) = (readC c0 cw β.2)[j.val]'(by rw [hlen]; exact j.2)
  rw [getElem_readC, czOf, List.getD_eq_getElem _ _ hj]

/-- On blocks with full indices, the overlap of the full spinors is that of the compressed spinors. -/
theorem overlapValue_full_eq (raw' : RawProductPair (Kc C).S' (chis C spinors).size)
    (h : ∀ β ∈ raw'.2.1 ++ raw'.2.2, IsFullIdx C spinors β.1) :
    overlapValue (fullSpinors C spinors) (Kc C).conjE raw' = overlapValue (chis C spinors) (Kc C).conjE raw' := by
  have hpv : ∀ bl : List (Block (chis C spinors).size), (∀ β ∈ bl, IsFullIdx C spinors β.1) →
      ∀ y : Assignment raw'.1, productValue (fullSpinors C spinors) bl y = productValue (chis C spinors) bl y := by
    intro bl hbl y
    unfold productValue
    congr 2
    refine List.map_congr_left fun β hβ => ?_
    rw [fullSpinors_coeff_of C spinors _ (hbl β hβ)]
  unfold overlapValue
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hpv raw'.2.2 (fun β hβ => h β (List.mem_append_right _ hβ)) y,
    hpv raw'.2.1 (fun β hβ => h β (List.mem_append_left _ hβ)) y]

include valid in
/-- **The overlap of the reduced data is the overlap of the given data.** -/
theorem overlap_fullSpinors :
    overlapValue (fullSpinors C spinors) (Kc C).conjE
        (compressedRaw (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι) (czOf C c0 (runCW C spinors hsp c0 raw)) raw) =
      overlapValue (spinors.map (Kc C).ι) (Kc C).conjE raw := by
  obtain ⟨hinv, hOv, hfix⟩ := run_spec hsp c0 valid
  refine (overlapValue_full_eq
    (compressedRaw (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι) (czOf C c0 (runCW C spinors hsp c0 raw)) raw)
    ?_).trans ?_
  · intro β' hβ'
    have hβ'' : β' ∈ (raw.2.1 ++ raw.2.2).map
        (cBlock (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι) (czOf C c0 (runCW C spinors hsp c0 raw))) := by
      rw [List.map_append]
      exact hβ'
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hβ''
    have hf := fit_of_mem valid hβ
    rw [cBlock_eq c0 β (readC_length (cw := runCW C spinors hsp c0 raw) c0 β hf.1)]
    exact full_of_stepFn hsp c0 hinv β hf.1 hf.2 (hfix β hβ)
  · rw [← hOv]
    have hb := czOf_base C c0 hinv
    have h := overlapValue_compressedRaw (D := (Kc C).data) (conj := (Kc C).conjE)
      (spinors := spinors.map (Kc C).ι) (Kc C).laws (czOf C c0 (runCW C spinors hsp c0 raw)) raw valid hb
    exact h

end Overlap

end Step1

end SymPlGH.Evaluation.Odd.Overlap
