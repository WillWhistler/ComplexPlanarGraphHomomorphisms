module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CommuteCoeff
public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestInstances
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel

/-!
# Relabelling the spinors of an overlap

See Section 15.

* `overlapValue_sameBlocks`: two pairs on the same word whose blocks have the same positions and equal
  coordinates have the same overlap.
* `cBlock_placeBlock`: the compression of a placed twisted block and the placed twist of the
  compressed block have the same positions and equal coordinates, when the corners agree along the
  placement (`Compress.coeff_compress_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Compress

open Corner Factor Twist Tests
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet}

/-- Two blocks of two spinor lists with the same positions and equal coordinates. -/
def SameBlock {S₀ : SiteAlphabet} (sp₁ sp₂ : SpinorList L S₀) (β₁ : Block sp₁.size) (β₂ : Block sp₂.size) : Prop :=
  β₁.2 = β₂.2 ∧ ∀ ℓ, sp₁.coeff β₁.1 ℓ = sp₂.coeff β₂.1 ℓ

/-- Block lists related blockwise by `SameBlock` have the same product value. -/
theorem productValueL_sameBlocks {S₀ : SiteAlphabet} {sp₁ sp₂ : SpinorList L S₀} (u : List (Fin S₀.types))
    {bl₁ : List (Block sp₁.size)} {bl₂ : List (Block sp₂.size)} (h : List.Forall₂ (SameBlock sp₁ sp₂) bl₁ bl₂)
    (y : List ℕ) : productValueL sp₁ u bl₁ y = productValueL sp₂ u bl₂ y := by
  unfold productValueL
  have hprod : (bl₁.map fun β => sp₁.coeff β.1 (β.2.map fun p => y.getD p 0)) =
      bl₂.map fun β => sp₂.coeff β.1 (β.2.map fun p => y.getD p 0) := by
    induction h with
    | nil => rfl
    | cons hab _ ih => rw [List.map_cons, List.map_cons, ih, hab.1, hab.2]
  have hpos : positions bl₁ = positions bl₂ := by
    clear hprod
    induction h with
    | nil => rfl
    | cons hab _ ih => simp only [positions, List.flatMap_cons] at ih ⊢; rw [hab.1, ih]
  rw [hpos, hprod]

/-- **Relabelled overlaps are equal.** -/
theorem overlapValue_sameBlocks {S₀ : SiteAlphabet} {sp₁ sp₂ : SpinorList L S₀} (conj : L.K →+* L.K)
    {raw₁ : RawProductPair S₀ sp₁.size} {raw₂ : RawProductPair S₀ sp₂.size} (hw : raw₁.1 = raw₂.1)
    (hk : List.Forall₂ (SameBlock sp₁ sp₂) raw₁.2.1 raw₂.2.1)
    (hb : List.Forall₂ (SameBlock sp₁ sp₂) raw₁.2.2 raw₂.2.2) :
    overlapValue sp₁ conj raw₁ = overlapValue sp₂ conj raw₂ := by
  rw [overlapValue_eq_sum_lists, overlapValue_eq_sum_lists, hw]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [productValueL_sameBlocks _ hk, productValueL_sameBlocks _ hb]

variable {L₀ : ExactFieldPresentation} {D : CornerData L S S'} {conj : L.K →+* L.K}

/-- The twist exponent of a word given by a function agrees with its natural-number form `twN`. -/
theorem twistExp_ofFn (g : ℕ → Fin S'.types) {n : ℕ} (h : ℕ → Bool) (ℓ' : List ℕ) :
    twistExp (List.ofFn fun i : Fin n => g i) (fun i => h i) ℓ' = twN g n h ℓ' := by
  rw [twistExp_eq_sum, twN, ← Fin.sum_univ_eq_sum_range (fun i => if h i then S'.parity (g i) (ℓ'.getD i 0) else 0)]
  refine Fintype.sum_equiv (finCongr (List.length_ofFn)) _ _ fun i => ?_
  simp [List.getElem_ofFn]

/-- **The coordinates of the compressed twist and of the twisted compression agree.** -/
theorem coeff_compress_twist (laws : CornerLaws D conj) (spinors : SpinorList L₀ S) (ι : L₀.K →+* L.K)
    (k : Fin spinors.size) (g : ℕ → Fin S'.types) (h : ℕ → Bool) (ℓ' : List ℕ) :
    (compressedSpinors D conj ((twistSpinors spinors).map ι)).coeff
        (cEnum ((twistSpinors spinors).map ι) ⟨tIdx spinors k (fun i => h i), fun i => g i⟩) ℓ' =
      (twistSpinors (compressedSpinors D conj (spinors.map ι))).coeff
        (tIdx (compressedSpinors D conj (spinors.map ι)) (cEnum (spinors.map ι) ⟨k, fun i => g i⟩)
          (fun i => h i)) ℓ' := by
  classical
  have ht := coeff_tIdx (compressedSpinors D conj (spinors.map ι)) (cEnum (spinors.map ι) ⟨k, fun i => g i⟩)
    (fun i => h i) ℓ'
  rw [coeff_cEnum, ht, coeff_cEnum]
  have hc : ((twistSpinors spinors).map ι).coeff (tIdx spinors k fun i => h i) =
      fun ℓ => signOf L (twistExp (spinors.sites k) (fun i => h i) ℓ) * (spinors.map ι).coeff k ℓ := by
    funext ℓ
    change ι ((twistSpinors spinors).coeff (tIdx spinors k fun i => h i) ℓ) = _
    rw [coeff_tIdx, map_mul, signOf_map]
  have hs' : (twistSpinors spinors).sites (tIdx spinors k fun i => h i) = spinors.sites k :=
    sites_tIdx spinors k _
  rw [hc]
  simp only [hs']
  rw [sites_cEnum, twistExp_ofFn]
  by_cases hC : CompatN D (spinors.sites k) g
  · rw [ite_eq_left hC, ite_eq_left hC, chiN_twist laws _ g hC h]
  · rw [ite_eq_right hC, ite_eq_right hC, mul_zero]

end Compress

end SymPlGH.Evaluation.Odd.Overlap
