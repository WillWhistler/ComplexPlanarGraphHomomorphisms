module

public import SymPlGH.Problem.Placed.PlacedFieldClassChart
public import SymPlGH.Problem.Field.FieldReaderFiniteRays

@[expose] public section

attribute [local simp] Function.swap

/-!
# Field classes under a renumbering of the reader colours

Lemma 14.13. Renumbering the output colours of a field reader by a
permutation `σ` keeps its Gram (`fieldReaderGram_reindex`) and its classes (`fieldReaderClass_reindex_iff`), so a
class chart of the rows `V` gives a class chart of the renumbered rows `p ↦ V y (σ p)` of the same width
(`FieldReaderClassChart.reindex`). At `σ = Prod.swap` this is the chart of the transposed field.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Envelope

open SymPlGH
open scoped BigOperators Classical

variable {C I K : Type*} [Fintype C] [Fintype I] [Field K]
  {conj : K →+* K} {V : C → I → K} {mass : ℕ}

omit [Fintype C] in
/-- Renumbering the reader colours does not change the reader Gram. -/
theorem fieldReaderGram_reindex (σ : I ≃ I) (y z : C) :
    fieldReaderGram conj (fun c p => V c (σ p)) y z = fieldReaderGram conj V y z := by
  unfold fieldReaderGram
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

omit [Fintype C] [Fintype I] in
/-- Renumbering the reader colours does not change equality of reader classes. -/
theorem fieldReaderClass_reindex_iff (σ : I ≃ I) (y z : C) :
    fieldReaderClass (fun c p => V c (σ p)) y = fieldReaderClass (fun c p => V c (σ p)) z ↔
      fieldReaderClass V y = fieldReaderClass V z := by
  let e : (I → K) ≃ₗ[K] (I → K) := LinearEquiv.funCongrLeft K K σ
  have he : ∀ c, (fun p => V c (σ p)) = (e : (I → K) →ₗ[K] (I → K)) (V c) := fun _ => rfl
  simp only [fieldReaderClass, Subtype.ext_iff]
  rw [he y, he z, ← projectiveRay_map K (e : (I → K) →ₗ[K] (I → K)) (V y),
    ← projectiveRay_map K (e : (I → K) →ₗ[K] (I → K)) (V z)]
  exact (Submodule.map_injective_of_injective e.injective).eq_iff

variable [CharZero K]

/-- **A class chart of renumbered rows** (Lemma 14.13): the chart of `V`, renumbered by `σ`. -/
def FieldReaderClassChart.reindex (chart : FieldReaderClassChart conj V mass) (positive : 0 < mass) (σ : I ≃ I) :
    FieldReaderClassChart conj (fun c p => V c (σ p)) mass :=
  have diag : ∀ y, fieldReaderGram conj (fun c p => V c (σ p)) y y = (mass : K) := fun y => by
    rw [fieldReaderGram_reindex, chart.gram y y]
    simp only [ite_true]
    rw [mul_assoc, chart.unit y, mul_one]
  { width := chart.width
    width_pos := chart.width_pos
    size := fun y => by
      rw [← chart.size y]
      unfold fieldReaderClassSize
      simp only [fieldReaderClass_reindex_iff]
    row := fieldReaderPhase_read conj _ mass positive diag
    unit := fieldReaderPhase_mul_conj conj _ mass positive diag
    gram := fun y z => by
      have hm : (mass : K) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
      have conjconj : ∀ a, a * conj a = 1 → conj (conj a) = a := fun a ha => by
        have e := eq_inv_of_mul_eq_one_right ha
        rw [e, map_inv₀, e, inv_inv]
      have phaseRead : ∀ w : C,
          fieldReaderPhase conj (fun c p => V c (σ p)) mass w =
            fieldReaderPhase conj V mass w * conj (fieldReaderPhase conj V mass
              (fieldReaderRepresentative (fun c p => V c (σ p)) (fieldReaderClass (fun c p => V c (σ p)) w))) := by
        intro w
        let r := fieldReaderRepresentative (fun c p => V c (σ p)) (fieldReaderClass (fun c p => V c (σ p)) w)
        have hr : fieldReaderClass V w = fieldReaderClass V r :=
          ((fieldReaderClass_reindex_iff σ w r).mp
            (fieldReaderClass_representative (fun c p => V c (σ p)) _).symm)
        change fieldReaderGram conj (fun c p => V c (σ p)) w r / (mass : K) = _
        rw [fieldReaderGram_reindex, chart.gram w r]
        simp only [hr, ite_true]
        field_simp
        rfl
      rw [fieldReaderGram_reindex, chart.gram y z]
      by_cases hcl : fieldReaderClass V y = fieldReaderClass V z
      · have hcl' := (fieldReaderClass_reindex_iff σ y z).mpr hcl
        simp only [hcl, hcl', ite_true]
        rw [phaseRead y, phaseRead z, hcl', map_mul,
          conjconj _ (chart.unit _)]
        have u := chart.unit (fieldReaderRepresentative (fun c p => V c (σ p))
          (fieldReaderClass (fun c p => V c (σ p)) z))
        calc (mass : K) * fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass z)
            = (mass : K) * fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass z) * 1 := by ring
          _ = _ := by rw [← u]; ring
      · have hcl' : ¬ fieldReaderClass (fun c p => V c (σ p)) y = fieldReaderClass (fun c p => V c (σ p)) z :=
          fun h => hcl ((fieldReaderClass_reindex_iff σ y z).mp h)
        simp only [hcl, hcl', ite_false] }

end SymPlGH.Envelope
