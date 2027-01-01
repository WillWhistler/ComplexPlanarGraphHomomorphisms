module

public import SymPlGH.Problem.CaiChen.CaiChenMonoidCharacterIdentity

/-!
# Transport a vanishing character sum across equality classes

Dedekind independence gives one zero coefficient sum per distinct
character. Any new evaluation that is constant on those same classes
therefore satisfies the original linear relation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators Classical

variable {M K ι : Type*} [Monoid M] [Field K] [Fintype ι]

/-- A character identity remains valid after replacing each character
value by any value constant on character-equality classes. -/
theorem characterSum_zero_of_class_constant_values
    (characters : ι → M →* K) (coefficients values : ι → K)
    (hvalues : ∀ i j, characters i = characters j → values i = values j)
    (hzero : ∀ x : M,
      ∑ i : ι, coefficients i * characters i x = 0) :
    ∑ i : ι, coefficients i * values i = 0 := by
  classical
  let support : Finset (M →* K) := Finset.univ.image characters
  let tagged : ι → support := fun i =>
    ⟨characters i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let classValue : support → K := fun χ =>
    values (Classical.choose (Finset.mem_image.mp χ.property))
  have hclass (i : ι) : classValue (tagged i) = values i := by
    unfold classValue
    have hchosen := Classical.choose_spec
      (Finset.mem_image.mp (tagged i).property)
    exact hvalues _ i hchosen.2
  have hclassZero :=
    (characterSum_zero_iff_classCoefficients_zero
      characters coefficients).mp hzero
  calc
    (∑ i : ι, coefficients i * values i) =
        ∑ χ : support,
          (∑ i ∈ Finset.univ with tagged i = χ,
            coefficients i * values i) := by
      exact (Finset.sum_fiberwise (s := Finset.univ) (g := tagged)
        (f := fun i => coefficients i * values i)).symm
    _ = ∑ χ : support,
          characterClassCoefficient characters coefficients χ.val *
            classValue χ := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold characterClassCoefficient
      rw [Finset.sum_mul]
      apply Finset.sum_congr
      · ext i
        simp [tagged, Subtype.ext_iff]
      · intro i hi
        rw [← hclass i]
        have htag : tagged i = χ :=
          Subtype.ext (Finset.mem_filter.mp hi).2
        rw [htag]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro χ _
      rw [hclassZero χ.val]
      ring

end SymPlGH.Problem.CaiChen
