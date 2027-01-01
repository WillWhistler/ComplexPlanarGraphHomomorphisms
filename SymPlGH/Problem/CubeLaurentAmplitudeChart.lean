module

public import SymPlGH.Problem.CoherentAmplitudeSeparation
public import SymPlGH.Problem.CubeIntervalCard

/-!
# Weighted distances on actual Laurent amplitude fibres

The amplitude of a Boolean displacement is the product of its
selected Laurent exponent vectors. The refined coherent functional
assigns distinct natural weights to distinct amplitudes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube xor)
open scoped BigOperators Classical

variable {d : ℕ} {J : Type} [Fintype J]

/-- The exponent vector associated to a cube displacement. -/
def cubeLaurentAmplitude (β : Fin d → J → Multiplicative ℤ) (v : Cube d) : J → Multiplicative ℤ :=
  ∏ j : Fin d, if v j then β j else 1

private theorem laurentAlongWeight_mul (ℓ : J → ℤ) (a b : J → Multiplicative ℤ) :
    laurentAlongWeight ℓ (a * b) = laurentAlongWeight ℓ a + laurentAlongWeight ℓ b := by
  unfold laurentAlongWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ℓ j * ((a j).toAdd + (b j).toAdd) = _
  exact mul_add _ _ _

private theorem laurentAlongWeight_product {I : Type} (ℓ : J → ℤ)
    (f : I → J → Multiplicative ℤ) (s : Finset I) :
    laurentAlongWeight ℓ (∏ i ∈ s, f i) = ∑ i ∈ s, laurentAlongWeight ℓ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [laurentAlongWeight]
  | @insert i s hi h => rw [Finset.prod_insert hi, Finset.sum_insert hi, laurentAlongWeight_mul, h]

/-- The Laurent value along `ℓ` of the cube amplitude at `v` is the sum of the Laurent values of `β
    j` over the coordinates where `v` is true. -/
theorem laurentAlongWeight_cubeAmplitude (β : Fin d → J → Multiplicative ℤ)
    (ℓ : J → ℤ) (v : Cube d) :
    laurentAlongWeight ℓ (cubeLaurentAmplitude β v) =
      ∑ j, if v j then laurentAlongWeight ℓ (β j) else 0 := by
  rw [cubeLaurentAmplitude, laurentAlongWeight_product]
  apply Finset.sum_congr rfl
  intro j _
  cases h : v j <;> simp [laurentAlongWeight]

/-- A coherent functional reads a cube distance from the exact
amplitude of the corresponding displacement. -/
theorem cubeWeightDistance_eq_amplitudeWeight (β : Fin d → J → Multiplicative ℤ)
    (ℓ : J → ℤ) (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i))
    (s v : Cube d) :
    (cubeWeightDistance (coherentCoordinateWeights ℓ β) s (xor s v) : ℤ) =
      laurentAlongWeight ℓ (cubeLaurentAmplitude β v) := by
  unfold cubeWeightDistance
  rw [laurentAlongWeight_cubeAmplitude, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have read : (coherentCoordinateWeights ℓ β j : ℤ) = laurentAlongWeight ℓ (β j) :=
    Int.toNat_of_nonneg (positive j).le
  cases hx : s j <;> cases hv : v j <;> simp [PlanarHom.Boolean.xor, hx, hv, read]

/-- The zero Laurent amplitude occurs only at zero displacement
when the coordinate exponents have a positive functional. -/
theorem cubeLaurentAmplitude_zeroFibre (β : Fin d → J → Multiplicative ℤ)
    (ℓ : J → ℤ) (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i)) (v : Cube d) :
    cubeLaurentAmplitude β v = cubeLaurentAmplitude β (fun _ => false) ↔ v = (fun _ => false) := by
  let zero : Cube d := fun _ => false
  have norm (x : Cube d) : xor zero x = x := by
    funext i
    simp [PlanarHom.Boolean.xor, zero]
  refine ⟨fun h => ?_, fun h => congrArg (cubeLaurentAmplitude β) h⟩
  by_contra different
  have hdist := cubeWeightDistance_pos_of_ne (coherentCoordinateWeights ℓ β)
    (coherentCoordinateWeights_pos ℓ β positive) (Ne.symm different)
  have equal := cubeWeightDistance_eq_amplitudeWeight β ℓ positive zero v
  rw [norm, h, laurentAlongWeight_cubeAmplitude] at equal
  have hzero : (cubeWeightDistance (coherentCoordinateWeights ℓ β) zero v : ℤ) = 0 := by
    simpa using equal
  exact (Nat.cast_ne_zero.mpr hdist.ne') hzero

/-- A positive coherent functional can be chosen so that its natural
amplitude weights are injective on the finite image. -/
theorem exists_coherentCubeAmplitudeWeight (β : Fin d → J → Multiplicative ℤ)
    (ℓ : J → ℤ) (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i)) :
    ∃ ℓ' : J → ℤ, (∀ i, 0 < laurentAlongWeight ℓ' (β i)) ∧
      ∃ power : Set.range (cubeLaurentAmplitude β) → ℕ, Function.Injective power ∧
        ∀ s v, cubeWeightDistance (coherentCoordinateWeights ℓ' β) s (xor s v) =
          power ⟨cubeLaurentAmplitude β v, Set.mem_range_self v⟩ := by
  obtain ⟨ℓ', hpos, separates⟩ :=
    exists_coherentSeparatingLaurentFunctional β (cubeLaurentAmplitude β) ℓ positive
  let power (p : Set.range (cubeLaurentAmplitude β)) := (laurentAlongWeight ℓ' p.val).toNat
  have reads (s v : Cube d) : cubeWeightDistance (coherentCoordinateWeights ℓ' β) s (xor s v) =
      power ⟨cubeLaurentAmplitude β v, Set.mem_range_self v⟩ := by
    exact congrArg Int.toNat (cubeWeightDistance_eq_amplitudeWeight β ℓ' hpos s v)
  refine ⟨ℓ', hpos, power, fun x y h => ?_, reads⟩
  obtain ⟨v, hv⟩ := x.property
  obtain ⟨w, hw⟩ := y.property
  let s : Cube d := fun _ => false
  have hx : power x = cubeWeightDistance (coherentCoordinateWeights ℓ' β) s (xor s v) :=
    (congrArg power (Subtype.ext hv.symm)).trans (reads s v).symm
  have hy : power y = cubeWeightDistance (coherentCoordinateWeights ℓ' β) s (xor s w) :=
    (congrArg power (Subtype.ext hw.symm)).trans (reads s w).symm
  have eq := congrArg (fun n : ℕ => (n : ℤ)) (hx.symm.trans (h.trans hy))
  have compared := (cubeWeightDistance_eq_amplitudeWeight β ℓ' hpos s v).symm.trans
    (eq.trans (cubeWeightDistance_eq_amplitudeWeight β ℓ' hpos s w))
  apply Subtype.ext
  exact hv.symm.trans (((separates v w).mp compared).trans hw)

end SymPlGH.TwoSorted
