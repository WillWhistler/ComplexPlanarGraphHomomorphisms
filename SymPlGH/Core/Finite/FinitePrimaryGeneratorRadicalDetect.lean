module

public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticFiberSupport
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticTwoGeneratorReconstruction
public import SymPlGH.Core.Finite.FinitePrimaryMaxOrderPairing

/-!
# Detecting the polarization radical from printed generators

A surjective Smith generator map can have redundant coordinates.
Nevertheless, testing a bicharacter against each printed cyclic
unit detects the entire radical. This supplies the `hdetect` premise
of the maximal-order same-layer pairing theorem without assuming
the printed generators are independent.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

private theorem pairing_finset_sum_right
    {A C I : Type*} [AddCommGroup A] [CommMonoid C]
    [DecidableEq I]
    (pairing : A → A → C)
    (hadd : ∀ x y z,
      pairing x (y + z) = pairing x y * pairing x z)
    (hzero : ∀ x, pairing x 0 = 1)
    (entries : Finset I) (f : I → A) (x : A) :
    pairing x (∑ i ∈ entries, f i) =
      ∏ i ∈ entries, pairing x (f i) := by
  induction entries using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i entries hi ih =>
      simp [hi, hadd, ih]

/-- Pairing trivially with each printed cyclic generator is
equivalent to pairing trivially with every element in the image of
the Smith map. Surjectivity turns this into a radical test. -/
theorem pairing_zero_on_surjective_cyclic_generators
    {A C : Type*} [AddCommGroup A] [CommMonoid C]
    (modulus count : ℕ) [NeZero modulus]
    (generatorMap :
      (Fin count → ZMod modulus) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (pairing : A → A → C)
    (hadd : ∀ x y z,
      pairing x (y + z) = pairing x y * pairing x z)
    (hright : ∀ k : ℕ, ∀ u v,
      pairing u (k • v) = pairing u v ^ k)
    (hzero : ∀ x, pairing x 0 = 1)
    (x : A)
    (hgenerators : ∀ i : Fin count,
      pairing x (generatorMap
        (groupCopyCyclicUnit modulus count i)) = 1) :
    ∀ y : A, pairing x y = 1 := by
  intro y
  obtain ⟨coefficients, rfl⟩ := hsurj y
  have hcoeff : coefficients =
      ∑ i : Fin count,
        (coefficients i).val •
          groupCopyCyclicUnit modulus count i := by
    calc
      coefficients = ∑ i : Fin count,
          (coefficients i) •
            groupCopyCyclicUnit modulus count i :=
        pi_eq_sum_univ coefficients
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ZMod.natCast_zmod_val (coefficients i)]
        funext coordinate
        simp [groupCopyCyclicUnit, ZMod.cast_id]
  have hmap : generatorMap coefficients =
      ∑ i : Fin count,
        (coefficients i).val •
          generatorMap
            (groupCopyCyclicUnit modulus count i) := by
    conv_lhs => rw [hcoeff]
    simp only [map_sum, map_nsmul]
  rw [hmap,
    pairing_finset_sum_right pairing hadd hzero]
  apply Finset.prod_eq_one
  intro i _
  rw [hright, hgenerators i, one_pow]

/-- A zero radical makes the printed generator test detect zero,
even if the source Smith map has a nontrivial coordinate kernel. -/
theorem pairing_detect_zero_of_surjective_cyclic_generators
    {A C : Type*} [AddCommGroup A] [CommMonoid C]
    (modulus count : ℕ) [NeZero modulus]
    (generatorMap :
      (Fin count → ZMod modulus) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (pairing : A → A → C)
    (hadd : ∀ x y z,
      pairing x (y + z) = pairing x y * pairing x z)
    (hright : ∀ k : ℕ, ∀ u v,
      pairing u (k • v) = pairing u v ^ k)
    (hzero : ∀ x, pairing x 0 = 1)
    (hnondegenerate : ∀ x : A,
      (∀ y, pairing x y = 1) → x = 0) :
    ∀ x : A,
      (∀ i : Fin count,
        pairing x (generatorMap
          (groupCopyCyclicUnit modulus count i)) = 1) →
      x = 0 := by
  intro x hgenerators
  exact hnondegenerate x
    (pairing_zero_on_surjective_cyclic_generators
      modulus count generatorMap hsurj
      pairing hadd hright hzero x hgenerators)

/-- For an actual nondegenerate group-copy quadratic phase, the
surjective Smith lift discharges the printed-generator radical test
used by the same-layer unit-pairing theorem. -/
theorem GroupCopyQuadraticPhase.detect_surjective_cyclic_generators
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (hzeroRadical : hphase.radical = ⊥)
    (modulus count : ℕ) [NeZero modulus]
    (generatorMap :
      (Fin count → ZMod modulus) →+ L)
    (hsurj : Function.Surjective generatorMap) :
    ∀ x : L,
      (∀ i : Fin count,
        groupCopyPolarization L phase x
          (generatorMap
            (groupCopyCyclicUnit modulus count i)) = 1) →
      x = 0 := by
  apply pairing_detect_zero_of_surjective_cyclic_generators
    modulus count generatorMap hsurj
      (groupCopyPolarization L phase)
      hphase.polar_add_right
      hphase.polar_nsmul_right
      (by
        intro x
        simp [groupCopyPolarization, hphase.at_zero,
          hphase.ne_zero x])
  intro x hall
  have hx : x ∈ hphase.radical :=
    (hphase.mem_radical_iff_polar x).2 hall
  rw [hzeroRadical] at hx
  exact (AddSubgroup.mem_bot).mp hx

end SymPlGH.Core
