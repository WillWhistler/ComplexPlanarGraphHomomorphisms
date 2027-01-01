module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticTwoGeneratorReconstruction

/-!
# Reconstruction from a finite generator word

The ordered generator word formula includes each one-generator phase,
each diagonal binomial term, and one cross-polarization for every
ordered pair. It works for any finite abelian group, including even
primary blocks and redundant generator words. The formula is purely
algebraic; the official field-valued phase printer is separate.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- Ordered reconstruction from generator values and pairings.
The second component is each generator's nonnegative coefficient. -/
noncomputable def groupCopyQuadraticGeneratorWordValue
    (L : AddSubgroup A) (phase : L → ℂ) :
    List (L × ℕ) → ℂ
  | [] => 1
  | (generator, coefficient) :: tail =>
      (phase generator ^ coefficient *
        groupCopyPolarization L phase generator generator ^
          (coefficient.choose 2)) *
      groupCopyQuadraticGeneratorWordValue L phase tail *
      (tail.map fun entry =>
        groupCopyPolarization L phase generator entry.1 ^
          (coefficient * entry.2)).prod

/-- Bicharacter pairing with a finite additive word is the product
of pairings with its entries. -/
theorem GroupCopyQuadraticPhase.polar_list_sum_right
    (hphase : GroupCopyQuadraticPhase L phase)
    (x : L) (word : List L) :
    groupCopyPolarization L phase x word.sum =
      (word.map (groupCopyPolarization L phase x)).prod := by
  induction word with
  | nil =>
      simp [groupCopyPolarization, hphase.at_zero,
        hphase.ne_zero x]
  | cons y tail ih =>
      simp only [List.sum_cons, List.map_cons, List.prod_cons]
      rw [hphase.polar_add_right, ih]

/-- Every value on a finite additive generator word follows from
its individual values and the full polarization table. -/
theorem GroupCopyQuadraticPhase.phase_generator_word
    (hphase : GroupCopyQuadraticPhase L phase)
    (word : List (L × ℕ)) :
    phase ((word.map fun entry => entry.2 • entry.1).sum) =
      groupCopyQuadraticGeneratorWordValue L phase word := by
  induction word with
  | nil => simp [groupCopyQuadraticGeneratorWordValue,
      hphase.at_zero]
  | cons entry tail ih =>
      rcases entry with ⟨generator, coefficient⟩
      have hcross :
          groupCopyPolarization L phase
            (coefficient • generator)
            ((tail.map fun entry => entry.2 • entry.1).sum) =
          (tail.map fun entry =>
            groupCopyPolarization L phase generator entry.1 ^
              (coefficient * entry.2)).prod := by
        rw [hphase.polar_list_sum_right]
        simp only [List.map_map, Function.comp_def]
        apply congrArg List.prod
        apply List.map_congr_left
        intro entry _
        rw [hphase.polar_nsmul_left,
          hphase.polar_nsmul_right, ← pow_mul]
        rw [Nat.mul_comm entry.2 coefficient]
      simp only [List.map_cons, List.sum_cons]
      rw [hphase.phase_add, hphase.phase_nsmul,
        ih, hcross]
      rfl

private theorem cyclic_decompose
    (modulus count : ℕ) [NeZero modulus]
    (coefficients : Fin count → ZMod modulus) :
    coefficients = ∑ i : Fin count,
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

/-- The phase of every coefficient word in a printed Smith
presentation is reconstructed from the finite generator data.
The result does not assume that the printed map is injective. -/
theorem groupCopyGenerator_phase_word_formula
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus count : ℕ) [NeZero modulus]
    (generatorMap : (Fin count → ZMod modulus) →+ L)
    (coefficients : Fin count → ZMod modulus) :
    phase (generatorMap coefficients) =
      groupCopyQuadraticGeneratorWordValue L phase
        (List.ofFn fun i : Fin count =>
          (generatorMap (groupCopyCyclicUnit modulus count i),
            (coefficients i).val)) := by
  let word : List (L × ℕ) :=
    List.ofFn fun i : Fin count =>
      (generatorMap (groupCopyCyclicUnit modulus count i),
        (coefficients i).val)
  have hsum : generatorMap coefficients =
      (word.map fun entry => entry.2 • entry.1).sum := by
    rw [cyclic_decompose modulus count coefficients]
    simp only [map_sum, map_nsmul, word,
      List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum]
  exact hphase.phase_generator_word word

end SymPlGH.Core
