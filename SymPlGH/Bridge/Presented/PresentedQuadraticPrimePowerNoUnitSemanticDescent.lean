module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerLevelDrop
public import SymPlGH.Core.Finite.FinitePrimaryGeneratorRadicalDetect
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity

/-!
# Semantic restart after a no-unit prime-power layer

The physical no-unit guard does more than preserve a square numeric
word. For a nondegenerate quadratic remainder with a surjective
printed generator word, it lowers the coefficient modulus while
preserving the same semantic group, generator phase row, and
polarization values. The old primitive root descends to a primitive
root for the new exponent.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Core

/-- The no-unit branch of the paid mixed-order algorithm restarts at
the next exponent with a surjective presentation of the *same*
quadratic remainder. All source phase entries stay in place. -/
theorem Presentation.primePowerNoUnit_semanticDescent
    {d : ℕ} (P : Presentation d)
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (hzeroRadical : hphase.radical = ⊥)
    (embedding : P.K →+* ℂ)
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (hprimitive : IsPrimitiveRoot root (p ^ a))
    (generatorMap :
      (Fin width → ZMod (p ^ a)) →+ L)
    (hsurj : Function.Surjective generatorMap)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hsymm : PrimePowerSymmetricGramWord gram)
    (hphases : phases.length = width)
    (hphaseRows : ∀ i : Fin width,
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit (p ^ a) width i)))
    (hpolarization : ∀ i j : Fin width,
      groupCopyPolarization L phase
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) width i))
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) width j)) =
        (embedding root) ^
          primePowerGramRead gram i.val j.val)
    (hselected : ¬ IsUnit
      (((primePowerRawGramSelectProgram p a).run
        gram).2.2.2 : ZMod (p ^ a))) :
    let lowerGram :=
      (primePowerGramLevelDropProgram p).run gram
    ∃ lowerMap :
        (Fin width → ZMod (p ^ (a - 1))) →+ L,
      Function.Surjective lowerMap ∧
      PrimePowerSquareGramWord
        (p ^ (a - 1)) width lowerGram ∧
      PrimePowerSymmetricGramWord lowerGram ∧
      phases.length = width ∧
      IsPrimitiveRoot (root ^ p) (p ^ (a - 1)) ∧
      (∀ i : Fin width,
        lowerMap
          (groupCopyCyclicUnit (p ^ (a - 1)) width i) =
          generatorMap
            (groupCopyCyclicUnit (p ^ a) width i)) ∧
      (∀ i : Fin width,
        embedding phases[i.val] =
          phase (lowerMap
            (groupCopyCyclicUnit
              (p ^ (a - 1)) width i))) ∧
      (∀ i : Fin width,
        phases[i.val] ^ (2 * (p ^ (a - 1))) = 1) ∧
      ∀ i j : Fin width,
        groupCopyPolarization L phase
          (lowerMap
            (groupCopyCyclicUnit (p ^ (a - 1)) width i))
          (lowerMap
            (groupCopyCyclicUnit (p ^ (a - 1)) width j)) =
          (embedding (root ^ p)) ^
            primePowerGramRead lowerGram i.val j.val := by
  letI : NeZero (p ^ a) :=
    ⟨pow_ne_zero a hp.ne_zero⟩
  letI : NeZero (p ^ (a - 1)) :=
    ⟨pow_ne_zero (a - 1) hp.ne_zero⟩
  have hroot : (embedding root) ^ (p ^ a) = 1 := by
    rw [← map_pow, hprimitive.pow_eq_one, map_one]
  obtain ⟨lowerMap, hlowerSurj, hlowerGenerators⟩ :=
    primePowerNoUnitSelect_lowerPresentation
      p a width hp ha generatorMap hsurj
      (groupCopyPolarization L phase)
      hphase.polar_nsmul_left
      (hphase.detect_surjective_cyclic_generators
        hzeroRadical (p ^ a) width generatorMap hsurj)
      (embedding root) hroot gram hgram
      hpolarization hselected
  have hnoUnit :=
    primePowerRawGramSelectProgram_noUnit_of_selected
      p a width hp ha gram hgram hselected
  refine ⟨lowerMap, hlowerSurj,
    primePowerGramLevelDrop_square
      p a width hp ha gram hgram hnoUnit,
    primePowerGramLevelDrop_symmetric p gram hsymm,
    hphases,
    primePower_rootPower_lower_primitive
      p a hp ha root hprimitive,
    hlowerGenerators, ?_, ?_, ?_⟩
  · intro i
    rw [hlowerGenerators i]
    exact hphaseRows i
  · intro i
    apply RingHom.injective embedding
    rw [map_pow, map_one]
    rw [hphaseRows i]
    have hkill : p ^ (a - 1) •
        generatorMap
          (groupCopyCyclicUnit (p ^ a) width i) = 0 := by
      rw [← hlowerGenerators i, ← map_nsmul]
      have hword : p ^ (a - 1) •
          groupCopyCyclicUnit
            (p ^ (a - 1)) width i = 0 := by
        ext j
        simp [groupCopyCyclicUnit]
      rw [hword, map_zero]
    exact hphase.pow_two_of_nsmul_eq_zero
      (p ^ (a - 1)) _ hkill
  · intro i j
    rw [hlowerGenerators i, hlowerGenerators j,
      map_pow, hpolarization i j]
    exact (primePowerGramLevelDrop_total_rootPower
      p a hp ha (embedding root) gram hnoUnit
      i.val j.val).symm

end SymPlGH.Statement
