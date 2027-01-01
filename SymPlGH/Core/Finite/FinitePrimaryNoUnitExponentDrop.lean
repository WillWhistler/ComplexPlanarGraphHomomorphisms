module

public import SymPlGH.Core.Finite.FiniteUnitGramShiftedSurvivorSpanning
public import SymPlGH.Core.Finite.FinitePrimaryMaxOrderPairing
public import SymPlGH.Core.Finite.FinitePrimaryPrintedBlockInclusion

/-!
# Exponent drop after the last unit prime-power Gram entry

At the current maximal exponent `p^a`, a nondegenerate bicharacter
forces a unit printed pairing whenever some element survives
`p^(a-1)`. Thus if no Gram entry is a unit, the entire current group
is killed by `p^(a-1)`. This is the semantic condition for lowering
the modulus in a mixed-order block evaluator.
-/

@[expose] public section

namespace SymPlGH.Core

/-- A nonunit numeric residue modulo a positive prime power is
divisible by that prime. This is the physical guard for dividing an
entire no-unit Gram word by `p`. -/
theorem nonunit_primePower_residue_dvd
    (p a residue : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hnoUnit : ¬ IsUnit (residue : ZMod (p ^ a))) :
    p ∣ residue := by
  by_contra hnotDvd
  exact hnoUnit
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).2
      hnotDvd)

/-- Dividing a `p`-divisible Gram residue and replacing `root` by
`root^p` preserves its exact polarization value. -/
theorem primePower_rootPower_divide
    {C : Type*} [Monoid C]
    (p residue : ℕ) (root : C)
    (hdiv : p ∣ residue) :
    (root ^ p) ^ (residue / p) =
      root ^ residue := by
  rw [← pow_mul, mul_comm p,
    Nat.div_mul_cancel hdiv]

/-- A root of order dividing `p^a` becomes a root of order dividing
`p^(a-1)` after taking its `p`-th power. -/
theorem primePower_rootPower_lower_torsion
    {C : Type*} [Monoid C]
    (p a : ℕ) (ha : 0 < a)
    (root : C) (hroot : root ^ (p ^ a) = 1) :
    (root ^ p) ^ (p ^ (a - 1)) = 1 := by
  rw [← pow_mul, mul_comm p,
    ← pow_succ, Nat.sub_add_cancel ha]
  exact hroot

/-- The generator inclusion sends a coefficient to that multiple of the generator. -/
@[simp] theorem zmodGeneratorInclude_natCast
    {A : Type*} [AddCommGroup A]
    (modulus coefficient : ℕ) (generator : A)
    (hkill : modulus • generator = 0) :
    zmodGeneratorInclude modulus generator hkill
      (coefficient : ZMod modulus) =
        coefficient • generator := by
  unfold zmodGeneratorInclude
  have hcast : (coefficient : ZMod modulus) =
      ((coefficient : ℤ) : ZMod modulus) := by
    norm_num
  rw [hcast, ZMod.lift_coe]
  simp

/-- Lowering the coefficient modulus does not lose the span of the
printed generators once each of them is killed by the smaller
modulus. This works even when the old word has redundant columns. -/
theorem lowerExponentPrintedGenerators_surjective
    {A : Type*} [AddCommGroup A]
    (oldModulus newModulus count : ℕ)
    [NeZero oldModulus]
    (generatorMap :
      (Fin count → ZMod oldModulus) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (hkill : ∀ i : Fin count,
      newModulus •
        generatorMap
          (groupCopyCyclicUnit oldModulus count i) = 0) :
    Function.Surjective
      (zmodPrintedBlockInclude newModulus
        (fun i => generatorMap
          (groupCopyCyclicUnit oldModulus count i))
        hkill) := by
  intro x
  obtain ⟨coefficients, rfl⟩ := hsurj x
  let lowered : Fin count → ZMod newModulus :=
    fun i => (coefficients i).val
  refine ⟨lowered, ?_⟩
  have hdecomp :
      coefficients = ∑ i : Fin count,
        (coefficients i).val •
          groupCopyCyclicUnit oldModulus count i := by
    calc
      coefficients = ∑ i : Fin count,
          coefficients i •
            groupCopyCyclicUnit oldModulus count i :=
        pi_eq_sum_univ coefficients
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ZMod.natCast_zmod_val (coefficients i)]
        funext coordinate
        simp [groupCopyCyclicUnit, ZMod.cast_id]
  rw [hdecomp, map_sum]
  change (∑ i : Fin count,
      zmodGeneratorInclude newModulus
        (generatorMap
          (groupCopyCyclicUnit oldModulus count i))
        (hkill i) ((coefficients i).val : ZMod newModulus)) =
      ∑ i : Fin count,
        generatorMap
          ((coefficients i).val •
            groupCopyCyclicUnit oldModulus count i)
  simp only [zmodGeneratorInclude_natCast, map_nsmul]

/-- Absence of a unit entry in a complete printed generator Gram
forces one power of `p` off the exponent of a nondegenerate remainder.
The generator word may be redundant; only surjectivity is used. -/
theorem noUnitGramEntry_implies_lowerExponent
    {A C : Type*} [AddCommGroup A] [CommMonoid C]
    (p a count : ℕ) (hp : p.Prime) (ha : 0 < a)
    (generatorMap :
      (Fin count → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (pairing : A → A → C)
    (hleft : ∀ k : ℕ, ∀ u v,
      pairing (k • u) v = pairing u v ^ k)
    (hdetect : ∀ z : A,
      (∀ i : Fin count,
        pairing z
          (generatorMap
            (groupCopyCyclicUnit (p ^ a) count i)) = 1) →
        z = 0)
    (root : C) (hroot : root ^ (p ^ a) = 1)
    (gram : Fin count → Fin count → ℕ)
    (hgram : ∀ i j : Fin count,
      pairing
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) count i))
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) count j)) =
          root ^ gram i j)
    (hnoUnit : ∀ i j : Fin count,
      ¬ IsUnit (gram i j : ZMod (p ^ a))) :
    ∀ x : A, p ^ (a - 1) • x = 0 := by
  letI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let generator (i : Fin count) :=
    generatorMap (groupCopyCyclicUnit (p ^ a) count i)
  have hkillGenerator (i : Fin count) :
      p ^ (a - 1) • generator i = 0 := by
    by_contra hnonzero
    obtain ⟨j, hfull⟩ :=
      exists_maximal_order_pairing_generator
        p a ha (generator i) generator
        pairing hleft hdetect hnonzero
    have hfullRoot :
        (root ^ gram i j) ^ (p ^ (a - 1)) ≠ 1 := by
      rw [← hgram]
      exact hfull
    exact hnoUnit i j
      (isUnit_primePower_residue_of_rootPower_full_order
        p a hp ha root hroot (gram i j) hfullRoot)
  let lowerHom : A →+ A := {
    toFun := fun x => p ^ (a - 1) • x
    map_zero' := by simp
    map_add' := by
      intro x y
      exact smul_add (p ^ (a - 1)) x y
  }
  have hzero : lowerHom.comp generatorMap = 0 :=
    zmodWordHom_zero_of_basis (p ^ a) count
      (lowerHom.comp generatorMap)
      (by intro i; exact hkillGenerator i)
  intro x
  obtain ⟨coefficients, rfl⟩ := hsurj x
  have h := congrArg
    (fun f : (Fin count → ZMod (p ^ a)) →+ A =>
      f coefficients) hzero
  exact h

/-- After a no-unit Gram test, the same printed generators give a
surjective word over the lower `p^(a-1)` modulus. The next state can
retain their order, even if some become zero or redundant. -/
theorem noUnitGramEntry_has_lowerPresentation
    {A C : Type*} [AddCommGroup A] [CommMonoid C]
    (p a count : ℕ) (hp : p.Prime) (ha : 0 < a)
    (generatorMap :
      (Fin count → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (pairing : A → A → C)
    (hleft : ∀ k : ℕ, ∀ u v,
      pairing (k • u) v = pairing u v ^ k)
    (hdetect : ∀ z : A,
      (∀ i : Fin count,
        pairing z
          (generatorMap
            (groupCopyCyclicUnit (p ^ a) count i)) = 1) →
        z = 0)
    (root : C) (hroot : root ^ (p ^ a) = 1)
    (gram : Fin count → Fin count → ℕ)
    (hgram : ∀ i j : Fin count,
      pairing
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) count i))
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) count j)) =
          root ^ gram i j)
    (hnoUnit : ∀ i j : Fin count,
      ¬ IsUnit (gram i j : ZMod (p ^ a))) :
    ∃ lowerMap :
        (Fin count → ZMod (p ^ (a - 1))) →+ A,
      Function.Surjective lowerMap ∧
      ∀ i : Fin count,
        lowerMap
          (groupCopyCyclicUnit (p ^ (a - 1)) count i) =
          generatorMap
            (groupCopyCyclicUnit (p ^ a) count i) := by
  letI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  letI : NeZero (p ^ (a - 1)) :=
    ⟨pow_ne_zero (a - 1) hp.ne_zero⟩
  let generators (i : Fin count) :=
    generatorMap (groupCopyCyclicUnit (p ^ a) count i)
  have hkill (i : Fin count) :
      p ^ (a - 1) • generators i = 0 :=
    noUnitGramEntry_implies_lowerExponent
      p a count hp ha generatorMap hsurj
      pairing hleft hdetect root hroot gram
      hgram hnoUnit (generators i)
  let lowerMap :=
    zmodPrintedBlockInclude (p ^ (a - 1))
      generators hkill
  refine ⟨lowerMap, ?_, ?_⟩
  · exact lowerExponentPrintedGenerators_surjective
      (p ^ a) (p ^ (a - 1)) count
      generatorMap hsurj hkill
  · intro i
    have hunit :
        groupCopyCyclicUnit (p ^ (a - 1)) count i =
          Pi.single i 1 := by
      funext j
      simp only [groupCopyCyclicUnit, Pi.single_apply]
      by_cases hij : i = j
      · subst j
        rfl
      · have hji : j ≠ i := Ne.symm hij
        simp only [ite_eq_right hij, ite_eq_right hji]
    rw [hunit]
    exact zmodPrintedBlockInclude_single_one
      (p ^ (a - 1)) generators hkill i

end SymPlGH.Core
