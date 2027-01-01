module

public import SymPlGH.Core.Finite.FiniteFixedExponentPrimaryProduct
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Printed generator lifts on fixed primary components

A surjective Smith word over one common modulus remains surjective
after projecting its named generators to a primary component and
reducing coefficients to that component's fixed prime power. The
number of generators is unchanged; no enumeration of the component
carrier is used.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- Express a printed `ZMod` word as the sum of its named generator
images with canonical natural coefficients. -/
theorem zmodGeneratorWord_eq_sum
    {A : Type*} [AddCommGroup A]
    (modulus width : ℕ) [NeZero modulus]
    (word : (Fin width → ZMod modulus) →+ A)
    (coefficients : Fin width → ZMod modulus) :
    word coefficients =
      ∑ i : Fin width,
        (coefficients i).val •
          word (groupCopyCyclicUnit modulus width i) := by
  classical
  have hcoeff : coefficients =
      ∑ i : Fin width,
        (coefficients i).val •
          groupCopyCyclicUnit modulus width i := by
    calc
      coefficients = ∑ i : Fin width,
          (coefficients i) •
            groupCopyCyclicUnit modulus width i :=
        pi_eq_sum_univ coefficients
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ZMod.natCast_zmod_val (coefficients i)]
        funext coordinate
        simp [groupCopyCyclicUnit, ZMod.cast_id]
  conv_lhs => rw [hcoeff]
  simp only [map_sum, map_nsmul]

/-- The canonical `ZMod m` linear combination of the images of an
existing Smith generator list. -/
noncomputable def reducedModulusGeneratorWord
    {A : Type*} [AddCommGroup A]
    (oldModulus newModulus width : ℕ)
    (oldWord :
      (Fin width → ZMod oldModulus) →+ A)
    (hkill : ∀ x : A, newModulus • x = 0) :
    (Fin width → ZMod newModulus) →+ A := by
  letI : Module (ZMod newModulus) A :=
    AddCommGroup.zmodModule hkill
  exact (Fintype.linearCombination (ZMod newModulus)
    (fun i => oldWord
      (groupCopyCyclicUnit oldModulus width i))).toAddMonoidHom

/-- If `newModulus` kills `A`, the reduced generator word sends the `i`-th unit vector modulo
    `newModulus` to the old word of the `i`-th unit vector modulo `oldModulus`. -/
@[simp] theorem reducedModulusGeneratorWord_unit
    {A : Type*} [AddCommGroup A]
    (oldModulus newModulus width : ℕ)
    (oldWord :
      (Fin width → ZMod oldModulus) →+ A)
    (hkill : ∀ x : A, newModulus • x = 0)
    (i : Fin width) :
    reducedModulusGeneratorWord
        oldModulus newModulus width oldWord hkill
        (groupCopyCyclicUnit newModulus width i) =
      oldWord
        (groupCopyCyclicUnit oldModulus width i) := by
  classical
  letI : Module (ZMod newModulus) A :=
    AddCommGroup.zmodModule hkill
  simp [reducedModulusGeneratorWord,
    Fintype.linearCombination_apply,
    groupCopyCyclicUnit]

/-- Reducing the coefficient modulus preserves surjectivity when
the target is killed by the new modulus. -/
theorem reducedModulusGeneratorWord_surjective
    {A : Type*} [AddCommGroup A]
    (oldModulus newModulus width : ℕ)
    [NeZero oldModulus] [NeZero newModulus]
    (oldWord :
      (Fin width → ZMod oldModulus) →+ A)
    (hsurj : Function.Surjective oldWord)
    (hkill : ∀ x : A, newModulus • x = 0) :
    Function.Surjective
      (reducedModulusGeneratorWord
        oldModulus newModulus width oldWord hkill) := by
  classical
  letI : Module (ZMod newModulus) A :=
    AddCommGroup.zmodModule hkill
  intro x
  obtain ⟨coefficients, rfl⟩ := hsurj x
  refine ⟨fun i => ((coefficients i).val :
      ZMod newModulus), ?_⟩
  calc
    reducedModulusGeneratorWord
        oldModulus newModulus width oldWord hkill
        (fun i => ((coefficients i).val :
          ZMod newModulus)) =
      ∑ i : Fin width,
        ((coefficients i).val : ZMod newModulus) •
          oldWord
        (groupCopyCyclicUnit oldModulus width i) := by
      simpa only [reducedModulusGeneratorWord,
        LinearMap.toAddMonoidHom_coe] using
        (Fintype.linearCombination_apply
          (ZMod newModulus)
          (fun i => oldWord
            (groupCopyCyclicUnit oldModulus width i))
          (fun i => ((coefficients i).val :
            ZMod newModulus)))
    _ = ∑ i : Fin width,
        (coefficients i).val •
          oldWord
            (groupCopyCyclicUnit oldModulus width i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.cast_smul_eq_nsmul
        (ZMod newModulus) (coefficients i).val _
    _ = oldWord coefficients :=
      (zmodGeneratorWord_eq_sum
        oldModulus width oldWord coefficients).symm

/-- Projection from a fixed exponent group to one canonical primary
component, defined by the product decomposition. -/
noncomputable def fixedExponentPrimaryProjection
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors) :
    A →+ AddCommGroup.primaryComponent A p.val :=
  (Pi.evalAddMonoidHom
    (fun q : e.primeFactors =>
      AddCommGroup.primaryComponent A q.val)
    p).comp
      (fixedExponentPrimaryPiAddEquiv
        e he hkill).symm.toAddMonoidHom

/-- The fixed-exponent primary projection is onto. -/
theorem fixedExponent_primary_projection_surjective
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors) :
    Function.Surjective
      (fixedExponentPrimaryProjection
        e he hkill p) := by
  classical
  intro x
  refine ⟨fixedExponentPrimaryPiAddEquiv
    e he hkill (Pi.single p x), ?_⟩
  change
    ((fixedExponentPrimaryPiAddEquiv e he hkill).symm
      ((fixedExponentPrimaryPiAddEquiv e he hkill)
        (Pi.single p x))) p = x
  rw [AddEquiv.symm_apply_apply]
  simp

/-- A canonical primary component is killed by its fixed prime-power
factor of the common exponent. -/
theorem fixedExponent_primary_component_killed_self
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors) :
    ∀ x : AddCommGroup.primaryComponent A p.val,
      (p.val ^ e.factorization p.val) • x = 0 := by
  intro x
  let y :=
    (fixedExponentPrimaryComponentEquiv
      e he hkill p).symm x
  have hy := fixedExponent_primary_component_killed
    e p y
  have hval : y.val = x.val := rfl
  apply Subtype.ext
  change (p.val ^ e.factorization p.val) • x.val = 0
  simpa only [hval] using hy

/-- The official common-modulus Smith generator lift supplies a
surjective word on every canonical primary factor with exactly the
same printed generator count. -/
theorem exists_fixedExponent_primary_generatorWord
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (width : ℕ)
    (word : (Fin width → ZMod e) →+ A)
    (hsurj : Function.Surjective word)
    (p : e.primeFactors) :
    ∃ primaryWord :
        (Fin width →
          ZMod (p.val ^ e.factorization p.val)) →+
            AddCommGroup.primaryComponent A p.val,
      Function.Surjective primaryWord ∧
      ∀ i : Fin width,
        primaryWord
          (groupCopyCyclicUnit
            (p.val ^ e.factorization p.val)
            width i) =
          fixedExponentPrimaryProjection
            e he hkill p
              (word (groupCopyCyclicUnit e width i)) := by
  letI : NeZero e := ⟨Nat.ne_of_gt he⟩
  letI : NeZero (p.val ^ e.factorization p.val) :=
    ⟨pow_ne_zero _
      (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let projected :=
    (fixedExponentPrimaryProjection
      e he hkill p).comp word
  have hprojected : Function.Surjective projected :=
    (fixedExponent_primary_projection_surjective
      e he hkill p).comp hsurj
  let primaryWord := reducedModulusGeneratorWord
    e (p.val ^ e.factorization p.val)
    width projected
    (fixedExponent_primary_component_killed_self
      e he hkill p)
  refine ⟨primaryWord, ?_, ?_⟩
  · exact reducedModulusGeneratorWord_surjective
      e (p.val ^ e.factorization p.val)
      width projected hprojected
      (fixedExponent_primary_component_killed_self
        e he hkill p)
  · intro i
    exact reducedModulusGeneratorWord_unit
      e (p.val ^ e.factorization p.val)
      width projected
      (fixedExponent_primary_component_killed_self
        e he hkill p) i

end SymPlGH.Core
