module

public import SymPlGH.Core.Finite.FinitePrimaryPrintedGeneratorLift

/-!
# Naturality of the fixed-exponent primary projector

The canonical primary decomposition commutes with every additive
homomorphism between groups killed by the same fixed exponent. This
lets a construction-time CRT scalar be characterized in the small
cyclic group and used on arbitrary Smith solution groups.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators


/-- An additive homomorphism maps each canonical primary component
to the corresponding component. -/
theorem fixedExponent_primary_component_map
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (p : ℕ)
    (x : AddCommGroup.primaryComponent A p) :
    f x.val ∈ AddCommGroup.primaryComponent B p := by
  obtain ⟨k, hk⟩ :=
    AddCommGroup.mem_primaryComponent.mp x.property
  apply AddCommGroup.mem_primaryComponent.mpr
  refine ⟨k, ?_⟩
  rw [← map_nsmul f, hk, map_zero]

/-- The fixed-exponent primary projection commutes with every
additive homomorphism, including quotient and Smith generator maps. -/
theorem fixedExponent_primary_projection_natural
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : ℕ) (he : 0 < e)
    (hkillA : ∀ x : A, e • x = 0)
    (hkillB : ∀ x : B, e • x = 0)
    (f : A →+ B) (p : e.primeFactors)
    (x : A) :
    f ((fixedExponentPrimaryProjection
      e he hkillA p x).val) =
      (fixedExponentPrimaryProjection
        e he hkillB p (f x)).val := by
  classical
  let fromA := fixedExponentPrimaryPiAddEquiv
    e he hkillA
  let fromB := fixedExponentPrimaryPiAddEquiv
    e he hkillB
  let components := fromA.symm x
  let mapped : (q : e.primeFactors) →
      AddCommGroup.primaryComponent B q.val :=
    fun q => ⟨f (components q).val,
      fixedExponent_primary_component_map f q.val
        (components q)⟩
  have hx : (∑ q : e.primeFactors,
      (components q).val) = x := by
    rw [← fixedExponent_primary_piAddEquiv_apply
      e he hkillA components]
    exact fromA.apply_symm_apply x
  have hmap : fromB mapped = f x := by
    calc
      fromB mapped =
          ∑ q : e.primeFactors,
            (mapped q).val :=
        fixedExponent_primary_piAddEquiv_apply
          e he hkillB mapped
      _ = ∑ q : e.primeFactors,
            f (components q).val := rfl
      _ = f (∑ q : e.primeFactors,
            (components q).val) :=
        (map_sum f (fun q : e.primeFactors =>
          (components q).val) Finset.univ).symm
      _ = f x := by rw [hx]
  have hleft : fixedExponentPrimaryProjection
      e he hkillA p x = components p := rfl
  have hright : fixedExponentPrimaryProjection
      e he hkillB p (f x) = mapped p := by
    change (fromB.symm (f x)) p = mapped p
    rw [← hmap, fromB.symm_apply_apply]
  rw [hleft, hright]

/-- A construction-time scalar representing the primary projector.
It is chosen in the fixed cyclic group `ZMod e`, so its value is
bounded by the source exponent and independent of input length. -/
noncomputable def fixedExponentPrimaryProjectionScalar
    (e : ℕ) (he : 0 < e)
    (p : e.primeFactors) : ℕ :=
  letI : NeZero e := ⟨Nat.ne_of_gt he⟩
  let hkill : ∀ z : ZMod e, e • z = 0 :=
    fun z => ZModModule.char_nsmul_eq_zero e z
  ((fixedExponentPrimaryProjection
    e he hkill p (1 : ZMod e)).val).val

/-- The fixed scalar acts as the primary projector on every group
killed by the common exponent. -/
theorem fixedExponent_primary_projection_scalar_apply
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors) (x : A) :
    (fixedExponentPrimaryProjectionScalar
      e he p) • x =
      (fixedExponentPrimaryProjection
        e he hkill p x).val := by
  let : NeZero e := ⟨Nat.ne_of_gt he⟩
  let : Module (ZMod e) A :=
    AddCommGroup.zmodModule hkill
  let hkillE : ∀ z : ZMod e, e • z = 0 :=
    fun z => ZModModule.char_nsmul_eq_zero e z
  let scalar : ZMod e →+ A := {
    toFun := fun z => z • x
    map_zero' := zero_smul _ _
    map_add' := fun u v => add_smul u v x
  }
  let t := fixedExponentPrimaryProjectionScalar
    e he p
  have ht : (t : ZMod e) =
      (fixedExponentPrimaryProjection
        e he hkillE p (1 : ZMod e)).val := by
    exact ZMod.natCast_zmod_val _
  have hnatural :=
    fixedExponent_primary_projection_natural
      e he hkillE hkill scalar p (1 : ZMod e)
  change scalar
      ((fixedExponentPrimaryProjection
        e he hkillE p (1 : ZMod e)).val) =
      (fixedExponentPrimaryProjection
        e he hkill p (scalar 1)).val at hnatural
  rw [← ht] at hnatural
  have hscalarT : scalar (t : ZMod e) =
      (t : ZMod e) • x := rfl
  have hscalarOne : scalar (1 : ZMod e) = x := by
    simp [scalar]
  rw [hscalarT, hscalarOne,
    Nat.cast_smul_eq_nsmul] at hnatural
  exact hnatural

/-- Every primary printed generator is the image of the same fixed
scalar applied to its original common-modulus Smith generator. -/
theorem exists_fixedExponent_primary_generatorWord_scalar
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
        (primaryWord
          (groupCopyCyclicUnit
            (p.val ^ e.factorization p.val)
            width i)).val =
          (fixedExponentPrimaryProjectionScalar
            e he p) •
            word (groupCopyCyclicUnit e width i) := by
  obtain ⟨primaryWord, hsurjPrimary,
      hunit⟩ :=
    exists_fixedExponent_primary_generatorWord
      e he hkill width word hsurj p
  refine ⟨primaryWord, hsurjPrimary, ?_⟩
  intro i
  rw [hunit]
  exact (fixedExponent_primary_projection_scalar_apply
    e he hkill p
    (word (groupCopyCyclicUnit e width i))).symm

end SymPlGH.Core
