module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourcePhysicalState
public import SymPlGH.Core.Finite.FinitePrimaryPrimitiveRootCharacterResidue

/-!
# Nondegeneracy after a unit source Gram block

The orthogonal kernel of a selected unit Gram block inherits a
trivial quadratic polar radical. This is the induction invariant
needed to descend the prime-power modulus when the physical selector
finds no more unit entries.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open scoped Classical Matrix

/-- Restricting a quadratic phase on a subgroup to the whole of the kernel subgroup gives a
    quadratic phase. -/
theorem GroupCopyQuadraticPhase.restrict_top_kernel
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {phase : A → ℂ}
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (projection : A →+ B) :
    GroupCopyQuadraticPhase
      (⊤ : AddSubgroup projection.ker)
      (fun x => phase x.val.val) := by
  let lift : (⊤ : AddSubgroup projection.ker) →+
      (⊤ : AddSubgroup A) :=
    (AddSubgroup.topEquiv.symm.toAddMonoidHom).comp
      (projection.ker.subtype.comp
        AddSubgroup.topEquiv.toAddMonoidHom)
  exact hphase.comp lift

/-- A unit Gram matrix has trivial radical on its kernel. -/
theorem GroupCopyQuadraticPhase.unitGram_kernel_radical_eq_bot
    {A : Type*} [AddCommGroup A]
    {phase : A → ℂ}
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (hzeroRadical : hphase.radical = ⊥)
    (m : ℕ) (hm : 0 < m) (root : ℂ)
    {r : ℕ} (selected : Fin r → A)
    (includeBlock : (Fin r → ZMod m) →+ A)
    (hinclude : ∀ j,
      includeBlock (Pi.single j 1) = selected j)
    (projection : A →+ (Fin r → ZMod m))
    (hpair : ∀ x i,
      root ^ (projection x i).val =
        groupCopyPolarization
          (⊤ : AddSubgroup A)
          (fun z => phase z.val)
          ⟨x, trivial⟩ ⟨selected i, trivial⟩)
    (gram : Matrix (Fin r) (Fin r) (ZMod m))
    (hunit : IsUnit gram)
    (hgramLaw : ∀ coefficients,
      projection (includeBlock coefficients) =
        gram *ᵥ coefficients) :
    (GroupCopyQuadraticPhase.restrict_top_kernel
      hphase projection).radical = ⊥ := by
  let pairing : A → A → ℂ := fun x y =>
    groupCopyPolarization
      (⊤ : AddSubgroup A)
      (fun z => phase z.val)
      ⟨x, trivial⟩ ⟨y, trivial⟩
  have hphaseZero : phase (0 : A) = 1 :=
    hphase.at_zero
  have hzeroRight : ∀ x, pairing x 0 = 1 := by
    intro x
    have hx : phase x ≠ 0 :=
      hphase.ne_zero ⟨x, trivial⟩
    simp [pairing, groupCopyPolarization,
      hphaseZero, hx]
  have haddRight : ∀ x y z,
      pairing x (y + z) =
        pairing x y * pairing x z := by
    intro x y z
    exact hphase.polar_add_right
      ⟨x, trivial⟩ ⟨y, trivial⟩ ⟨z, trivial⟩
  have hdetect : ∀ v : A,
      (∀ w : A, pairing v w = 1) → v = 0 := by
    intro v hv
    have hmem :
        (⟨v, trivial⟩ : (⊤ : AddSubgroup A)) ∈
          hphase.radical := by
      apply (hphase.mem_radical_iff_polar _).2
      intro w
      exact hv w.val
    rw [hzeroRadical] at hmem
    have hz := (AddSubgroup.mem_bot).mp hmem
    exact congrArg Subtype.val hz
  have hkernelDetect :=
    unitGram_residue_kernel_nondegenerate
      m hm root selected includeBlock hinclude
      projection pairing hzeroRight haddRight
      hpair gram hunit hgramLaw hdetect
  let hnext := GroupCopyQuadraticPhase.restrict_top_kernel
    hphase projection
  apply le_antisymm
  · intro v hv
    have hvPolar := (hnext.mem_radical_iff_polar v).1 hv
    have hvKernel : ∀ w : projection.ker,
        pairing v.val.val w.val = 1 := by
      intro w
      exact hvPolar ⟨w, trivial⟩
    have hv0 : v.val = 0 :=
      hkernelDetect v.val hvKernel
    have hv0Top : v = 0 :=
      Subtype.ext hv0
    simpa only [hv0Top] using
      (zero_mem (⊥ : AddSubgroup
        (⊤ : AddSubgroup projection.ker)))
  · exact bot_le

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
