module

public import SymPlGH.Core.Finite.FiniteFixedExponentRadicalQuotientPrimary
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRadicalBridge

/-!
# Circle phases as nondegenerate group-copy source states

The semantic radical quotient is expressed as a Circle-valued
quadratic phase, while the paid prime-power Schur state uses a
complex phase on a top subgroup. These exact coercion lemmas carry
normalization, bicharacter laws, and radical nondegeneracy across
that interface.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]

/-- A normalized Circle phase with biadditive polarization is a
complex group-copy quadratic phase on the top subgroup. -/
theorem groupCopyQuadraticPhase_of_circle
    (q : A → Circle)
    (hzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z) :
    GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => (q x.val : ℂ)) := by
  constructor
  · simpa using congrArg (fun z : Circle => (z : ℂ)) hzero
  · intro x
    exact Circle.norm_coe _
  · intro x y z
    simpa [groupCopyPolarization, groupPolar] using
      congrArg (fun t : Circle => (t : ℂ))
        (hleft x.val y.val z.val)
  · intro x y z
    simpa [groupCopyPolarization, groupPolar] using
      congrArg (fun t : Circle => (t : ℂ))
        (hright x.val y.val z.val)

/-- Detection by the Circle polarization makes the corresponding
complex group-copy radical on the top subgroup trivial. -/
theorem groupCopyQuadraticPhase_of_circle_radical_eq_bot
    (q : A → Circle)
    (hzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (hdetect : ∀ x : A,
      (∀ y : A, groupPolar q x y = 1) → x = 0) :
    (groupCopyQuadraticPhase_of_circle
      q hzero hleft hright).radical = ⊥ := by
  let hphase := groupCopyQuadraticPhase_of_circle
    q hzero hleft hright
  apply le_antisymm
  · intro x hx
    have hxzero : x.val = 0 := by
      apply hdetect x.val
      intro y
      have h := hx
        (⟨y, trivial⟩ : (⊤ : AddSubgroup A))
      apply Circle.coe_injective
      simpa [hphase, groupCopyCirclePhase_coe,
        groupCopyPolarization, groupPolar] using
        congrArg
          (fun z : Circle => (z : ℂ)) h
    simpa only [AddSubgroup.mem_bot] using
      Subtype.ext hxzero
  · exact bot_le

/-- The nondegenerate primary restriction supplied by the radical
quotient theorem has exactly the complex phase and trivial radical
required by the physical Schur source state. -/
theorem fixedExponent_primary_circle_source_phase
    (e : ℕ) (p : e.primeFactors)
    (q : A → Circle)
    (hzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (hdetect : ∀ v :
      AddCommGroup.primaryComponent A p.val,
        (∀ w : AddCommGroup.primaryComponent A p.val,
          groupPolar q v.val w.val = 1) → v = 0) :
    let B := AddCommGroup.primaryComponent A p.val
    let qPrimary : B → Circle := fun x => q x.val
    ∃ hphase : GroupCopyQuadraticPhase
        (⊤ : AddSubgroup B)
        (fun x => (qPrimary x.val : ℂ)),
      hphase.radical = ⊥ := by
  let B := AddCommGroup.primaryComponent A p.val
  let qPrimary : B → Circle := fun x => q x.val
  have hprimaryZero : qPrimary 0 = 1 := by
    simpa [qPrimary] using hzero
  have hprimaryLeft : ∀ x y z : B,
      groupPolar qPrimary (x + y) z =
        groupPolar qPrimary x z *
          groupPolar qPrimary y z := by
    intro x y z
    simpa [qPrimary, groupPolar] using
      hleft x.val y.val z.val
  have hprimaryRight : ∀ x y z : B,
      groupPolar qPrimary x (y + z) =
        groupPolar qPrimary x y *
          groupPolar qPrimary x z := by
    intro x y z
    simpa [qPrimary, groupPolar] using
      hright x.val y.val z.val
  have hprimaryDetect : ∀ x : B,
      (∀ y : B, groupPolar qPrimary x y = 1) → x = 0 := by
    intro x hx
    apply hdetect x
    intro y
    simpa [qPrimary, groupPolar] using hx y
  let hphase := groupCopyQuadraticPhase_of_circle
    qPrimary hprimaryZero hprimaryLeft hprimaryRight
  exact ⟨hphase,
    groupCopyQuadraticPhase_of_circle_radical_eq_bot
      qPrimary hprimaryZero hprimaryLeft hprimaryRight
      hprimaryDetect⟩

/-- The physical complex polarization of a descended Circle phase
is exactly the source polarization on any chosen lifts. -/
theorem groupCopyQuadraticPhase_quotient_polar
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun z => phase z.val))
    (R : AddSubgroup A)
    (qbar : A ⧸ R → Circle)
    (hdesc : ∀ x : A,
      qbar ((QuotientAddGroup.mk' R) x) =
        groupCopyCirclePhase hphase.norm_one
          ⟨x, trivial⟩)
    (x y : A) :
    groupCopyPolarization
        (⊤ : AddSubgroup (A ⧸ R))
        (fun z => (qbar z.val : ℂ))
        ⟨(QuotientAddGroup.mk' R) x, trivial⟩
        ⟨(QuotientAddGroup.mk' R) y, trivial⟩ =
      groupCopyPolarization
        (⊤ : AddSubgroup A) (fun z => phase z.val)
        ⟨x, trivial⟩ ⟨y, trivial⟩ := by
  change
    (qbar ((QuotientAddGroup.mk' R) (x + y)) : ℂ) /
      ((qbar ((QuotientAddGroup.mk' R) x) : ℂ) *
        (qbar ((QuotientAddGroup.mk' R) y) : ℂ)) =
      phase (x + y) / (phase x * phase y)
  rw [hdesc (x + y), hdesc x, hdesc y]
  simp only [groupCopyCirclePhase_coe]

/-- The descended phase retains the exact complex value on every
source lift, including scalar multiples of Smith generators. -/
theorem groupCopyQuadraticPhase_quotient_phase
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun z => phase z.val))
    (R : AddSubgroup A)
    (qbar : A ⧸ R → Circle)
    (hdesc : ∀ x : A,
      qbar ((QuotientAddGroup.mk' R) x) =
        groupCopyCirclePhase hphase.norm_one
          ⟨x, trivial⟩)
    (x : A) :
    (qbar ((QuotientAddGroup.mk' R) x) : ℂ) =
      phase x := by
  simpa only [groupCopyCirclePhase_coe] using
    congrArg (fun z : Circle => (z : ℂ)) (hdesc x)

/-- Restricting a quotient phase to a primary subgroup preserves its
complex polarization at the same two elements. -/
theorem groupCopyQuadraticPhase_primary_polar
    (e : ℕ) (p : e.primeFactors)
    (q : A → Circle)
    (x y : AddCommGroup.primaryComponent A p.val) :
    groupCopyPolarization
        (⊤ : AddSubgroup
          (AddCommGroup.primaryComponent A p.val))
        (fun z => (q z.val.val : ℂ))
        ⟨x, trivial⟩ ⟨y, trivial⟩ =
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun z => (q z.val : ℂ))
        ⟨x.val, trivial⟩ ⟨y.val, trivial⟩ := by
  simp [groupCopyPolarization]

end SymPlGH.Core
