module

public import SymPlGH.Core.Finite.FiniteGroupQuadraticRadical
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Factoring a quadratic sum through its radical

When the radical character is trivial, the phase descends to the
quotient and the original sum is exactly the radical cardinality
times the quotient sum. This does not evaluate the nondegenerate
quotient sum or provide a polynomial-time decomposition.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]

private def quotientFiberEquiv (R : AddSubgroup A) (a : A) :
    {x : A // (QuotientAddGroup.mk' R) x = (QuotientAddGroup.mk' R) a} ≃ R where
  toFun x := ⟨x.val - a, by
    have heq : (x.val : A ⧸ R) = (a : A ⧸ R) := by
      simpa using x.property
    exact QuotientAddGroup.eq_iff_sub_mem.mp heq⟩
  invFun r := ⟨a + r.val, by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa only [add_sub_cancel_left] using r.property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    dsimp
    abel
  right_inv := by
    intro r
    apply Subtype.ext
    dsimp
    abel

/-- Every fibre of the quotient map has exactly the size of its
kernel subgroup. -/
theorem groupQuotient_fiber_card [Fintype A]
    (R : AddSubgroup A) [Fintype R] (c : A ⧸ R) :
    Fintype.card {x : A // (QuotientAddGroup.mk' R) x = c} =
      Fintype.card R := by
  classical
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective R c
  exact Fintype.card_congr (quotientFiberEquiv R a)

/-- A radical-trivial phase is constant on each quotient fibre. -/
theorem groupQuadraticRadical_phase_eq_of_quotient_eq
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (htrivial : ∀ r ∈ groupQuadraticRadical q hqzero hleft,
      q r = 1)
    {a b : A}
    (hab : (QuotientAddGroup.mk' (groupQuadraticRadical q hqzero hleft)) a =
      (QuotientAddGroup.mk' (groupQuadraticRadical q hqzero hleft)) b) :
    q a = q b := by
  let R := groupQuadraticRadical q hqzero hleft
  have hmem : a - b ∈ R :=
    QuotientAddGroup.eq_iff_sub_mem.mp (by simpa [R] using hab)
  have hphase := groupQuadraticRadical_phase_add
    q hqzero hleft hmem b
  have harg : b + (a - b) = a := by abel
  rw [harg, htrivial (a - b) hmem, mul_one] at hphase
  exact hphase

/-- The exact descended phase exists once its radical character is
trivial. The chosen representative is only an implementation of a
well-defined function, not part of a recognition algorithm. -/
theorem groupQuadraticRadical_exists_quotientPhase
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (htrivial : ∀ r ∈ groupQuadraticRadical q hqzero hleft,
      q r = 1) :
    ∃ qbar : A ⧸ groupQuadraticRadical q hqzero hleft → Circle,
      ∀ a : A,
        qbar ((QuotientAddGroup.mk' (groupQuadraticRadical q hqzero hleft)) a) = q a := by
  classical
  let R := groupQuadraticRadical q hqzero hleft
  let qbar : A ⧸ R → Circle := fun c =>
    q (Classical.choose (QuotientAddGroup.mk'_surjective R c))
  refine ⟨qbar, ?_⟩
  intro a
  apply groupQuadraticRadical_phase_eq_of_quotient_eq
    q hqzero hleft htrivial
  simpa [R] using
    (Classical.choose_spec
      (QuotientAddGroup.mk'_surjective R ((QuotientAddGroup.mk' R) a)))

/-- Polarization commutes exactly with passage to a quotient when
the phase has descended. -/
theorem groupQuotient_phase_polar
    (R : AddSubgroup A) (q : A → Circle)
    (qbar : A ⧸ R → Circle)
    (hdesc : ∀ a : A, qbar ((QuotientAddGroup.mk' R) a) = q a)
    (a b : A) :
    groupPolar qbar ((QuotientAddGroup.mk' R) a)
      ((QuotientAddGroup.mk' R) b) = groupPolar q a b := by
  simp only [groupPolar, ← map_add, hdesc]

/-- The descended phase retains the quadratic bicharacter law on
both quotient coordinates. -/
theorem groupQuotient_phase_quadratic
    (R : AddSubgroup A) (q : A → Circle)
    (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (qbar : A ⧸ R → Circle)
    (hdesc : ∀ a : A, qbar ((QuotientAddGroup.mk' R) a) = q a) :
    qbar 0 = 1 ∧
      (∀ x y z,
        groupPolar qbar (x + y) z =
          groupPolar qbar x z * groupPolar qbar y z) ∧
      (∀ x y z,
        groupPolar qbar x (y + z) =
          groupPolar qbar x y * groupPolar qbar x z) := by
  have hzero : qbar 0 = 1 := by
    simpa using (hdesc 0).trans hqzero
  refine ⟨hzero, ?_, ?_⟩
  · intro x y z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective R x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective R y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective R z
    rw [← map_add, groupQuotient_phase_polar R q qbar hdesc,
      groupQuotient_phase_polar R q qbar hdesc,
      groupQuotient_phase_polar R q qbar hdesc]
    exact hleft a b c
  · intro x y z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective R x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective R y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective R z
    rw [← map_add, groupQuotient_phase_polar R q qbar hdesc,
      groupQuotient_phase_polar R q qbar hdesc,
      groupQuotient_phase_polar R q qbar hdesc]
    exact hright a b c

/-- Quotienting by the full radical leaves a phase whose
polarization has zero radical. -/
theorem groupQuadraticRadical_quotient_eq_bot
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (qbar : A ⧸ groupQuadraticRadical q hqzero hleft → Circle)
    (hdesc : ∀ a : A,
      qbar ((QuotientAddGroup.mk' (groupQuadraticRadical q hqzero hleft)) a) = q a)
    (hqbarzero : qbar 0 = 1)
    (hqbarleft : ∀ x y z,
      groupPolar qbar (x + y) z =
        groupPolar qbar x z * groupPolar qbar y z) :
    groupQuadraticRadical qbar hqbarzero hqbarleft = ⊥ := by
  let R := groupQuadraticRadical q hqzero hleft
  apply le_antisymm _ bot_le
  intro c hc
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective R c
  have ha : a ∈ R := by
    intro b
    have hb := hc ((QuotientAddGroup.mk' R) b)
    simpa only [groupQuotient_phase_polar R q qbar hdesc] using hb
  rw [AddSubgroup.mem_bot]
  exact QuotientAddGroup.eq_zero_iff a |>.mpr ha

/-- Fibre counting alone gives the exact scalar factor in any
quotient-constant sum. -/
theorem groupQuotient_sum_eq_card_mul [Fintype A]
    (R : AddSubgroup A) [Fintype R] [Fintype (A ⧸ R)]
    (q : A → Circle) (qbar : A ⧸ R → Circle)
    (hdesc : ∀ a : A, qbar ((QuotientAddGroup.mk' R) a) = q a) :
    (∑ a : A, (q a : ℂ)) =
      (Fintype.card R : ℂ) * ∑ c : A ⧸ R, (qbar c : ℂ) := by
  classical
  rw [← Fintype.sum_fiberwise (QuotientAddGroup.mk' R) (fun a : A => (q a : ℂ))]
  simp_rw [← hdesc]
  have hinner (c : A ⧸ R) :
      (∑ x : {a : A // (QuotientAddGroup.mk' R) a = c},
        (qbar ((QuotientAddGroup.mk' R) x.val) : ℂ)) =
        (Fintype.card R : ℂ) * (qbar c : ℂ) := by
    calc
      _ = ∑ _x : {a : A // (QuotientAddGroup.mk' R) a = c},
          (qbar c : ℂ) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [x.property]
      _ = (Fintype.card R : ℂ) * (qbar c : ℂ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [groupQuotient_fiber_card R c]
  calc
    (∑ c : A ⧸ R,
      ∑ x : {a : A // (QuotientAddGroup.mk' R) a = c},
        (qbar ((QuotientAddGroup.mk' R) x.val) : ℂ)) =
          ∑ c : A ⧸ R, (Fintype.card R : ℂ) * (qbar c : ℂ) := by
            apply Finset.sum_congr rfl
            intro c _
            exact hinner c
    _ = (Fintype.card R : ℂ) * ∑ c : A ⧸ R, (qbar c : ℂ) := by
      rw [Finset.mul_sum]

/-- Radical-triviality gives the exact quotient factorization of the
quadratic sum, including its complex phase. -/
theorem groupQuadraticSum_eq_radical_card_mul_quotient
    [Fintype A]
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    [Fintype (groupQuadraticRadical q hqzero hleft)]
    [Fintype (A ⧸ groupQuadraticRadical q hqzero hleft)]
    (htrivial : ∀ r ∈ groupQuadraticRadical q hqzero hleft,
      q r = 1) :
    ∃ qbar : A ⧸ groupQuadraticRadical q hqzero hleft → Circle,
      (∀ a : A,
        qbar ((QuotientAddGroup.mk' (groupQuadraticRadical q hqzero hleft)) a) = q a) ∧
      (∑ a : A, (q a : ℂ)) =
        (Fintype.card (groupQuadraticRadical q hqzero hleft) : ℂ) *
          ∑ c, (qbar c : ℂ) := by
  obtain ⟨qbar, hdesc⟩ :=
    groupQuadraticRadical_exists_quotientPhase q hqzero hleft htrivial
  exact ⟨qbar, hdesc,
    groupQuotient_sum_eq_card_mul
      (groupQuadraticRadical q hqzero hleft) q qbar hdesc⟩

end SymPlGH.Core
