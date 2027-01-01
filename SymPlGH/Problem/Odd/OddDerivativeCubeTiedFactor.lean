module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedSupport

/-!
# Factoring the mixed cube through its retained support

The odd chart and the retained chart keep their own pins. Only the
retained chart carries the five equalities, so the retained factor
is the exact support count and the odd affine sum is unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Corner)
open scoped Classical BigOperators ComplexConjugate

variable {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]

omit [Fintype A] [Fintype X] [DecidableEq X] in
/-- A product of source marks reads as the product of their two
six-corner factors, before imposing any support. -/
theorem signedCornerField_prod (f : A → ℂ) (g : X → ℂ) (y : Corner → A × X) :
    signedCornerField (fun p => f p.1 * g p.2) y =
      signedCornerField f (Prod.fst ∘ y) * signedCornerField g (Prod.snd ∘ y) := by
  simp only [signedCornerField,Function.comp_apply,map_mul]
  ring

/-- The two charts factor with arbitrary constraints on the odd
part and the actual five equalities on the retained part. -/
theorem sum_mixedCornerFields_eq_supportCard
    (f : A → ℂ) (g : X → ℂ) (support : Finset X) (accept : (Corner → A) → Prop)
    (x y : X) (unit : ∀ z ∈ support, ‖g z‖ = 1) (zero : ∀ z ∉ support, g z = 0) :
    (∑ s : Corner → A × X, if accept (Prod.fst ∘ s) ∧ (s 0).2 = x ∧ (s 4).2 = y ∧ TiedCorners (Prod.snd ∘ s)
      then signedCornerField (fun p => f p.1 * g p.2) s else 0) =
      (support.card : ℂ) * ∑ a : Corner → A, if accept a then signedCornerField f a else 0 := by
  let oddTerm (a : Corner → A) := if accept a then signedCornerField f a else 0
  let part (s : Corner → X) := if s 0 = x ∧ s 4 = y ∧ TiedCorners s then signedCornerField g s else 0
  let e := Equiv.arrowProdEquivProdArrow Corner (fun _ => A) (fun _ => X)
  have splits (s : Corner → A × X) :
      (if accept (Prod.fst ∘ s) ∧ (s 0).2 = x ∧ (s 4).2 = y ∧ TiedCorners (Prod.snd ∘ s)
        then signedCornerField (fun p => f p.1 * g p.2) s else 0) =
        oddTerm (e s).1 * part (e s).2 := by
    rw [signedCornerField_prod]
    change _ = oddTerm (Prod.fst ∘ s) * part (Prod.snd ∘ s)
    by_cases h : accept (Prod.fst ∘ s)
    · by_cases tied : (s 0).2 = x ∧ (s 4).2 = y ∧ TiedCorners (Prod.snd ∘ s)
      · simp [oddTerm,part,h,tied]
      · simp [oddTerm,part,h,tied]
    · simp [oddTerm,part,h]
  simp only [splits]
  rw [e.sum_comp (fun p => oddTerm p.1 * part p.2),Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [show (∑ s : Corner → X, part s) = (support.card : ℂ) from
    sum_tiedCornerFields_eq_supportCard g support x y unit zero,mul_comm]

end SymPlGH.TwoSorted.DerivativeCube.Tied
