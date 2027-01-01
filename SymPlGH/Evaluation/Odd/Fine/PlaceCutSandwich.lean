module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The sandwich by two commuting cuts, and the pins of sandwiched factors (Lemma 15.17)

Lemma 15.17.

If two idempotents `D^L`, `D^R` commute with each other and with `Θ`, then `D Θ = D Θ D` for `D = D^L D^R`
(`Fine.commCut_sandwich`). If the pins are products `F_s = a_(e s).1 b_(e s).2` of two families of orthogonal idempotents
commuting with each other, a factor sandwiched by the pin of its place pair, `a_p b_p C a_p b_p`, is selected by the
pins on both sides at `p`, whatever `C` is (`Fine.pins_select_sandwichFactors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {ι T TL TR Λ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq T] [DecidableEq TL] [DecidableEq TR]

/-- Products of two commuting families of orthogonal idempotents are orthogonal idempotents:
`(a_t b_t) (a_t' b_t') = [t = t'] a_t b_t`. -/
theorem pinProd_mul_pinProd (a : TL → Matrix ι ι ℂ) (b : TR → Matrix ι ι ℂ)
    (ha : ∀ x x', a x * a x' = if x = x' then a x else 0) (hb : ∀ y y', b y * b y' = if y = y' then b y else 0)
    (hab : ∀ x y, a x * b y = b y * a x) (t t' : TL × TR) :
    a t.1 * b t.2 * (a t'.1 * b t'.2) = if t = t' then a t.1 * b t.2 else 0 := by
  have e : a t.1 * b t.2 * (a t'.1 * b t'.2) = a t.1 * a t'.1 * (b t.2 * b t'.2) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (b t.2) (a t'.1), ← hab, Matrix.mul_assoc]
  rw [e, ha, hb]
  by_cases h1 : t.1 = t'.1 <;> by_cases h2 : t.2 = t'.2
  · obtain rfl : t = t' := Prod.ext h1 h2
    simp
  · have hs : t ≠ t' := fun h => h2 (congrArg Prod.snd h)
    simp [h2, hs]
  · have hs : t ≠ t' := fun h => h1 (congrArg Prod.fst h)
    simp [h1, hs]
  · have hs : t ≠ t' := fun h => h1 (congrArg Prod.fst h)
    simp [h1, hs]

/-- **The pins select the sandwiched factors, on both sides** (Lemma 15.17): for pins
`F_s = a_(e s).1 b_(e s).2` and factors `a_p b_p C_λ a_p b_p` at `q = (p, λ)`,
`F_s A_q = [s = e⁻¹ p] A_q = A_q F_s`. -/
theorem pins_select_sandwichFactors (F : T → Matrix ι ι ℂ) (a : TL → Matrix ι ι ℂ) (b : TR → Matrix ι ι ℂ)
    (e : T ≃ TL × TR) (hF : ∀ s, F s = a (e s).1 * b (e s).2)
    (ha : ∀ x x', a x * a x' = if x = x' then a x else 0) (hb : ∀ y y', b y * b y' = if y = y' then b y else 0)
    (hab : ∀ x y, a x * b y = b y * a x) (C : Λ → Matrix ι ι ℂ) :
    (∀ s (q : (TL × TR) × Λ), F s * (a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) =
      if s = e.symm q.1 then a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2) else 0) ∧
    (∀ s (q : (TL × TR) × Λ), (a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) * F s =
      if s = e.symm q.1 then a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2) else 0) := by
  refine ⟨fun s q => ?_, fun s q => ?_⟩
  · have e1 : F s * (a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) =
        a (e s).1 * b (e s).2 * (a q.1.1 * b q.1.2) * C q.2 * (a q.1.1 * b q.1.2) := by
      rw [hF s]
      simp only [Matrix.mul_assoc]
    rw [e1, pinProd_mul_pinProd a b ha hb hab (e s) q.1]
    by_cases h : e s = q.1
    · obtain rfl : s = e.symm q.1 := (Equiv.eq_symm_apply e).mpr h
      simp
    · have h' : ¬ s = e.symm q.1 := fun h' => h ((Equiv.eq_symm_apply e).mp h')
      simp [h, h']
  · have e1 : (a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) * F s =
        a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2 * (a (e s).1 * b (e s).2)) := by
      rw [hF s]
      simp only [Matrix.mul_assoc]
    rw [e1, pinProd_mul_pinProd a b ha hb hab q.1 (e s)]
    by_cases h : q.1 = e s
    · obtain rfl : s = e.symm q.1 := (Equiv.eq_symm_apply e).mpr h.symm
      simp
    · have h' : ¬ s = e.symm q.1 := fun h' => h ((Equiv.eq_symm_apply e).mp h').symm
      simp [h, h']

end SymPlGH.Evaluation.Odd.Fine
