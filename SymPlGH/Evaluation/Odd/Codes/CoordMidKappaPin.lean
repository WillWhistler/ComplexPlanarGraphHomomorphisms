module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar
/-!
# The collapsed product from the product at the cut pin (Lemma 15.17)

Lemma 15.17 (the product; one position at both ends of a letter), Lemma 15.17.

`coordMidKappa_of_mul_range` asks the passage `P` to restrict to the code passage at every pair of pins. The form
carries the cut `[v'₀ = t₀] [w₁₀ = t₀]`, so the restriction is needed only at the cut pin
(`coordMidKappa_of_mul_pin`): on the rows of the isometry at `t₀`, where the code is literal for the passage of the
pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {Pt A₁ A₂ H : Type} [Fintype Pt] [DecidableEq Pt] [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
  [DecidableEq A₂] [Fintype H]

/-- **The collapsed product at the cut pin from the product on the range of the code, with the passage
restricting to the code at the cut pin only** (Lemma 15.17): the premise `hκ` of `coordMidAct_of_pinForm`. -/
theorem coordMidKappa_of_mul_pin (i : Matrix (Pt × (A₁ × A₂)) H ℂ) (m : Matrix H (H × H) ℂ)
    (M : Matrix (Pt × (A₁ × A₂)) ((Pt × (A₁ × A₂)) × (Pt × (A₁ × A₂))) ℂ)
    (P : Matrix ((Pt × (A₁ × A₂)) × (Pt × (A₁ × A₂))) ((Pt × (A₁ × A₂)) × (Pt × (A₁ × A₂))) ℂ)
    (q : Matrix ((Pt × (A₁ × A₂)) × H) (H × (Pt × (A₁ × A₂))) ℂ)
    (μ₁ : Matrix A₁ (A₁ × A₁) ℂ) (μ₂ : Matrix A₂ (A₂ × A₂) ℂ) (t₀ : Pt)
    (hM : ∀ (x : (Pt × (A₁ × A₂))) (y₁ y₂ : H), ∑ g : H, m g (y₁, y₂) * i x g =
      ∑ v : (Pt × (A₁ × A₂)), ∑ w : (Pt × (A₁ × A₂)), i v y₁ * i w y₂ * M x (v, w))
    (hMt : ∀ (c : A₁) (d : A₂) (y₁ y₂ : H), ∑ v : (Pt × (A₁ × A₂)), ∑ w : (Pt × (A₁ × A₂)),
      i v y₁ * i w y₂ * M (t₀, (c, d)) (v, w) =
      ∑ v : (Pt × (A₁ × A₂)), ∑ w : (Pt × (A₁ × A₂)), i v y₁ * i w y₂ *
      ∑ v' : (Pt × (A₁ × A₂)), ∑ w₁ : (Pt × (A₁ × A₂)), P (w₁, v') (v, w) *
      ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) * μ₂ d (v'.2.2, w₁.2.2)))
    (hq : ∀ (a b : A₁ × A₂) (y₁ : H) (w : (Pt × (A₁ × A₂))),
      ∑ v : (Pt × (A₁ × A₂)), i v y₁ * P ((t₀, a), (t₀, b)) (v, w) = ∑ y : H, q ((t₀, a), y) (y₁, w) * i (t₀, b) y)
    (y₁ y₂ : H) (c : A₁) (d : A₂) :
    ∑ t : Pt, ∑ a : A₁, (if t = t₀ then (if c = a then (1 : ℂ) else 0) else 0) *
        (∑ g : H, m g (y₁, y₂) * i (t, (a, d)) g) =
      ∑ y : H, ∑ v : (Pt × (A₁ × A₂)), ∑ w : (Pt × (A₁ × A₂)), ∑ w₁ : (Pt × (A₁ × A₂)),
        i v y * i w y₂ * q (w₁, y) (y₁, w) *
        ∑ a' : A₁, ∑ a'' : A₁, (if v.1 = t₀ then (if a' = v.2.1 then (1 : ℂ) else 0) else 0) *
          (if w₁.1 = t₀ then (if a'' = w₁.2.1 then (1 : ℂ) else 0) else 0) * μ₁ c (a'', a') * μ₂ d (v.2.2, w₁.2.2) := by
  -- the left side is the product at `(t₀, (c, d))`
  have hL : ∑ t, ∑ a, (if t = t₀ then (if c = a then (1 : ℂ) else 0) else 0) *
      (∑ g, m g (y₁, y₂) * i (t, (a, d)) g) = ∑ g, m g (y₁, y₂) * i (t₀, (c, d)) g := by
    rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => by simp [ht]) (by simp)]
    rw [Finset.sum_eq_single c (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp
  have hR : ∀ (v w₁ : Pt × (A₁ × A₂)), ∑ a' : A₁, ∑ a'' : A₁,
      (if v.1 = t₀ then (if a' = v.2.1 then (1 : ℂ) else 0) else 0) *
      (if w₁.1 = t₀ then (if a'' = w₁.2.1 then (1 : ℂ) else 0) else 0) * μ₁ c (a'', a') * μ₂ d (v.2.2, w₁.2.2) =
      (if v.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v.2.1) * μ₂ d (v.2.2, w₁.2.2) := by
    intro v w₁
    rw [Finset.sum_eq_single v.2.1 (fun a _ ha => Finset.sum_eq_zero fun a'' _ => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single w₁.2.1 (fun a _ ha => by simp [ha]) (by simp)]
    simp
  rw [hL, hM, hMt c d y₁ y₂]
  simp only [hR]
  simp only [Finset.mul_sum]
  -- reorder: sum over the passed coordinates first
  calc ∑ v : Pt × (A₁ × A₂), ∑ w : Pt × (A₁ × A₂), ∑ v' : Pt × (A₁ × A₂), ∑ w₁ : Pt × (A₁ × A₂),
        i v y₁ * i w y₂ * (P (w₁, v') (v, w) *
          ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
            μ₂ d (v'.2.2, w₁.2.2)))
      = ∑ w : Pt × (A₁ × A₂), ∑ v' : Pt × (A₁ × A₂), ∑ w₁ : Pt × (A₁ × A₂), i w y₂ *
          (∑ v : Pt × (A₁ × A₂), i v y₁ * P (w₁, v') (v, w)) *
          ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
            μ₂ d (v'.2.2, w₁.2.2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = _ := by
        have hq' : ∀ (w₁ v' w : Pt × (A₁ × A₂)), (∑ v : Pt × (A₁ × A₂), i v y₁ * P (w₁, v') (v, w)) *
            ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
              μ₂ d (v'.2.2, w₁.2.2)) = (∑ y : H, q (w₁, y) (y₁, w) * i v' y) *
            ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
              μ₂ d (v'.2.2, w₁.2.2)) := by
          rintro ⟨s, a⟩ ⟨s', b⟩ w
          by_cases hs' : s' = t₀
          · by_cases hs : s = t₀
            · subst hs' hs
              rw [hq a b y₁ w]
            · simp [hs]
          · simp [hs']
        have hsub : ∀ (w v' w₁ : Pt × (A₁ × A₂)), i w y₂ * (∑ v : Pt × (A₁ × A₂), i v y₁ * P (w₁, v') (v, w)) *
            ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
              μ₂ d (v'.2.2, w₁.2.2)) = i w y₂ * (∑ y : H, q (w₁, y) (y₁, w) * i v' y) *
            ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
              μ₂ d (v'.2.2, w₁.2.2)) := fun w v' w₁ => by
          rw [mul_assoc (i w y₂) (∑ v : Pt × (A₁ × A₂), i v y₁ * P (w₁, v') (v, w)), hq' w₁ v' w, ← mul_assoc]
        simp only [hsub]
        simp only [Finset.mul_sum, Finset.sum_mul]
        have e1 : ∀ w v' : Pt × (A₁ × A₂), ∑ w₁ : Pt × (A₁ × A₂), ∑ y : H, i w y₂ * (q (w₁, y) (y₁, w) * i v' y) *
            ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
              μ₂ d (v'.2.2, w₁.2.2)) = ∑ y : H, ∑ w₁ : Pt × (A₁ × A₂), i v' y * i w y₂ * q (w₁, y) (y₁, w) *
            ((if v'.1 = t₀ then 1 else 0) * (if w₁.1 = t₀ then 1 else 0) * μ₁ c (w₁.2.1, v'.2.1) *
              μ₂ d (v'.2.2, w₁.2.2)) := fun w v' => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w₁ _ => by ring
        simp only [e1]
        exact ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

end SymPlGH.Evaluation.Odd.Codes
