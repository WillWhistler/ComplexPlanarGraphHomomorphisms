module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Positions move under grades (Lemma 15.17)

Lemma 15.17, in the graded algebra `C = ⊕_g C_g` of Lemma 15.16
with vacuum `B = C_0`.

For a grade `g` the split of the unit `u_g = μ_{g,-g}^* ι` is a finite family
`x_k ∈ C_g`, `y_k ∈ C_{-g}` with `∑ x_k y_k = 1` (the coisometry of the grading by positions). Put
`θ_g(b) := ∑ x_k b y_k` on the centre `Z` of `B` (the span of the block units `p_i`).
Then, purely algebraically:

* `θ_g(b)` lies in `Z` and does not depend on the split (`theta_central`, `theta_indep`);
* `θ_g` is a unital ring map of `Z` (`theta_one`, `theta_mul`, `theta_add`), with
  `θ_g θ_h = θ_{g+h}` (`theta_comp`) and `θ_0 = id` (`theta_zero_grade`), so `θ_{-g}` is
  its inverse and it permutes the block units: `σ_g`, with `σ_g σ_h = σ_{g+h}`;
* for `c ∈ C_g`, `c b = θ_g(b) c` (`mul_eq_theta_mul`), so
  `p_i c p_j = p_i θ_g(p_j) c`, which is zero unless `p_i = θ_g(p_j)`, i.e. `i = σ_g j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open scoped BigOperators

variable {G C : Type} [AddCommGroup G] [Ring C]

/-- A grading of `C` by `G`, closed under products, with `1 ∈ C_0`. -/
structure Grading (G C : Type) [AddCommGroup G] [Ring C] where
  part : G → AddSubgroup C
  mul_mem : ∀ {g h : G} {a b : C}, a ∈ part g → b ∈ part h → a * b ∈ part (g + h)
  one_mem : (1 : C) ∈ part 0

namespace Grading

variable (Γ : Grading G C)

/-- The centre of the vacuum `B = C_0`. -/
def Central (b : C) : Prop := b ∈ Γ.part 0 ∧ ∀ c ∈ Γ.part 0, b * c = c * b

/-- A split of the unit at grade `g`: `∑ x_k y_k = 1`, `x_k ∈ C_g`, `y_k ∈ C_{-g}`. -/
structure Split (g : G) where
  ι : Type
  [fin : Fintype ι]
  x : ι → C
  y : ι → C
  x_mem : ∀ k, x k ∈ Γ.part g
  y_mem : ∀ k, y k ∈ Γ.part (-g)
  sum : ∑ k, x k * y k = 1

variable {Γ}

attribute [instance] Split.fin

/-- `θ_g(b) = ∑ x_k b y_k`. -/
def Split.theta {g : G} (s : Γ.Split g) (b : C) : C := ∑ k, s.x k * b * s.y k

/-- The product of elements of grades `-g` and `g` has grade zero. -/
theorem mem_zero_of {g : G} {a c : C} (ha : a ∈ Γ.part (-g)) (hc : c ∈ Γ.part g) :
    a * c ∈ Γ.part 0 := by
  have := Γ.mul_mem ha hc
  rwa [neg_add_cancel] at this

/-- **(Lemma 15.17).** For `c ∈ C_g` and `b` central in `B`, `c b = θ_g(b) c`. -/
theorem Split.mul_eq_theta_mul {g : G} (s : Γ.Split g) {b c : C} (hb : Γ.Central b)
    (hc : c ∈ Γ.part g) : c * b = s.theta b * c := by
  calc c * b = (∑ k, s.x k * s.y k) * c * b := by rw [s.sum,one_mul]
    _ = ∑ k, s.x k * ((s.y k * c) * b) := by
        rw [Finset.sum_mul,Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]
    _ = ∑ k, s.x k * (b * (s.y k * c)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb.2 _ (mem_zero_of (s.y_mem k) hc)]
    _ = s.theta b * c := by
        rw [Split.theta,Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]

/-- **(Lemma 15.17).** `θ_g(b)` does not depend on the split. -/
theorem Split.theta_indep {g : G} (s t : Γ.Split g) {b : C} (hb : Γ.Central b) :
    s.theta b = t.theta b := by
  calc s.theta b = s.theta b * ∑ l, t.x l * t.y l := by rw [t.sum,mul_one]
    _ = ∑ l, (s.theta b * t.x l) * t.y l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc]
    _ = ∑ l, (t.x l * b) * t.y l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← s.mul_eq_theta_mul hb (t.x_mem l)]
    _ = t.theta b := rfl

/-- **(Lemma 15.17).** `θ_g(b)` lies in `C_0`. -/
theorem Split.theta_mem {g : G} (s : Γ.Split g) {b : C} (hb : Γ.Central b) :
    s.theta b ∈ Γ.part 0 := by
  refine sum_mem fun k _ => ?_
  have h1 := Γ.mul_mem (s.x_mem k) hb.1
  rw [add_zero] at h1
  have h2 := Γ.mul_mem h1 (s.y_mem k)
  rwa [add_neg_cancel] at h2

/-- **(Lemma 15.17).** `θ_g(b)` is central in `B`. -/
theorem Split.theta_central {g : G} (s : Γ.Split g) {b : C} (hb : Γ.Central b) :
    Γ.Central (s.theta b) := by
  refine ⟨s.theta_mem hb,fun c hc => ?_⟩
  have z (k l : s.ι) : s.y k * c * s.x l ∈ Γ.part 0 := by
    have h1 := Γ.mul_mem (s.y_mem k) hc
    rw [add_zero] at h1
    have h2 := Γ.mul_mem h1 (s.x_mem l)
    rwa [neg_add_cancel] at h2
  calc s.theta b * c = ∑ k, s.x k * b * s.y k * c * ∑ l, s.x l * s.y l := by
        rw [s.sum]; simp only [mul_one]; rw [Split.theta,Finset.sum_mul]
    _ = ∑ k, ∑ l, s.x k * (b * (s.y k * c * s.x l)) * s.y l := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
    _ = ∑ k, ∑ l, s.x k * ((s.y k * c * s.x l) * b) * s.y l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hb.2 _ (z k l)]
    _ = ∑ l, (∑ k, s.x k * s.y k) * (c * (s.x l * b * s.y l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]
    _ = c * s.theta b := by
        rw [s.sum,Split.theta,Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [one_mul,mul_assoc]

/-- The move of a split is additive. -/
theorem Split.theta_add {g : G} (s : Γ.Split g) (b b' : C) :
    s.theta (b + b') = s.theta b + s.theta b' := by
  simp only [Split.theta,mul_add,add_mul,Finset.sum_add_distrib]

/-- **(Lemma 15.17).** `θ_g` is multiplicative on the centre of `B`. -/
theorem Split.theta_mul {g : G} (s : Γ.Split g) {b b' : C} (hb : Γ.Central b) :
    s.theta (b * b') = s.theta b * s.theta b' := by
  have z (k l : s.ι) : s.y k * s.x l ∈ Γ.part 0 := mem_zero_of (s.y_mem k) (s.x_mem l)
  symm
  calc s.theta b * s.theta b' = ∑ k, ∑ l, s.x k * (b * (s.y k * s.x l)) * b' * s.y l := by
        rw [Split.theta,Split.theta,Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
    _ = ∑ k, ∑ l, s.x k * ((s.y k * s.x l) * b) * b' * s.y l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hb.2 _ (z k l)]
    _ = ∑ l, (∑ k, s.x k * s.y k) * (s.x l * (b * b') * s.y l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]
    _ = s.theta (b * b') := by
        rw [s.sum,Split.theta]
        exact Finset.sum_congr rfl fun l _ => by rw [one_mul]

/-- The product of two splits is a split at the sum of the grades. -/
def Split.comp {g h : G} (s : Γ.Split g) (t : Γ.Split h) : Γ.Split (g + h) where
  ι := s.ι × t.ι
  x := fun kl => s.x kl.1 * t.x kl.2
  y := fun kl => t.y kl.2 * s.y kl.1
  x_mem kl := Γ.mul_mem (s.x_mem _) (t.x_mem _)
  y_mem kl := by
    have := Γ.mul_mem (t.y_mem kl.2) (s.y_mem kl.1)
    rwa [← neg_add_rev] at this
  sum := by
    rw [Fintype.sum_prod_type]
    calc ∑ k, ∑ l, s.x k * t.x l * (t.y l * s.y k)
        = ∑ k, s.x k * (∑ l, t.x l * t.y l) * s.y k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum,Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
      _ = 1 := by simp only [t.sum,mul_one,s.sum]

/-- **(Lemma 15.17).** `θ_g θ_h = θ_{g+h}`: `σ_g σ_h = σ_{g+h}`. -/
theorem Split.theta_comp {g h : G} (s : Γ.Split g) (t : Γ.Split h) (b : C) :
    s.theta (t.theta b) = (s.comp t).theta b := by
  simp only [Split.theta]
  change _ = ∑ kl : s.ι × t.ι, (s.x kl.1 * t.x kl.2) * b * (t.y kl.2 * s.y kl.1)
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]

/-- The trivial split at grade `0`. -/
def unitSplit (Γ : Grading G C) : Γ.Split 0 where
  ι := Unit
  x := fun _ => 1
  y := fun _ => 1
  x_mem _ := Γ.one_mem
  y_mem _ := by rw [neg_zero]; exact Γ.one_mem
  sum := by simp

/-- **(Lemma 15.17).** `θ_0 = id` on the centre. -/
theorem Split.theta_zero_grade (s : Γ.Split 0) {b : C} (hb : Γ.Central b) : s.theta b = b := by
  rw [s.theta_indep (unitSplit Γ) hb]
  show (∑ _k : Unit, (1 : C) * b * 1) = b
  simp

/-- The move of grade zero fixes central elements. -/
theorem theta_of_grade_eq_zero {k : G} (hk : k = 0) (s : Γ.Split k) {b : C}
    (hb : Γ.Central b) : s.theta b = b := by
  subst hk; exact s.theta_zero_grade hb

/-- **(Lemma 15.17).** `p_i C_g p_j = p_i θ_g(p_j) C_g`: with `θ_g(p_j) = p_{σ_g j}` and
orthogonal block units, `p_i C_g p_j = 0` unless `i = σ_g j`. -/
theorem Split.corner_eq {g : G} (s : Γ.Split g) {p q c : C} (hp : Γ.Central p)
    (hc : c ∈ Γ.part g) : q * c * p = q * s.theta p * c := by
  rw [mul_assoc,s.mul_eq_theta_mul hp hc,← mul_assoc]

/-- **(Lemma 15.17).** `θ_g` carries idempotents of the centre to idempotents and orthogonal
pairs to orthogonal pairs, so it permutes the block units. -/
theorem Split.theta_idempotent {g : G} (s : Γ.Split g) {p : C} (hp : Γ.Central p)
    (idem : p * p = p) : s.theta p * s.theta p = s.theta p := by
  rw [← s.theta_mul hp,idem]

/-- The move of a split preserves orthogonality of a central element with another. -/
theorem Split.theta_orthogonal {g : G} (s : Γ.Split g) {p p' : C} (hp : Γ.Central p)
    (orth : p * p' = 0) : s.theta p * s.theta p' = 0 := by
  rw [← s.theta_mul hp,orth]
  simp [Split.theta]

end Grading

end SymPlGH.Evaluation.Odd.Selection
