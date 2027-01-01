module

public import Mathlib

/-!
# Lemmas 15.29 and 15.30 at a component: the table `ϑ` against a magic unitary of numbers and labels

With the numbering adjoined, the coordinate idempotents `u(γ, x)` of the numbers `γ` and the labels `x`
form a magic unitary: on each number and on each label they are orthogonal idempotents with the sum `1`.
At a component the table `ϑ` of Step 4 read through them is the group law of the grades,
`Σ_{a,b,e} ϑ(a,b,e) u(ε,e) u(α,a) u(β,b) = [ε = α + β]`. This file draws the consequences that are pure
algebra of the magic unitary.

* `MagicUnitary`: the four laws.
* `MagicUnitary.fuse`: `Σ_{a,b} ϑ(a,b,e) u(α,a) u(β,b) = u(α+β, e)`.
* `MagicUnitary.table_one`: `ϑ(a,b,e) = Σ_{α,β} u(β,b) u(α,a) u(α+β,e)`.
* `MagicUnitary.split_sum`: **the sum over the pairs of numbers with a given sum**,
  `Σ_α u(g-α, b) u(α, a) = Σ_e ϑ(a,b,e) u(g,e)`, the later label on the left.
* `MagicUnitary.zero_row`, `MagicUnitary.antipode`: `u(0,e) = [e = 0]` when `u(0,0) = 1`, and
  `u(-γ, b) = Σ_a ϑ(a,b,0) u(γ,a)`: a label read on the dual counts with the negative of its number.
* `MagicUnitary.run_step`, `MagicUnitary.step_dual`, `MagicUnitary.gradeSum_acc`: **the running table**:
  the sums over the numbers of a word of labels, the later letters on the left and a dual letter
  counting with the negative of its number, are the running contractions of `ϑ` letter by letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open scoped BigOperators

variable {A : Type} [Ring A] [Algebra ℂ A] {ι κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι]
  [Fintype κ] [DecidableEq κ]

/-- **A magic unitary** of numbers `ι` and labels `κ` in an algebra: on each number and on each label the
entries are orthogonal idempotents with the sum `1`. -/
structure MagicUnitary (u : ι → κ → A) : Prop where
  row_mul : ∀ g a b, u g a * u g b = if a = b then u g a else 0
  row_sum : ∀ g, ∑ a, u g a = 1
  col_mul : ∀ g h a, u g a * u h a = if g = h then u g a else 0
  col_sum : ∀ a, ∑ g, u g a = 1

namespace MagicUnitary

variable {u : ι → κ → A} (hu : MagicUnitary u) (ϑ : κ → κ → κ → ℂ)
include hu

omit hu in
theorem sum_swap4 (f : ι → κ → κ → κ → A) :
    ∑ ε, ∑ a, ∑ b, ∑ e, f ε a b e = ∑ a, ∑ b, ∑ e, ∑ ε, f ε a b e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

theorem col_sum_mul (e e' : κ) : ∑ ε, u ε e * u ε e' = if e = e' then 1 else 0 := by
  by_cases h : e = e'
  · subst h
    simp only [hu.row_mul, ite_true, hu.col_sum]
  · simp only [hu.row_mul, h, ite_false, Finset.sum_const_zero]

theorem row_sum_mul (g h : ι) : ∑ e, u h e * u g e = if h = g then 1 else 0 := by
  by_cases hh : h = g
  · subst hh
    simp only [hu.col_mul, ite_true, hu.row_sum]
  · simp only [hu.col_mul, hh, ite_false, Finset.sum_const_zero]

/-- **The table fuses two numbers**: from `Σ_{a,b,e} ϑ(a,b,e) u(ε,e) u(α,a) u(β,b) = [ε = α + β]`,
`Σ_{a,b} ϑ(a,b,e) u(α,a) u(β,b) = u(α+β, e)`. -/
theorem fuse (hT : ∀ α β ε : ι, ∑ a, ∑ b, ∑ e, ϑ a b e • (u ε e * u α a * u β b) =
      if ε = α + β then 1 else 0) (α β : ι) (e : κ) :
    ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e := by
  have key : ∑ ε, u ε e * (∑ a, ∑ b, ∑ e', ϑ a b e' • (u ε e' * u α a * u β b)) = u (α + β) e := by
    simp only [hT, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← key]
  simp only [Finset.mul_sum]
  rw [sum_swap4 (fun ε a b e' => u ε e * (ϑ a b e' • (u ε e' * u α a * u β b)))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : ∀ e', ∑ ε, u ε e * (ϑ a b e' • (u ε e' * u α a * u β b)) =
      ϑ a b e' • ((∑ ε, u ε e * u ε e') * u α a * u β b) := by
    intro e'
    rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc]
  simp only [this, hu.col_sum_mul, ite_mul, one_mul, zero_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem table_one (hF : ∀ (α β : ι) (e : κ), ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e)
    (a₀ b₀ : κ) (e : κ) :
    ∑ α, ∑ β, u β b₀ * u α a₀ * u (α + β) e = ϑ a₀ b₀ e • (1 : A) := by
  have h1 : ∀ α β, u β b₀ * u α a₀ * u (α + β) e = ϑ a₀ b₀ e • (u β b₀ * u α a₀ * u β b₀) +
      ∑ b ∈ Finset.univ.erase b₀, ϑ a₀ b e • (u β b₀ * u α a₀ * u β b) := by
    intro α β
    rw [← hF α β e, Finset.mul_sum]
    have : ∀ a, u β b₀ * u α a₀ * ∑ b, ϑ a b e • (u α a * u β b) =
        if a = a₀ then ∑ b, ϑ a₀ b e • (u β b₀ * u α a₀ * u β b) else 0 := by
      intro a
      rw [Finset.mul_sum]
      split_ifs with ha
      · subst ha
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_smul_comm, ← mul_assoc, mul_assoc (u β b₀), hu.row_mul, if_pos rfl]
      · refine Finset.sum_eq_zero fun b _ => ?_
        rw [mul_smul_comm, ← mul_assoc, mul_assoc (u β b₀), hu.row_mul, if_neg (Ne.symm ha),
          mul_zero, zero_mul, smul_zero]
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
  have h2 : ∀ β, ∑ α, u β b₀ * u α a₀ * u (α + β) e = ϑ a₀ b₀ e • u β b₀ := by
    intro β
    simp only [h1, Finset.sum_add_distrib]
    have s1 : ∑ α, ϑ a₀ b₀ e • (u β b₀ * u α a₀ * u β b₀) = ϑ a₀ b₀ e • u β b₀ := by
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hu.col_sum, mul_one,
        hu.row_mul, if_pos rfl]
    have s2 : ∑ α, ∑ b ∈ Finset.univ.erase b₀, ϑ a₀ b e • (u β b₀ * u α a₀ * u β b) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hu.col_sum, mul_one,
        hu.row_mul, if_neg (Finset.ne_of_mem_erase hb).symm, smul_zero]
    rw [s1, s2, add_zero]
  rw [Finset.sum_comm]
  simp only [h2]
  rw [← Finset.smul_sum, hu.col_sum]

/-- **The pairs of numbers with a given sum**: `Σ_α u(g-α, b) u(α, a) = Σ_e ϑ(a,b,e) u(g,e)`. -/
theorem split_sum (hF : ∀ (α β : ι) (e : κ), ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e)
    (g : ι) (a b : κ) :
    ∑ α, u (g - α) b * u α a = ∑ e, ϑ a b e • u g e := by
  have : ∀ e, ϑ a b e • u g e = ∑ α, ∑ β, u β b * u α a * (u (α + β) e * u g e) := by
    intro e
    rw [← smul_one_mul, ← hu.table_one ϑ hF a b e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => by rw [mul_assoc]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hu.row_sum_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (g - α)]
  · rw [if_pos (by abel)]
  · intro β _ hβ
    rw [if_neg]
    intro h
    exact hβ (by rw [← h]; abel)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The row of the number `0` when `u(0, z₀) = 1`: `u(0, e) = [e = z₀]`. -/
theorem zero_row {z₀ : κ} (hz : u 0 z₀ = 1) (e : κ) : u 0 e = if e = z₀ then 1 else 0 := by
  split_ifs with h
  · rw [h, hz]
  · have := hu.row_mul 0 e z₀
    rw [hz, mul_one, if_neg h] at this
    exact this

/-- **The antipode**: `u(-γ, b) = Σ_a ϑ(a,b,z₀) u(γ,a)`. -/
theorem antipode (hF : ∀ (α β : ι) (e : κ), ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e)
    {z₀ : κ} (hz : u 0 z₀ = 1) (γ : ι) (b : κ) :
    u (-γ) b = ∑ a, ϑ a b z₀ • u γ a := by
  have h0 : ∀ a, ∑ α, u (-α) b * u α a = ϑ a b z₀ • (1 : A) := by
    intro a
    have := hu.split_sum ϑ hF 0 a b
    simp only [zero_sub, hu.zero_row hz, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact this
  have : ∀ a, ϑ a b z₀ • u γ a = ∑ α, u (-α) b * (u α a * u γ a) := by
    intro a
    rw [← one_mul (u γ a), ← smul_mul_assoc, ← h0 a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by rw [one_mul, mul_assoc]
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hc : ∀ α, ∑ a, u α a * u γ a = if α = γ then 1 else 0 := by
    intro α
    by_cases h : α = γ
    · subst h; simp only [hu.col_mul, ite_true, hu.row_sum]
    · simp only [hu.col_mul, h, ite_false, Finset.sum_const_zero]
  simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The accumulated running table: `Σ_z ρ(z) u(g, z)`. -/
def acc (u : ι → κ → A) (ρ : κ → ℂ) (g : ι) : A := ∑ z, ρ z • u g z

/-- **One letter in the running table**: `Σ_h u(h,x) acc(ρ)(g - h) = acc(ρ')(g)` with
`ρ'(z') = Σ_z ρ(z) ϑ(z,x,z')`. -/
theorem run_step (hF : ∀ (α β : ι) (e : κ), ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e)
    (x : κ) (ρ : κ → ℂ) (g : ι) :
    ∑ h, u h x * acc u ρ (g - h) = acc u (fun z' => ∑ z, ρ z * ϑ z x z') g := by
  unfold acc
  have e1 : ∑ h, u h x * ∑ z, ρ z • u (g - h) z = ∑ z, ρ z • ∑ α, u (g - α) x * u α z := by
    simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (Fintype.sum_equiv (Equiv.subLeft g) _ _ fun h => by simp [sub_sub_cancel]).symm
  rw [e1]
  simp only [hu.split_sum ϑ hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- **One dual letter in the running table**: its number counts negatively,
`Σ_h u(h,x) acc(ρ)(g + h) = acc(ρ')(g)` with `ρ'(z') = Σ_z ρ(z) Σ_y ϑ(y,x,z₀) ϑ(z,y,z')`. -/
theorem step_dual (hF : ∀ (α β : ι) (e : κ), ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e)
    {z₀ : κ} (hz : u 0 z₀ = 1) (x : κ) (ρ : κ → ℂ) (g : ι) :
    ∑ h, u h x * acc u ρ (g + h) =
      acc u (fun z' => ∑ z, ρ z * ∑ y, ϑ y x z₀ * ϑ z y z') g := by
  have e1 : ∀ h, u h x = ∑ y, ϑ y x z₀ • u (-h) y := by
    intro h
    have := hu.antipode ϑ hF hz (-h) x
    rwa [neg_neg] at this
  have e2 : ∑ h, u h x * acc u ρ (g + h) = ∑ y, ϑ y x z₀ • ∑ h, u h y * acc u ρ (g - h) := by
    simp only [e1, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Fintype.sum_equiv (Equiv.neg ι) _ _ fun h => by simp [sub_eq_add_neg]
  rw [e2]
  simp only [hu.run_step ϑ hF]
  unfold acc
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun (y : κ) (z' : κ) => (ϑ y x z₀ * ∑ z, ρ z * ϑ z y z') • u g z')]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring

omit hu in
/-- **The sum over the numbers of a word**: letters `(dual, label)`, the later letters on the left, a
dual letter counting with the negative of its number; applied to a function of the remaining number. -/
def gradeSum (u : ι → κ → A) : List (Bool × κ) → (ι → A) → ι → A
  | [], f => f
  | l :: w, f => gradeSum u w (fun g => ∑ h, u h l.2 * f (if l.1 then g + h else g - h))

omit hu in
/-- One letter of the running table. -/
def runOne (z₀ : κ) (l : Bool × κ) (ρ : κ → ℂ) : κ → ℂ :=
  fun z' => ∑ z, ρ z * (if l.1 then ∑ y, ϑ y l.2 z₀ * ϑ z y z' else ϑ z l.2 z')

omit hu in
/-- The running table of a word. -/
def runWord (z₀ : κ) : List (Bool × κ) → (κ → ℂ) → κ → ℂ
  | [], ρ => ρ
  | l :: w, ρ => runWord z₀ w (runOne ϑ z₀ l ρ)

/-- **The running table**: the sum over the numbers of a word applied to `acc(ρ)` is `acc` of the running
table of the word. -/
theorem gradeSum_acc (hF : ∀ (α β : ι) (e : κ), ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e)
    {z₀ : κ} (hz : u 0 z₀ = 1) :
    ∀ (w : List (Bool × κ)) (ρ : κ → ℂ), gradeSum u w (acc u ρ) = acc u (runWord ϑ z₀ w ρ)
  | [], _ => rfl
  | l :: w, ρ => by
    have e : (fun g => ∑ h, u h l.2 * acc u ρ (if l.1 then g + h else g - h)) = acc u (runOne ϑ z₀ l ρ) := by
      funext g
      unfold runOne
      cases hl : l.1
      · simp only [Bool.false_eq_true, ite_false]
        exact hu.run_step ϑ hF l.2 ρ g
      · simp only [ite_true]
        exact hu.step_dual ϑ hF hz l.2 ρ g
    show gradeSum u w _ = _
    rw [e]
    exact gradeSum_acc hF hz w _

end MagicUnitary

end SymPlGH.Paper.Section15Steps
