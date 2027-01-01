module

public import SymPlGH.Paper.Choices.Cube
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# The table `N` of the purified block: parts, the interval test, the largest entry

After Step 4 of the procedure on the purified block, the table `N` has the form
`N(x, y) = c ∏_j ν_j^{[s_j(x) ≠ u_j(y)]}` with `c > 0` and `0 < ν_j ≠ 1`, where
`s(x)` and `u(y)` are the bit vectors of the rows and columns
(`IsCubeProduct`). This file reads the bit vectors off such a table.

* **Step 4** (`sameTableRows_iff`): two rows are equal in `N` exactly when they
  have the same bit vector.
* **Step 5** (`gram_eq`, `gram_diag`, `intervalAdj_iff`): if every bit vector
  occurs on equally many columns, `N Nᵀ` has the constant diagonal
  `c² M ∏_j (1 + ν_j²)`, and divided by it, it is
  `T(x, x') = ∏_{j : s_j(x) ≠ s_j(x')} τ_j` with `τ_j = 2ν_j/(1 + ν_j²) ∈ (0, 1)`.
  So `T(x, x') = T(x, z) T(z, x')` exactly when the bit vector of `z` agrees with
  those of `x` and `x'` wherever they agree, and two rows of distinct bit
  vectors with no row of a third bit vector between them in this sense are
  those at Hamming distance one: the graph of the interval test is the cube.
* **Step 6** (`rowMax_iff`): in the row of bit vector `s` the largest entry
  of `N` lies exactly at the columns of bit vector `s + b_*`, with
  `(b_*)_j = [ν_j > 1]`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Paper.Choices
open scoped BigOperators

variable {E X Y : Type} [Fintype E] [DecidableEq E] [Fintype X] [Fintype Y]

/-! ### Tables and the tests read from them -/

section Tests

variable (N : X → Y → ℝ)

/-- **Step 4**: two rows of `N` are equal. -/
def SameTableRows (x x' : X) : Prop := ∀ y, N x y = N x' y

/-- The entry `(N Nᵀ)(x, x')`. -/
def gram (x x' : X) : ℝ := ∑ y, N x y * N x' y

/-- The table `T = N Nᵀ` divided by its diagonal. -/
def intervalRatio (x x' : X) : ℝ := gram N x x' / gram N x x

/-- **The interval test of Step 5**: the rows `x`, `x'` lie in distinct parts,
and no row `z` of a third part has `T(x, x') = T(x, z) T(z, x')`. -/
def IntervalAdj (x x' : X) : Prop :=
  ¬ SameTableRows N x x' ∧
    ∀ z, ¬ SameTableRows N z x → ¬ SameTableRows N z x' →
      intervalRatio N x x' ≠ intervalRatio N x z * intervalRatio N z x'

/-- **Step 6**: the entry `N(x, y)` is a largest entry of the row `x`. -/
def RowMax (x : X) (y : Y) : Prop := ∀ y', N x y' ≤ N x y

end Tests

/-! ### Product tables -/

/-- The product `∏_j ν_j^{[a_j ≠ b_j]}`. -/
def bitProduct (ν : E → ℝ) (a b : E → Bool) : ℝ := ∏ j, if a j = b j then 1 else ν j

/-- The table has the form `N(x, y) = c ∏_j ν_j^{[s_j(x) ≠ u_j(y)]}` with
`c > 0` and `0 < ν_j ≠ 1`. -/
structure IsCubeProduct (N : X → Y → ℝ) (s : X → E → Bool) (u : Y → E → Bool) (c : ℝ)
    (ν : E → ℝ) : Prop where
  c_pos : 0 < c
  ν_pos : ∀ j, 0 < ν j
  ν_ne_one : ∀ j, ν j ≠ 1
  entry : ∀ x y, N x y = c * bitProduct ν (s x) (u y)

section Product

variable {ν : E → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem bitFactor_pos (hν : ∀ j, 0 < ν j) (j : E) (a b : Bool) :
    0 < (if a = b then 1 else ν j) := by
  split_ifs
  · exact one_pos
  · exact hν j

omit [DecidableEq E] in
theorem bitProduct_pos (hν : ∀ j, 0 < ν j) (a b : E → Bool) : 0 < bitProduct ν a b :=
  Finset.prod_pos fun j _ => bitFactor_pos hν j _ _

/-- Flipping the bit `j` of the second word. -/
theorem bitProduct_flip (ν : E → ℝ) (a b : E → Bool) (j : E) :
    bitProduct ν a (flipBit b j) * (if a j = b j then 1 else ν j) =
      bitProduct ν a b * (if a j = b j then ν j else 1) := by
  unfold bitProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j, (if a i = flipBit b j i then 1 else ν i) =
      ∏ i ∈ Finset.univ.erase j, (if a i = b i then 1 else ν i) :=
    Finset.prod_congr rfl fun i hi => by rw [flipBit_of_ne _ (Finset.ne_of_mem_erase hi)]
  rw [hrest, flipBit_self]
  cases a j <;> cases b j <;> simp <;> ring

end Product

/-! ### Step 4: the parts are the bit vectors -/

section Parts

variable {N : X → Y → ℝ} {s : X → E → Bool} {u : Y → E → Bool} {c : ℝ} {ν : E → ℝ}

omit [DecidableEq E] [Fintype X] [Fintype Y] in
theorem sameTableRows_of_eq (h : IsCubeProduct N s u c ν) {x x' : X} (e : s x = s x') :
    SameTableRows N x x' := fun y => by rw [h.entry, h.entry, e]

omit [Fintype X] [Fintype Y] in
/-- **Step 4**: two rows of `N` are equal exactly when they carry the same bit
vector. -/
theorem sameTableRows_iff (h : IsCubeProduct N s u c ν) (hu : Function.Surjective u) (x x' : X) :
    SameTableRows N x x' ↔ s x = s x' := by
  refine ⟨fun hs => ?_, sameTableRows_of_eq h⟩
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨y, hy⟩ := hu (s x)
  obtain ⟨y', hy'⟩ := hu (flipBit (s x) j)
  have e1 := hs y
  have e2 := hs y'
  rw [h.entry, h.entry, hy] at e1
  rw [h.entry, h.entry, hy'] at e2
  have c0 := h.c_pos.ne'
  have f1 := bitProduct_flip ν (s x) (s x) j
  have f2 := bitProduct_flip ν (s x') (s x) j
  have hj' : s x' j ≠ s x j := Ne.symm hj
  simp only [hj', ↓reduceIte] at f1 f2
  have e1' : bitProduct ν (s x) (s x) = bitProduct ν (s x') (s x) := mul_left_cancel₀ c0 e1
  have e2' : bitProduct ν (s x) (flipBit (s x) j) = bitProduct ν (s x') (flipBit (s x) j) :=
    mul_left_cancel₀ c0 e2
  have hν := h.ν_pos j
  have hpos := bitProduct_pos h.ν_pos (s x') (s x)
  rw [mul_one, e2', e1'] at f1
  rw [f1] at f2
  have key : bitProduct ν (s x') (s x) * ((ν j - 1) * (ν j + 1)) = 0 := by linear_combination f2
  have : (ν j - 1) * (ν j + 1) = 0 := (mul_eq_zero.mp key).resolve_left hpos.ne'
  rcases mul_eq_zero.mp this with h1 | h1
  · exact h.ν_ne_one j (sub_eq_zero.mp h1)
  · linarith

end Parts

/-! ### Step 5: the Gram table and the interval test -/

section Interval

variable {N : X → Y → ℝ} {s : X → E → Bool} {u : Y → E → Bool} {c : ℝ} {ν : E → ℝ} {M : ℕ}

/-- The factor of one bit in `N Nᵀ`. -/
def gramFactor (ν : E → ℝ) (j : E) (a a' : Bool) : ℝ :=
  if a = a' then 1 + ν j ^ 2 else 2 * ν j

omit [Fintype E] [DecidableEq E] in
theorem sum_bool_factor (ν : E → ℝ) (j : E) (a a' : Bool) :
    ∑ v : Bool, (if a = v then 1 else ν j) * (if a' = v then 1 else ν j) = gramFactor ν j a a' := by
  unfold gramFactor
  cases a <;> cases a' <;> simp <;> ring

/-- A sum over the columns of a function of their bit vectors, each bit vector
occurring on `M` columns. -/
theorem sum_cols_of_fibres (hM : ∀ v, (Finset.univ.filter fun y => u y = v).card = M)
    (g : (E → Bool) → ℝ) : ∑ y, g (u y) = M * ∑ v, g v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const, hM v,
    nsmul_eq_mul]

theorem sum_words_bitProduct (ν : E → ℝ) (a a' : E → Bool) :
    ∑ v : E → Bool, bitProduct ν a v * bitProduct ν a' v = ∏ j, gramFactor ν j (a j) (a' j) := by
  unfold bitProduct
  simp_rw [← Finset.prod_mul_distrib]
  calc ∑ v : E → Bool, ∏ j, (if a j = v j then 1 else ν j) * (if a' j = v j then 1 else ν j)
      = ∏ j, ∑ b : Bool, (if a j = b then 1 else ν j) * (if a' j = b then 1 else ν j) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ j, gramFactor ν j (a j) (a' j) := Finset.prod_congr rfl fun j _ => sum_bool_factor ν j _ _

/-- The ratio `τ_j = 2ν_j/(1 + ν_j²)` of the interval test. -/
def intervalStep (ν : E → ℝ) (j : E) : ℝ := 2 * ν j / (1 + ν j ^ 2)

omit [Fintype E] [DecidableEq E] in
theorem intervalStep_pos (hν : ∀ j, 0 < ν j) (j : E) : 0 < intervalStep ν j := by
  unfold intervalStep; have := hν j; positivity

omit [Fintype E] [DecidableEq E] in
theorem intervalStep_lt_one (h1 : ∀ j, ν j ≠ 1) (j : E) : intervalStep ν j < 1 := by
  unfold intervalStep
  have hd : 0 < 1 + ν j ^ 2 := by positivity
  rw [div_lt_one hd]
  have : 0 < (ν j - 1) ^ 2 := by
    have : ν j - 1 ≠ 0 := sub_ne_zero.mpr (h1 j)
    positivity
  nlinarith

omit [Fintype X] in
/-- `N Nᵀ` is `c² M ∏_j (1 + ν_j²)` on the diagonal and `2ν_j` in place of
`1 + ν_j²` at each bit where the two rows differ. -/
theorem gram_eq (h : IsCubeProduct N s u c ν)
    (hM : ∀ v, (Finset.univ.filter fun y => u y = v).card = M)
    (x x' : X) : gram N x x' = c ^ 2 * M * ∏ j, gramFactor ν j (s x j) (s x' j) := by
  unfold gram
  simp_rw [h.entry]
  have : ∀ y, c * bitProduct ν (s x) (u y) * (c * bitProduct ν (s x') (u y)) =
      c ^ 2 * (bitProduct ν (s x) (u y) * bitProduct ν (s x') (u y)) := fun y => by ring
  simp_rw [this]
  rw [← Finset.mul_sum, sum_cols_of_fibres hM
    (fun v => bitProduct ν (s x) v * bitProduct ν (s x') v),
    sum_words_bitProduct]
  ring

omit [Fintype X] in
/-- **The diagonal test of Step 5**: the diagonal of `N Nᵀ` is constant. -/
theorem gram_diag (h : IsCubeProduct N s u c ν)
    (hM : ∀ v, (Finset.univ.filter fun y => u y = v).card = M)
    (x x' : X) : gram N x x = gram N x' x' := by
  rw [gram_eq h hM, gram_eq h hM]
  simp [gramFactor]

omit [Fintype X] in
/-- **The table `T` of Step 5**: `T(x, x') = ∏_{j : s_j(x) ≠ s_j(x')} τ_j`. -/
theorem intervalRatio_eq (h : IsCubeProduct N s u c ν)
    (hM : ∀ v, (Finset.univ.filter fun y => u y = v).card = M) (hM0 : 0 < M) (x x' : X) :
    intervalRatio N x x' = bitProduct (intervalStep ν) (s x) (s x') := by
  unfold intervalRatio
  rw [gram_eq h hM, gram_eq h hM]
  have hc : c ^ 2 * (M : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 h.c_pos.ne') (by
      exact_mod_cast hM0.ne')
  rw [mul_div_mul_left _ _ hc, ← Finset.prod_div_distrib]
  unfold bitProduct
  refine Finset.prod_congr rfl fun j _ => ?_
  have := h.ν_pos j
  have hd : (1 + ν j ^ 2) ≠ 0 := by positivity
  unfold gramFactor intervalStep
  by_cases e : s x j = s x' j <;> simp [e, hd]

/-- One bit of `T(x, z) T(z, x')` against `T(x, x')`. -/
theorem bit_interval (τ : ℝ) (a b c : Bool) :
    (if a = c then 1 else τ) * (if c = b then 1 else τ) =
      (if a = b then 1 else τ) * (if a = b ∧ c ≠ a then τ ^ 2 else 1) := by
  cases a <;> cases b <;> cases c <;> simp <;> ring

omit [DecidableEq E] in
theorem bitProduct_interval (τ : E → ℝ) (a b c : E → Bool) :
    bitProduct τ a c * bitProduct τ c b =
      bitProduct τ a b * ∏ j, (if a j = b j ∧ c j ≠ a j then τ j ^ 2 else 1) := by
  unfold bitProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => bit_interval (τ j) (a j) (b j) (c j)

/-- `T(x, x') = T(x, z) T(z, x')` exactly when the bit vector of `z` agrees with
those of `x` and `x'` wherever they agree. -/
theorem interval_eq_iff {τ : E → ℝ} (hτ : ∀ j, 0 < τ j) (hτ1 : ∀ j, τ j < 1) (a b c : E → Bool) :
    bitProduct τ a b = bitProduct τ a c * bitProduct τ c b ↔ ∀ j, a j = b j → c j = a j := by
  rw [bitProduct_interval]
  have hp := bitProduct_pos hτ a b
  constructor
  · intro he j hj
    by_contra hc
    have hle : ∏ i, (if a i = b i ∧ c i ≠ a i then τ i ^ 2 else 1) < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have h1 : ∏ i ∈ Finset.univ.erase j, (if a i = b i ∧ c i ≠ a i then τ i ^ 2 else 1) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => by have := hτ i; split_ifs <;> positivity)
          (fun i _ => by
            have := hτ i; have := hτ1 i
            split_ifs
            · nlinarith
            · exact le_rfl)
      have h2 : (if a j = b j ∧ c j ≠ a j then τ j ^ 2 else 1) = τ j ^ 2 :=
        ite_eq_left_iff.mpr fun hn => absurd ⟨hj, hc⟩ hn
      rw [h2]
      have := hτ j; have := hτ1 j
      have h3 : 0 ≤ ∏ i ∈ Finset.univ.erase j, (if a i = b i ∧ c i ≠ a i then τ i ^ 2 else 1) :=
        Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
      nlinarith
    have : bitProduct τ a b * ∏ i, (if a i = b i ∧ c i ≠ a i then τ i ^ 2 else 1) <
      bitProduct τ a b := by
      nlinarith
    linarith
  · intro hall
    rw [Finset.prod_eq_one fun j _ => ite_eq_right_iff.mpr fun ⟨h1, h2⟩ =>
      absurd (hall j h1) h2, mul_one]

/-- In a cube a word between two words at Hamming distance at least two, and
distinct from both, exists: flip one bit where they differ. -/
theorem exists_between {a b : E → Bool} (h : 2 ≤ hammingDist a b) :
    ∃ c : E → Bool, c ≠ a ∧ c ≠ b ∧ ∀ j, a j = b j → c j = a j := by
  have hne : a ≠ b := fun e => by rw [e, hammingDist_self] at h; omega
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine ⟨flipBit a j, fun e => ?_, fun e => ?_, fun i hi => ?_⟩
  · have := congrFun e j; rw [flipBit_self] at this; cases a j <;> simp at this
  · rw [← e, hammingDist_flipBit_self] at h
    omega
  · have : i ≠ j := fun e => hj (e ▸ hi)
    exact flipBit_of_ne _ this

omit [Fintype X] in
/-- **The graph of the interval test is the cube.** -/
theorem intervalAdj_iff (h : IsCubeProduct N s u c ν) (hs : Function.Surjective s)
    (hu : Function.Surjective u) (hM : ∀ v, (Finset.univ.filter fun y => u y = v).card
      = M) (x x' : X) :
    IntervalAdj N x x' ↔ hammingDist (s x) (s x') = 1 := by
  have hM0 : 0 < M := by
    obtain ⟨y, hy⟩ := hu (s x)
    rw [← hM (s x)]
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have hτ := intervalStep_pos h.ν_pos
  have hτ1 := intervalStep_lt_one h.ν_ne_one
  have T := intervalRatio_eq h hM hM0
  have R := sameTableRows_iff h hu
  unfold IntervalAdj
  simp only [R, T]
  constructor
  · rintro ⟨hne, hz⟩
    have h1 : hammingDist (s x) (s x') ≠ 0 := fun e => hne (hammingDist_eq_zero.mp e)
    by_contra h2
    obtain ⟨cw, c1, c2, c3⟩ := exists_between (a := s x) (b := s x') (by omega)
    obtain ⟨z, rfl⟩ := hs cw
    exact hz z c1 c2 ((interval_eq_iff hτ hτ1 _ _ _).mpr c3)
  · intro h1
    refine ⟨fun e => by rw [e, hammingDist_self] at h1; omega, fun z hz1 hz2 he => ?_⟩
    have hall := (interval_eq_iff hτ hτ1 _ _ _).mp he
    obtain ⟨k, hk⟩ := exists_eq_flipBit h1
    have hi : ∀ i, i ≠ k → s z i = s x i := fun i hi => hall i (by rw [hk, flipBit_of_ne _ hi])
    have hxk : s x k = !s x' k := by rw [hk, flipBit_self]
    by_cases hc : s z k = s x k
    · refine hz1 (funext fun i => ?_)
      by_cases e : i = k
      · subst e; exact hc
      · exact hi i e
    · refine hz2 (funext fun i => ?_)
      by_cases e : i = k
      · subst e
        rw [hxk] at hc
        revert hc
        cases s z i <;> cases s x' i <;> simp
      · rw [hi i e, hk, flipBit_of_ne _ e]

end Interval

/-! ### Step 6: the largest entry of a row -/

section Largest

variable {N : X → Y → ℝ} {s : X → E → Bool} {u : Y → E → Bool} {c : ℝ} {ν : E → ℝ}

/-- The translation `b_*` of Step 6, `(b_*)_j = [ν_j > 1]`. -/
def largestShift (ν : E → ℝ) : E → Bool := fun j => decide (1 < ν j)

/-- The bit vector `s + b_*` of the columns holding the largest entries of a row
of bit vector `s`. -/
def largestWord (ν : E → ℝ) (a : E → Bool) : E → Bool := fun j => xor (a j) (largestShift ν j)

omit [Fintype E] [DecidableEq E] in
theorem bitFactor_le_largest (a b : E → Bool) (j : E) :
    (if a j = b j then 1 else ν j) ≤ (if a j = largestWord ν a j then 1 else ν j) := by
  unfold largestWord largestShift
  by_cases h1 : 1 < ν j
  · cases a j <;> cases b j <;> simp [h1] <;> linarith
  · have h1' : ν j ≤ 1 := not_lt.mp h1
    cases a j <;> cases b j <;> simp [h1]
    all_goals linarith

omit [Fintype E] [DecidableEq E] in
theorem bitFactor_lt_largest (h1 : ∀ j, ν j ≠ 1) (a b : E → Bool) (j : E)
    (hb : b j ≠ largestWord ν a j) :
    (if a j = b j then 1 else ν j) < (if a j = largestWord ν a j then 1 else ν j) := by
  unfold largestWord largestShift at hb ⊢
  have hne := h1 j
  by_cases h : 1 < ν j
  · cases ha : a j <;> cases hb' : b j <;> simp_all
  · have h' : ν j < 1 := lt_of_le_of_ne (not_lt.mp h) hne
    cases ha : a j <;> cases hb' : b j <;> simp_all

omit [DecidableEq E] [Fintype X] [Fintype Y] in
/-- **Step 6**: in a row of bit vector `s` the largest entries of `N` are
exactly at the columns of bit vector `s + b_*`. -/
theorem rowMax_iff (h : IsCubeProduct N s u c ν) (hu : Function.Surjective u) (x : X) (y : Y) :
    RowMax N x y ↔ u y = largestWord ν (s x) := by
  have le : ∀ y', N x y' ≤ c * bitProduct ν (s x) (largestWord ν (s x)) := fun y' => by
    rw [h.entry]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun j _ => (bitFactor_pos h.ν_pos j _ _).le)
      (fun j _ => bitFactor_le_largest (s x) (u y') j)) h.c_pos.le
  constructor
  · intro hmax
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    obtain ⟨y', hy'⟩ := hu (largestWord ν (s x))
    have lt : N x y < N x y' := by
      rw [h.entry, h.entry, hy']
      exact mul_lt_mul_of_pos_left (Finset.prod_lt_prod₀ (fun j _ => bitFactor_pos h.ν_pos j _ _)
        (fun j _ => bitFactor_le_largest (s x) (u y) j)
        ⟨j, Finset.mem_univ _, bitFactor_lt_largest h.ν_ne_one (s x) (u y) j hj⟩) h.c_pos
    exact absurd (hmax y') (not_le.mpr lt)
  · intro hy y'
    have := le y'
    rwa [← hy, ← h.entry] at this

end Largest

end SymPlGH.Paper.Procedure
