module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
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
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Corollary 29.8 and Lemma 29.9: the extremes and the contradiction, on arrays

Corollary 29.8 and Lemma 29.9. The compressed threaded tensor is a tensor
product over the `e` bit axes; on axis `i` its two-bit slices at the last
two indices `d, f` are `H i d f`, a table in the two terminal bits.

Hypotheses, from Section 28:

* `T = 0` when `d(δ) ≠ d(ε)` for the positive weight `d` of the frame;
* `T|_{δ=ε=0} = C G = T|_{δ=ε=1}` with `C ≠ 0` and `G ≠ 0`;
* each one-axis tensor, read in its own argument order (crossing order
  `(x,t,y,b)` or parallel order `(x,t,t',y)`), has a Walsh transform
  satisfying the four-leg matchgate identities on one parity
  (`IsFourMatchgate`, Theorem 2.6).

Results.

* `mixed_eq_zero`, `exists_ratio` (the two mixed tables of every axis
  vanish, and `h_i^{11} = ω_i h_i^{00}`).
* `cross_axis_line`, `parallel_axis_line`: on one axis, the four-leg
  identity at the supported parity gives `8ωpr` resp. `4ω(p²−r²)` and
  forces `h` onto a character of two bits, resp. a character of the first
  bit times equality or disequality.
* `cross_lines`, `parallel_lines`: `G` lies on one of the finitely many
  lines `c χ_b(x) χ_{b'}(y)` resp. `c χ_b(x) [y = x + s]`.
* `frame_not_cross_line`, `frame_not_parallel_line`: the compressed frame
  `⊗ W(ρ_i)`, `0 < ρ_i < 1`, `e ≥ 1`, lies on none of these lines (full
  support and two distinct moduli).

The passage from actual tensors to the conic closure (the union of lines
with the coincident-terminal diagonal space is closed) is not here.
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted

open Finset

section OneAxis

variable {K : Type} [Field K]

/-- The character `(-1)^{b x}` of one bit. -/
def chi (b x : Bool) : K := if b && x then -1 else 1

/-- Unnormalized Walsh transform of a two-bit table. -/
def walsh2 (h : Bool → Bool → K) (a c : Bool) : K :=
  ∑ x, ∑ y, h x y * chi a x * chi c y

/-- Unnormalized Walsh transform of a four-leg Boolean tensor. -/
def walsh4 (u : Bool → Bool → Bool → Bool → K) (a b c d : Bool) : K :=
  ∑ x, ∑ t, ∑ y, ∑ z, u x t y z * chi a x * chi b t * chi c y * chi d z

/-- Parity of a four-bit pattern. -/
def parity4 (a b c d : Bool) : Bool := xor (xor a b) (xor c d)

/-- The four-leg consequences of the matchgate identities (Section 21): support on one parity, the identity at
even parity and its version after flipping the first bit. -/
structure IsFourMatchgate (f : Bool → Bool → Bool → Bool → K) : Prop where
  parity : (∀ a b c d, parity4 a b c d = true → f a b c d = 0) ∨
    (∀ a b c d, parity4 a b c d = false → f a b c d = 0)
  even : f false false false false * f true true true true -
      f true true false false * f false false true true +
      f true false true false * f false true false true -
      f true false false true * f false true true false = 0
  odd : f true false false false * f false true true true -
      f false true false false * f true false true true +
      f false false true false * f true true false true -
      f false false false true * f true true true false = 0

/-- The crossing tensor of one axis `h(x,y) ω^{x+t} [t = b]`. -/
def crossAxis (h : Bool → Bool → K) (ω : K) (x t y b : Bool) : K :=
  if t = b then h x y * (if xor x t then ω else 1) else 0

/-- The parallel tensor of one axis `h(x,y) ω^{x+t} [t' = t+x+y]`. -/
def parallelAxis (h : Bool → Bool → K) (ω : K) (x t t' y : Bool) : K :=
  if xor x t = xor y t' then h x y * (if xor x t then ω else 1) else 0

/-- The four-leg Walsh transform of a crossing axis at `a, b, c, d` is `(1 + ε ω)` times the
    two-leg transform of `h` at `a ⊕ b ⊕ d, c`, where `ε` is `-1` if `b ⊕ d` and `1` otherwise. -/
theorem walsh4_crossAxis (h : Bool → Bool → K) (ω : K) (a b c d : Bool) :
    walsh4 (crossAxis h ω) a b c d =
      (1 + (if xor b d then -ω else ω)) * walsh2 h (xor a (xor b d)) c := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [walsh4, walsh2, crossAxis, chi] <;> ring

/-- The four-leg Walsh transform of a parallel axis at `a, b, c, d` is `(1 + ε ω)` times the
    two-leg transform of `h` at `a ⊕ b, c ⊕ d`, where `ε` is `-1` if `b ⊕ c` and `1` otherwise. -/
theorem walsh4_parallelAxis (h : Bool → Bool → K) (ω : K) (a b c d : Bool) :
    walsh4 (parallelAxis h ω) a b c d =
      (1 + (if xor b c then -ω else ω)) * walsh2 h (xor a b) (xor c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [walsh4, walsh2, parallelAxis, chi] <;> ring

/-- Inverse Walsh transform on two bits. -/
theorem four_mul_eq_walsh2 (h : Bool → Bool → K) (x y : Bool) :
    4 * h x y = ∑ a, ∑ c, walsh2 h a c * chi a x * chi c y := by
  cases x <;> cases y <;> simp [walsh2, chi] <;> ring

/-- A binary whose Walsh transform is supported at one point is a scaled character product. -/
theorem eq_of_single_walsh2 (h2 : (2 : K) ≠ 0) (h : Bool → Bool → K) (a0 c0 : Bool)
    (hz : ∀ a c, (a, c) ≠ (a0, c0) → walsh2 h a c = 0) (x y : Bool) :
    h x y = (walsh2 h a0 c0 / 4) * chi a0 x * chi c0 y := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have key := four_mul_eq_walsh2 h x y
  rw [Fintype.sum_eq_single a0 (fun a ha => by
      rw [Fintype.sum_eq_zero _ (fun c => by
        rw [hz a c (fun e => ha (Prod.ext_iff.mp e).1), zero_mul, zero_mul])]),
    Fintype.sum_eq_single c0 (fun c hc => by
      rw [hz a0 c (fun e => hc (Prod.ext_iff.mp e).2), zero_mul, zero_mul])] at key
  have e : h x y = (4 * h x y) / 4 := by rw [mul_div_cancel_left₀ _ h4]
  rw [e, key]
  ring

/-- **One crossing axis** (Lemma 29.7). -/
theorem cross_axis_line (h2 : (2 : K) ≠ 0) (h : Bool → Bool → K) {ω : K} (hω : ω ≠ 0)
    (hmg : IsFourMatchgate (walsh4 (crossAxis h ω))) :
    ∃ (c : K) (β β' : Bool), ∀ x y, h x y = c * chi β x * chi β' y := by
  have hw := walsh4_crossAxis h ω
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hpr : walsh2 h false false * walsh2 h true true = 0 := by
    have := hmg.even
    simp only [hw] at this
    simp at this
    have e : 8 * ω * (walsh2 h false false * walsh2 h true true) = 0 := by
      linear_combination this
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (mul_ne_zero h8 hω)
    · exact e
  have hpr' : walsh2 h false true * walsh2 h true false = 0 := by
    have := hmg.odd
    simp only [hw] at this
    simp at this
    have e : 8 * ω * (walsh2 h false true * walsh2 h true false) = 0 := by
      linear_combination this
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (mul_ne_zero h8 hω)
    · exact e
  -- a value read with both signs of `ω` vanishes
  have both : ∀ {v : K}, (1 + ω) * v = 0 → (1 + -ω) * v = 0 → v = 0 := by
    intro v e1 e2
    have : 2 * v = 0 := by linear_combination e1 + e2
    exact (mul_eq_zero.mp this).resolve_left h2
  rcases hmg.parity with ev | od
  · have p01 : walsh2 h false true = 0 := both
      (by have := ev false false true false rfl; simpa [hw] using this)
      (by have := ev true true true false rfl; simpa [hw] using this)
    have p10 : walsh2 h true false = 0 := both
      (by have := ev true false false false rfl; simpa [hw] using this)
      (by have := ev false true false false rfl; simpa [hw] using this)
    rcases mul_eq_zero.mp hpr with z | z
    · refine ⟨_, true, true, eq_of_single_walsh2 h2 h true true ?_⟩
      rintro (_ | _) (_ | _) hne
      · exact z
      · exact p01
      · exact p10
      · exact absurd rfl hne
    · refine ⟨_, false, false, eq_of_single_walsh2 h2 h false false ?_⟩
      rintro (_ | _) (_ | _) hne
      · exact absurd rfl hne
      · exact p01
      · exact p10
      · exact z
  · have p00 : walsh2 h false false = 0 := both
      (by have := od false false false false rfl; simpa [hw] using this)
      (by have := od true true false false rfl; simpa [hw] using this)
    have p11 : walsh2 h true true = 0 := both
      (by have := od true false true false rfl; simpa [hw] using this)
      (by have := od false true true false rfl; simpa [hw] using this)
    rcases mul_eq_zero.mp hpr' with z | z
    · refine ⟨_, true, false, eq_of_single_walsh2 h2 h true false ?_⟩
      rintro (_ | _) (_ | _) hne
      · exact p00
      · exact z
      · exact absurd rfl hne
      · exact p11
    · refine ⟨_, false, true, eq_of_single_walsh2 h2 h false true ?_⟩
      rintro (_ | _) (_ | _) hne
      · exact p00
      · exact absurd rfl hne
      · exact z
      · exact p11

/-- **One parallel axis** (Lemma 29.7). -/
theorem parallel_axis_line (h2 : (2 : K) ≠ 0) (h : Bool → Bool → K) {ω : K} (hω : ω ≠ 0)
    (hmg : IsFourMatchgate (walsh4 (parallelAxis h ω))) :
    ∃ (c : K) (β s : Bool), ∀ x y, h x y = c * chi β x * (if y = xor x s then 1 else 0) := by
  have hw := walsh4_parallelAxis h ω
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h4ω : (4 : K) * ω ≠ 0 := mul_ne_zero h4 hω
  have hsq : walsh2 h true true = walsh2 h false false ∨
      walsh2 h true true = -walsh2 h false false := by
    have := hmg.even
    simp only [hw] at this
    simp at this
    have e : 4 * ω * (walsh2 h true true ^ 2 - walsh2 h false false ^ 2) = 0 := by
      linear_combination -this
    have e' := (mul_eq_zero.mp e).resolve_left h4ω
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e')
  have hsq' : walsh2 h true false = walsh2 h false true ∨
      walsh2 h true false = -walsh2 h false true := by
    have := hmg.odd
    simp only [hw] at this
    simp at this
    have e : 4 * ω * (walsh2 h true false ^ 2 - walsh2 h false true ^ 2) = 0 := by
      linear_combination this
    have e' := (mul_eq_zero.mp e).resolve_left h4ω
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e')
  have hh : ∀ X : K, X * 2⁻¹ * 4 = X * 2 := fun X => by
    linear_combination (2 * X) * mul_inv_cancel₀ h2
  have both : ∀ {v : K}, (1 + ω) * v = 0 → (1 + -ω) * v = 0 → v = 0 := by
    intro v e1 e2
    have : 2 * v = 0 := by linear_combination e1 + e2
    exact (mul_eq_zero.mp this).resolve_left h2
  have inv : ∀ x y, 4 * h x y = walsh2 h false false + walsh2 h false true * chi true y +
      walsh2 h true false * chi true x + walsh2 h true true * chi true x * chi true y := by
    intro x y
    rw [four_mul_eq_walsh2]
    cases x <;> cases y <;> simp [chi] <;> ring
  rcases hmg.parity with ev | od
  · have p01 : walsh2 h false true = 0 := both
      (by have := ev false false false true rfl; simpa [hw] using this)
      (by have := ev false false true false rfl; simpa [hw] using this)
    have p10 : walsh2 h true false = 0 := both
      (by have := ev true false false false rfl; simpa [hw] using this)
      (by have := ev true false true true rfl; simpa [hw] using this)
    rcases hsq with e | e
    · refine ⟨walsh2 h false false / 2, false, false, fun x y => mul_left_cancel₀ h4 ?_⟩
      rw [inv, p01, p10, e]
      cases x <;> cases y <;> simp [chi] <;> ring_nf <;> simp only [hh]
    · refine ⟨walsh2 h false false / 2, false, true, fun x y => mul_left_cancel₀ h4 ?_⟩
      rw [inv, p01, p10, e]
      cases x <;> cases y <;> simp [chi] <;> ring_nf <;> simp only [hh]
  · have p00 : walsh2 h false false = 0 := both
      (by have := od false false false false rfl; simpa [hw] using this)
      (by have := od false false true true rfl; simpa [hw] using this)
    have p11 : walsh2 h true true = 0 := both
      (by have := od true false false true rfl; simpa [hw] using this)
      (by have := od true false true false rfl; simpa [hw] using this)
    rcases hsq' with e | e
    · refine ⟨walsh2 h false true / 2, true, false, fun x y => mul_left_cancel₀ h4 ?_⟩
      rw [inv, p00, p11, e]
      cases x <;> cases y <;> simp [chi] <;> ring_nf <;> simp only [hh]
    · refine ⟨-walsh2 h false true / 2, true, true, fun x y => mul_left_cancel₀ h4 ?_⟩
      rw [inv, p00, p11, e]
      cases x <;> cases y <;> simp [chi] <;> ring_nf <;> simp only [hh]

end OneAxis

section Axes

variable {K M : Type} [Field K] [AddCommMonoid M] {e : ℕ}

/-- The weight `d(z) = ∑_{z_i = 1} w_i` of a bit vector (Section 28). -/
def weight (w : Fin e → M) (z : Fin e → Bool) : M := ∑ i, if z i then w i else 0

/-- The weight of the all-false selection is zero. -/
theorem weight_false (w : Fin e → M) : weight w (fun _ => false) = 0 := by
  simp [weight]

/-- The weight of the indicator of `j` is `w j`. -/
theorem weight_single (w : Fin e → M) (j : Fin e) : weight w (fun i => decide (i = j)) = w j := by
  simp [weight]

/-- The hypotheses of Theorem 28.1 on the axis slices `H i d f` of
the compressed threaded tensor: vanishing off equal weights and both pure
extremes equal to `C G`. -/
structure ThreadedSlices (w : Fin e → M) (H : Fin e → Bool → Bool → Bool → Bool → K)
    (C : K) (G : (Fin e → Bool) → (Fin e → Bool) → K) : Prop where
  weight_ne : ∀ x y δ ε : Fin e → Bool, weight w δ ≠ weight w ε →
    ∏ i, H i (δ i) (ε i) (x i) (y i) = 0
  pure_zero : ∀ x y, ∏ i, H i false false (x i) (y i) = C * G x y
  pure_one : ∀ x y, ∏ i, H i true true (x i) (y i) = C * G x y
  scalar_ne : C ≠ 0
  nonzero : ∃ x y, G x y ≠ 0

variable {w : Fin e → M} {H : Fin e → Bool → Bool → Bool → Bool → K} {C : K}
  {G : (Fin e → Bool) → (Fin e → Bool) → K}

/-- Threaded slices have a nonzero base entry on every axis. -/
theorem ThreadedSlices.base (T : ThreadedSlices w H C G) :
    ∃ x y : Fin e → Bool, ∀ i, H i false false (x i) (y i) ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := T.nonzero
  refine ⟨x, y, fun i => ?_⟩
  have : ∏ i, H i false false (x i) (y i) ≠ 0 := by
    rw [T.pure_zero]
    exact mul_ne_zero T.scalar_ne hxy
  exact (Finset.prod_ne_zero_iff.mp this) i (Finset.mem_univ i)

/-- A product over updated tuples factors out the updated coordinate. -/
theorem prod_update {β : Type} (f : Fin e → β → β → K) (x y : Fin e → β) (j : Fin e) (a b : β) :
    ∏ i, f i (Function.update x j a i) (Function.update y j b i) =
      f j a b * ∏ i ∈ Finset.univ.erase j, f i (x i) (y i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- **The mixed tables vanish** (Lemma 29.6). -/
theorem ThreadedSlices.mixed_eq_zero (T : ThreadedSlices w H C G) (hw : ∀ i, w i ≠ 0)
    (j : Fin e) : (∀ a b, H j false true a b = 0) ∧ ∀ a b, H j true false a b = 0 := by
  classical
  obtain ⟨x, y, hb⟩ := T.base
  have rest : ∏ i ∈ Finset.univ.erase j, H i false false (x i) (y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  have gen : ∀ (δ ε : Fin e → Bool), (∀ i, i ≠ j → δ i = false ∧ ε i = false) →
      weight w δ ≠ weight w ε → ∀ a b, H j (δ j) (ε j) a b = 0 := by
    intro δ ε hδε hne a b
    have h := T.weight_ne (Function.update x j a) (Function.update y j b) δ ε hne
    have h' : ∏ i, (fun i (u v : Bool) => H i (δ i) (ε i) u v) i (Function.update x j a i)
        (Function.update y j b i) = 0 := h
    rw [prod_update (fun i (u v : Bool) => H i (δ i) (ε i) u v) x y j a b] at h'
    have rest' : ∏ i ∈ Finset.univ.erase j, H i (δ i) (ε i) (x i) (y i) ≠ 0 := by
      rw [Finset.prod_congr rfl fun i hi => by
        rw [(hδε i (Finset.ne_of_mem_erase hi)).1, (hδε i (Finset.ne_of_mem_erase hi)).2]]
      exact rest
    exact (mul_eq_zero.mp h').resolve_right rest'
  constructor
  · intro a b
    have := gen (fun _ => false) (fun i => decide (i = j))
      (fun i hi => ⟨rfl, by simp [hi]⟩)
      (by rw [weight_false, weight_single]; exact (hw j).symm) a b
    simpa using this
  · intro a b
    have := gen (fun i => decide (i = j)) (fun _ => false)
      (fun i hi => ⟨by simp [hi], rfl⟩)
      (by rw [weight_false, weight_single]; exact hw j) a b
    simpa using this

/-- **Equal pure tensors** (Lemma 29.6): `h_i^{11} = ω_i h_i^{00}` with
`ω_i ≠ 0`. -/
theorem ThreadedSlices.exists_ratio (T : ThreadedSlices w H C G) :
    ∃ ω : Fin e → K, (∀ i, ω i ≠ 0) ∧ ∀ i a b, H i true true a b = ω i * H i false false a b := by
  classical
  obtain ⟨x, y, hb⟩ := T.base
  have heq : ∀ x y : Fin e → Bool,
      ∏ i, H i true true (x i) (y i) = ∏ i, H i false false (x i) (y i) := fun x y => by
    rw [T.pure_zero, T.pure_one]
  have hb1 : ∀ i, H i true true (x i) (y i) ≠ 0 := by
    have : ∏ i, H i true true (x i) (y i) ≠ 0 := by
      rw [heq]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i
    exact fun i => (Finset.prod_ne_zero_iff.mp this) i (Finset.mem_univ i)
  refine ⟨fun i => (∏ j ∈ Finset.univ.erase i, H j false false (x j) (y j)) /
      ∏ j ∈ Finset.univ.erase i, H j true true (x j) (y j), fun i => ?_, fun i a b => ?_⟩
  · exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hb j)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hb1 j)
  · have h := heq (Function.update x i a) (Function.update y i b)
    have h1 := prod_update (fun j (u v : Bool) => H j true true u v) x y i a b
    have h0 := prod_update (fun j (u v : Bool) => H j false false u v) x y i a b
    rw [h1, h0] at h
    have hne : ∏ j ∈ Finset.univ.erase i, H j true true (x j) (y j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hb1 j
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination h

/-- The one-axis tensor in crossing order `(x,t,y,b)`, `δ = t + x`,
`ε = b + x`. -/
def crossLegs (h : Bool → Bool → Bool → Bool → K) (x t y b : Bool) : K := h (xor x t) (xor x b) x y

/-- The one-axis tensor in parallel order `(x,t,t',y)`, `δ = t + x`,
`ε = t' + y`. -/
def parallelLegs (h : Bool → Bool → Bool → Bool → K) (x t t' y : Bool) : K :=
  h (xor x t) (xor y t') x y

/-- If `h` vanishes when its first two bits are `(false, true)` or `(true, false)`, and `h true
    true = ω · h false false`, the crossing legs of `h` are the crossing axis of `h false false`
    and `ω`. -/
theorem crossLegs_eq {h : Bool → Bool → Bool → Bool → K} {ω : K}
    (h01 : ∀ a b, h false true a b = 0) (h10 : ∀ a b, h true false a b = 0)
    (h11 : ∀ a b, h true true a b = ω * h false false a b) :
    crossLegs h = crossAxis (h false false) ω := by
  funext x t y b
  cases x <;> cases t <;> cases b <;> simp [crossLegs, crossAxis, h01, h10, h11, mul_comm]

/-- If `h` vanishes when its first two bits are `(false, true)` or `(true, false)`, and `h true
    true = ω · h false false`, the parallel legs of `h` are the parallel axis of `h false false`
    and `ω`. -/
theorem parallelLegs_eq {h : Bool → Bool → Bool → Bool → K} {ω : K}
    (h01 : ∀ a b, h false true a b = 0) (h10 : ∀ a b, h true false a b = 0)
    (h11 : ∀ a b, h true true a b = ω * h false false a b) :
    parallelLegs h = parallelAxis (h false false) ω := by
  funext x t t' y
  cases x <;> cases t <;> cases t' <;> cases y <;>
    simp [parallelLegs, parallelAxis, h01, h10, h11, mul_comm]

/-- **Crossing order** (Corollary 29.8): every such `G` lies on a line
`c χ_b(x) χ_{b'}(y)`. -/
theorem ThreadedSlices.cross_lines (T : ThreadedSlices w H C G) (hw : ∀ i, w i ≠ 0)
    (h2 : (2 : K) ≠ 0) (hmg : ∀ i, IsFourMatchgate (walsh4 (crossLegs (H i)))) :
    ∃ (c : K) (β β' : Fin e → Bool), ∀ x y,
      G x y = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i)) := by
  obtain ⟨ω, hω, hr⟩ := T.exists_ratio
  have ax : ∀ i, ∃ (c : K) (β β' : Bool), ∀ a b, H i false false a b = c * chi β a * chi β' b :=
    fun i => by
      obtain ⟨h01, h10⟩ := T.mixed_eq_zero hw i
      have := hmg i
      rw [crossLegs_eq h01 h10 (hr i)] at this
      exact cross_axis_line h2 _ (hω i) this
  choose c β β' hc using ax
  refine ⟨C⁻¹ * ∏ i, c i, β, β', fun x y => ?_⟩
  have := T.pure_zero x y
  rw [Finset.prod_congr rfl fun i _ => hc i (x i) (y i)] at this
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun i _ => (mul_assoc _ _ _).symm, this, ← mul_assoc,
    inv_mul_cancel₀ T.scalar_ne, one_mul]

/-- **Parallel order** (Corollary 29.8): every such `G` lies on a line
`c χ_b(x) [y = x + s]`. -/
theorem ThreadedSlices.parallel_lines (T : ThreadedSlices w H C G) (hw : ∀ i, w i ≠ 0)
    (h2 : (2 : K) ≠ 0) (hmg : ∀ i, IsFourMatchgate (walsh4 (parallelLegs (H i)))) :
    ∃ (c : K) (β s : Fin e → Bool), ∀ x y,
      G x y = c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0)) := by
  obtain ⟨ω, hω, hr⟩ := T.exists_ratio
  have ax : ∀ i, ∃ (c : K) (β s : Bool), ∀ a b,
      H i false false a b = c * chi β a * (if b = xor a s then 1 else 0) :=
    fun i => by
      obtain ⟨h01, h10⟩ := T.mixed_eq_zero hw i
      have := hmg i
      rw [parallelLegs_eq h01 h10 (hr i)] at this
      exact parallel_axis_line h2 _ (hω i) this
  choose c β s hc using ax
  refine ⟨C⁻¹ * ∏ i, c i, β, s, fun x y => ?_⟩
  have := T.pure_zero x y
  rw [Finset.prod_congr rfl fun i _ => hc i (x i) (y i)] at this
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun i _ => (mul_assoc _ _ _).symm, this, ← mul_assoc,
    inv_mul_cancel₀ T.scalar_ne, one_mul]

end Axes

section Frame

variable {e : ℕ}

/-- The compressed frame `⊗ W(ρ_i)` at one block (Section 28). -/
def frameTable (ρ : Fin e → ℝ) (x y : Fin e → Bool) : ℝ := ∏ i, if x i = y i then 1 else ρ i

/-- For positive parameters, every entry of the frame table is positive. -/
theorem frameTable_pos {ρ : Fin e → ℝ} (hρ : ∀ i, 0 < ρ i) (x y : Fin e → Bool) :
    0 < frameTable ρ x y :=
  Finset.prod_pos fun i _ => by split_ifs <;> [exact one_pos; exact hρ i]

end Frame

end SymPlGH.Hardness.Sorted
