module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Reduction modulo three is injective on finite groups of lattice automorphisms

Lemma 42.3, the reduction step. Let `Λ` be a
finitely generated additive subgroup of a rational vector space `V` spanning
`V`. An endomorphism `k` of finite order preserving `Λ` with `(k - 1) Λ ⊆ 3 Λ`
is the identity (`eq_one_of_div_three`).

The proof is the text's: otherwise some power `h` has prime order `p` and
`h = 1 + 3^a C` with `a ≥ 1` and `C Λ ⊄ 3 Λ`. For `p ≠ 3` the `p`-th power
differs from `1` by `p 3^a C` modulo `3^{a+1}`; for `p = 3` by `3^{a+1} C`
modulo `3^{a+2}`. Both contradict `h^p = 1`.

`Div Λ a X` says `X Λ ⊆ 3^a Λ`; the exponent `a` is bounded for `X ≠ 0`
because `Λ` is a free `ℤ`-module of finite rank (`exists_not_div`).
-/

@[expose] public section

namespace SymPlGH.Decision.GroupBound

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (Λ : Submodule ℤ V)

/-- `X` maps `Λ` into itself. -/
def Preserves (X : Module.End ℚ V) : Prop := ∀ v ∈ Λ, X v ∈ Λ

/-- `X Λ ⊆ 3^a Λ`. -/
def Div (a : ℕ) (X : Module.End ℚ V) : Prop := ∀ v ∈ Λ, ∃ w ∈ Λ, X v = ((3 : ℚ) ^ a) • w

variable {Λ}

/-- The lattice is closed under multiplication by powers of three. -/
theorem pow_three_smul_mem (a : ℕ) {w : V} (hw : w ∈ Λ) : ((3 : ℚ) ^ a) • w ∈ Λ := by
  have : ((3 : ℚ) ^ a) • w = ((3 ^ a : ℤ)) • w := by
    rw [← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl
  rw [this]
  exact Λ.smul_mem _ hw

/-- The lattice is closed under multiplication by integers. -/
theorem intCast_smul_mem (n : ℤ) {w : V} (hw : w ∈ Λ) : (n : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul ℚ]
  exact Λ.smul_mem _ hw

/-- The identity preserves the lattice. -/
theorem Preserves.one : Preserves Λ 1 := fun _ hv => hv

/-- Endomorphisms preserving the lattice are closed under products. -/
theorem Preserves.mul {X Y : Module.End ℚ V} (hX : Preserves Λ X) (hY : Preserves Λ Y) :
    Preserves Λ (X * Y) := fun v hv => hX _ (hY v hv)

/-- Endomorphisms preserving the lattice are closed under sums. -/
theorem Preserves.add {X Y : Module.End ℚ V} (hX : Preserves Λ X) (hY : Preserves Λ Y) :
    Preserves Λ (X + Y) := fun v hv => Λ.add_mem (hX v hv) (hY v hv)

/-- Endomorphisms preserving the lattice are closed under differences. -/
theorem Preserves.sub {X Y : Module.End ℚ V} (hX : Preserves Λ X) (hY : Preserves Λ Y) :
    Preserves Λ (X - Y) := fun v hv => Λ.sub_mem (hX v hv) (hY v hv)

/-- Endomorphisms preserving the lattice are closed under powers. -/
theorem Preserves.pow {X : Module.End ℚ V} (hX : Preserves Λ X) (n : ℕ) :
    Preserves Λ (X ^ n) := by
  induction n with
  | zero => simpa using Preserves.one
  | succ n ih => rw [pow_succ]; exact ih.mul hX

/-- Endomorphisms preserving the lattice are closed under finite sums. -/
theorem Preserves.sum {ι : Type*} (s : Finset ι) {X : ι → Module.End ℚ V}
    (h : ∀ i ∈ s, Preserves Λ (X i)) : Preserves Λ (∑ i ∈ s, X i) := by
  intro v hv
  rw [LinearMap.sum_apply]
  exact Λ.sum_mem fun i hi => h i hi v hv

/-- Every endomorphism preserving the lattice is divisible by `3^0`. -/
theorem div_zero (X : Module.End ℚ V) (hX : Preserves Λ X) : Div Λ 0 X :=
  fun v hv => ⟨X v, hX v hv, by simp⟩

/-- An endomorphism divisible by `3^a` on the lattice preserves it. -/
theorem Div.preserves {a : ℕ} {X : Module.End ℚ V} (h : Div Λ a X) : Preserves Λ X := by
  intro v hv
  obtain ⟨w, hw, e⟩ := h v hv
  rw [e]; exact pow_three_smul_mem a hw

/-- Divisibility by `3^a` on the lattice is closed under sums. -/
theorem Div.add {a : ℕ} {X Y : Module.End ℚ V} (hX : Div Λ a X) (hY : Div Λ a Y) :
    Div Λ a (X + Y) := by
  intro v hv
  obtain ⟨w, hw, e⟩ := hX v hv
  obtain ⟨w', hw', e'⟩ := hY v hv
  exact ⟨w + w', Λ.add_mem hw hw', by rw [LinearMap.add_apply, e, e', smul_add]⟩

/-- Divisibility by `3^a` on the lattice is closed under negation. -/
theorem Div.neg {a : ℕ} {X : Module.End ℚ V} (hX : Div Λ a X) : Div Λ a (-X) := by
  intro v hv
  obtain ⟨w, hw, e⟩ := hX v hv
  exact ⟨-w, Λ.neg_mem hw, by rw [LinearMap.neg_apply, e, smul_neg]⟩

/-- Divisibility by `3^a` is closed under integer multiples. -/
theorem Div.int_smul {a : ℕ} {X : Module.End ℚ V} (hX : Div Λ a X) (n : ℤ) :
    Div Λ a ((n : ℚ) • X) := by
  intro v hv
  obtain ⟨w, hw, e⟩ := hX v hv
  exact ⟨(n : ℚ) • w, intCast_smul_mem n hw, by
    rw [LinearMap.smul_apply, e, smul_comm]⟩

/-- Divisibility by `3^a` on the lattice is closed under finite sums. -/
theorem Div.sum {a : ℕ} {ι : Type*} (s : Finset ι) {X : ι → Module.End ℚ V}
    (h : ∀ i ∈ s, Div Λ a (X i)) : Div Λ a (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v _
    exact ⟨0, Λ.zero_mem, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Divisibility by `3^a` on the lattice survives left multiplication by a lattice-preserving
    endomorphism. -/
theorem Div.mul_left {a : ℕ} {X Y : Module.End ℚ V} (hY : Preserves Λ Y) (hX : Div Λ a X) :
    Div Λ a (Y * X) := by
  intro v hv
  obtain ⟨w, hw, e⟩ := hX v hv
  exact ⟨Y w, hY w hw, by rw [Module.End.mul_apply, e, map_smul]⟩

/-- Divisibility by `3^a` on the lattice survives right multiplication by a lattice-preserving
    endomorphism. -/
theorem Div.mul_right {a : ℕ} {X Y : Module.End ℚ V} (hX : Div Λ a X) (hY : Preserves Λ Y) :
    Div Λ a (X * Y) := fun v hv => hX (Y v) (hY v hv)

/-- Divisibility by `3^a` on the lattice implies divisibility by `3^b` for `b ≤ a`. -/
theorem Div.mono {a b : ℕ} (hba : b ≤ a) {X : Module.End ℚ V} (hX : Div Λ a X) : Div Λ b X := by
  intro v hv
  obtain ⟨w, hw, e⟩ := hX v hv
  refine ⟨((3 : ℚ) ^ (a - b)) • w, pow_three_smul_mem _ hw, ?_⟩
  rw [e, smul_smul, ← pow_add, Nat.add_sub_cancel' hba]

/-- `3^a` times a lattice-preserving map is divisible by `3^a`. -/
theorem div_pow_smul (a : ℕ) {Y : Module.End ℚ V} (hY : Preserves Λ Y) :
    Div Λ a (((3 : ℚ) ^ a) • Y) := fun v hv => ⟨Y v, hY v hv, rfl⟩

/-- If `3^a X` is divisible by `3^(a+b)` on the lattice, then `X` is divisible by `3^b`. -/
theorem Div.cancel {a b : ℕ} {X : Module.End ℚ V} (h : Div Λ (a + b) (((3 : ℚ) ^ a) • X)) :
    Div Λ b X := by
  intro v hv
  obtain ⟨w, hw, e⟩ := h v hv
  refine ⟨w, hw, ?_⟩
  have h3 : ((3 : ℚ) ^ a) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply smul_right_injective V h3
  simp only [LinearMap.smul_apply] at e
  show ((3 : ℚ) ^ a) • X v = ((3 : ℚ) ^ a) • (((3 : ℚ) ^ b) • w)
  rw [e, pow_add, mul_smul]

/-- `V` is torsion-free as a `ℤ`-module. -/
instance intTorsionFree : Module.IsTorsionFree ℤ V :=
  ⟨fun r hr x y hxy => by
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    apply smul_right_injective V hr0
    simp only [Int.cast_smul_eq_zsmul]
    exact hxy⟩

/-- An element of `Λ` divisible by every power of three is zero. -/
theorem eq_zero_of_forall_pow [Module.Finite ℤ Λ] {x : V} (hx : x ∈ Λ)
    (h : ∀ a : ℕ, ∃ w ∈ Λ, x = ((3 : ℚ) ^ a) • w) : x = 0 := by
  have : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Λ
  suffices hx0 : (⟨x, hx⟩ : Λ) = 0 by simpa using congrArg Subtype.val hx0
  apply b.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨c, hc⟩ : ∃ c, b.repr ⟨x, hx⟩ i = c := ⟨_, rfl⟩
  rw [hc]
  obtain ⟨N, hN⟩ : ∃ N, N = c.natAbs + 1 := ⟨_, rfl⟩
  obtain ⟨w, hw, e⟩ := h N
  have hxw : (⟨x, hx⟩ : Λ) = ((3 ^ N : ℤ)) • (⟨w, hw⟩ : Λ) := by
    apply Subtype.ext
    rw [SetLike.val_smul]
    change x = ((3 ^ N : ℤ)) • w
    rw [e, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl
  have hdvd : (3 ^ N : ℤ) ∣ c := by
    refine ⟨b.repr ⟨w, hw⟩ i, ?_⟩
    rw [← hc, hxw, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  subst hN
  by_contra hc
  have hlt : c.natAbs < (3 ^ (c.natAbs + 1) : ℤ).natAbs := by
    rw [Int.natAbs_pow]
    have : c.natAbs < 3 ^ c.natAbs := Nat.lt_pow_self (by norm_num)
    calc c.natAbs < 3 ^ c.natAbs := this
      _ ≤ 3 ^ (c.natAbs + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      _ = (3 : ℤ).natAbs ^ (c.natAbs + 1) := rfl
  exact hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    (by simpa using hlt))

variable [Module.Finite ℤ Λ]

/-- A nonzero endomorphism moves `Λ` out of `3^a Λ` for some `a`. -/
theorem exists_not_div (spans : Submodule.span ℚ (Λ : Set V) = ⊤) {X : Module.End ℚ V}
    (hX : X ≠ 0) : ∃ a, ¬ Div Λ a X := by
  by_contra! h
  apply hX
  have hzero : ∀ v ∈ Λ, X v = 0 := by
    intro v hv
    refine eq_zero_of_forall_pow ((h 0).preserves v hv) fun a => ?_
    obtain ⟨w, hw, e⟩ := h a v hv
    exact ⟨w, hw, e⟩
  exact LinearMap.ext_on spans fun v hv => by simp [hzero v hv]

/-- An endomorphism of prime order preserving `Λ` and congruent to `1` modulo
three is the identity (for Lemma 42.3). -/
theorem eq_one_of_prime_order (spans : Submodule.span ℚ (Λ : Set V) = ⊤)
    {h : Module.End ℚ V} {p : ℕ} (hp : p.Prime) (hpow : h ^ p = 1)
    (hdiv : Div Λ 1 (h - 1)) : h = 1 := by
  classical
  by_contra hne
  have hX : h - 1 ≠ 0 := sub_ne_zero.2 hne
  have hex := exists_not_div spans hX
  let a := Nat.find hex
  have ha : ¬ Div Λ a (h - 1) := Nat.find_spec hex
  have ha2 : 2 ≤ a := by
    by_contra hlt
    rcases (by omega : a = 0 ∨ a = 1) with h0 | h1
    · rw [h0] at ha; exact ha (div_zero _ hdiv.preserves)
    · rw [h1] at ha; exact ha hdiv
  set b := a - 1 with hb
  have hb1 : 1 ≤ b := by omega
  have hbdiv : Div Λ b (h - 1) := by
    have := Nat.find_min hex (show b < a by omega)
    simpa using this
  have hab : a = b + 1 := by omega
  -- the quotient `C`
  set C : Module.End ℚ V := ((3 : ℚ) ^ b)⁻¹ • (h - 1) with hC
  have h3 : ((3 : ℚ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hXC : h - 1 = ((3 : ℚ) ^ b) • C := by rw [hC, smul_smul, mul_inv_cancel₀ h3, one_smul]
  have hCpres : Preserves Λ C := by
    intro v hv
    obtain ⟨w, hw, e⟩ := hbdiv v hv
    have : C v = w := by
      rw [hC, LinearMap.smul_apply, e, smul_smul, inv_mul_cancel₀ h3, one_smul]
    rw [this]; exact hw
  have hCnot : ¬ Div Λ 1 C := by
    intro h1
    apply ha
    rw [hab, hXC]
    intro v hv
    obtain ⟨w, hw, e⟩ := h1 v hv
    exact ⟨w, hw, by rw [LinearMap.smul_apply, e, smul_smul, ← pow_add]⟩
  clear_value C
  set Y : Module.End ℚ V := ((3 : ℚ) ^ b) • C with hY
  have hh : h = 1 + Y := by rw [← hXC]; abel
  have hYpow : ∀ j, Y ^ j = ((3 : ℚ) ^ (b * j)) • C ^ j := by
    intro j; rw [hY, smul_pow, pow_mul]
  have natCast_eq : ∀ n : ℕ, (n : Module.End ℚ V) = ((n : ℤ) : ℚ) • (1 : Module.End ℚ V) := by
    intro n; rw [Int.cast_natCast, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul, mul_one]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  -- the binomial expansion
  have hbin : (1 + Y) ^ (q + 2) =
      ∑ m ∈ range (q + 2 + 1), Y ^ m * ((q + 2).choose m : Module.End ℚ V) := by
    rw [add_comm, (Commute.one_right Y).add_pow]
    simp
  rw [hh, hbin, Finset.sum_range_succ', Finset.sum_range_succ'] at hpow
  have hsum : (∑ k ∈ range (q + 1), Y ^ (k + 1 + 1) * (((q + 2).choose (k + 1 + 1) : ℕ) :
      Module.End ℚ V)) + Y * (((q + 2 : ℕ)) : Module.End ℚ V) = 0 := by
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, pow_one,
      Nat.choose_one_right] at hpow
    simpa using hpow
  have term : ∀ k, Y ^ (k + 1 + 1) * (((q + 2).choose (k + 1 + 1) : ℕ) : Module.End ℚ V) =
      ((((q + 2).choose (k + 1 + 1) : ℕ) : ℤ) : ℚ) •
        (((3 : ℚ) ^ (b * (k + 1 + 1))) • C ^ (k + 1 + 1)) := by
    intro k
    rw [natCast_eq, mul_smul_comm, mul_one, hYpow]
  have hYp : ∀ n : ℕ, Y * (n : Module.End ℚ V) = ((3 : ℚ) ^ b) • (((n : ℤ) : ℚ) • C) := by
    intro n
    rw [natCast_eq, mul_smul_comm, mul_one, hY, smul_comm]
  by_cases hp3 : q + 2 = 3
  · have hq : q = 1 := by omega
    subst hq
    rw [Finset.sum_range_succ, Finset.sum_range_one, term, term] at hsum
    have c32 : ((3 : ℕ).choose 2) = 3 := rfl
    have c33 : ((3 : ℕ).choose 3) = 1 := rfl
    simp only [show (1 + 2 : ℕ) = 3 from rfl, c32, c33, zero_add] at hsum
    have hd2 : Div Λ (b + 1 + 1) ((((3 : ℕ) : ℤ) : ℚ) • ((3 : ℚ) ^ (b * 2) • C ^ 2)) := by
      have h1 := div_pow_smul (b * 2) (hCpres.pow 2)
      have h2 : Div Λ (b * 2 + 1) ((((3 : ℕ) : ℤ) : ℚ) • ((3 : ℚ) ^ (b * 2) • C ^ 2)) := by
        intro v hv
        obtain ⟨w, hw, e⟩ := h1 v hv
        exact ⟨w, hw, by
          rw [LinearMap.smul_apply, e, smul_smul, pow_succ]; push_cast; ring_nf⟩
      exact h2.mono (by nlinarith)
    have hd3 : Div Λ (b + 1 + 1) ((((1 : ℕ) : ℤ) : ℚ) • ((3 : ℚ) ^ (b * 3) • C ^ 3)) :=
      ((div_pow_smul (b * 3) (hCpres.pow 3)).int_smul 1).mono (by nlinarith)
    have hd : Div Λ (b + (1 + 1)) (((3 : ℚ) ^ b) • ((((3 : ℕ) : ℤ) : ℚ) • C)) := by
      rw [← hYp, eq_neg_of_add_eq_zero_right hsum, ← add_assoc]
      exact (hd2.add hd3).neg
    have h3C : Div Λ (1 + 1) ((((3 : ℕ) : ℤ) : ℚ) • C) := hd.cancel
    have e3 : ((((3 : ℕ) : ℤ) : ℚ)) • C = ((3 : ℚ) ^ 1) • C := by norm_num
    rw [e3] at h3C
    exact hCnot h3C.cancel
  · -- `p ≠ 3`
    have hrest : Div Λ (b + 1) (∑ k ∈ range (q + 1), Y ^ (k + 1 + 1) *
        (((q + 2).choose (k + 1 + 1) : ℕ) : Module.End ℚ V)) := by
      refine Div.sum _ fun k _ => ?_
      rw [term]
      refine Div.int_smul ?_ _
      exact (div_pow_smul _ (hCpres.pow _)).mono (by nlinarith)
    have hpY : Div Λ (b + 1) (Y * (((q + 2 : ℕ)) : Module.End ℚ V)) := by
      rw [eq_neg_of_add_eq_zero_right hsum]; exact hrest.neg
    have hpC : Div Λ 1 ((((q + 2 : ℕ) : ℤ) : ℚ) • C) := by
      rw [hYp] at hpY
      exact hpY.cancel
    have h3C : Div Λ 1 (((3 : ℤ) : ℚ) • C) := by
      have := div_pow_smul 1 hCpres
      simpa using this
    have hcop : Nat.Coprime (q + 2) 3 := (Nat.coprime_primes hp Nat.prime_three).2 hp3
    have hg := Int.gcd_eq_gcd_ab ((q + 2 : ℕ) : ℤ) 3
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast, hcop.gcd_eq_one,
      Nat.cast_one] at hg
    apply hCnot
    have hlin : C = ((Int.gcdA ((q + 2 : ℕ) : ℤ) 3 : ℤ) : ℚ) • ((((q + 2 : ℕ) : ℤ) : ℚ) • C) +
        ((Int.gcdB ((q + 2 : ℕ) : ℤ) 3 : ℤ) : ℚ) • (((3 : ℤ) : ℚ) • C) := by
      rw [smul_smul, smul_smul, ← add_smul]
      have h1 : ((Int.gcdA ((q + 2 : ℕ) : ℤ) 3 : ℤ) : ℚ) * (((q + 2 : ℕ) : ℤ) : ℚ) +
          ((Int.gcdB ((q + 2 : ℕ) : ℤ) 3 : ℤ) : ℚ) * ((3 : ℤ) : ℚ) = 1 := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hg
        push_cast at this ⊢
        linarith
      rw [h1, one_smul]
    rw [hlin]
    exact (hpC.int_smul _).add (h3C.int_smul _)

/-- **Minkowski's lemma** in the form of Lemma 42.3: an endomorphism of
finite order preserving `Λ` and congruent to `1` modulo three is `1`. -/
theorem eq_one_of_div_three (spans : Submodule.span ℚ (Λ : Set V) = ⊤)
    {k : Module.End ℚ V} (hk : IsOfFinOrder k) (hpres : Preserves Λ k)
    (hdiv : Div Λ 1 (k - 1)) : k = 1 := by
  by_contra hne
  have hord : orderOf k ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hord
  have hpos : 0 < orderOf k := hk.orderOf_pos
  set r := orderOf k / p
  have hr : orderOf (k ^ r) = p := by
    rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hpd) hp.pos).ne' (Nat.div_dvd_of_dvd hpd),
      Nat.div_div_self hpd hpos.ne']
  have hpow : (k ^ r) ^ p = 1 := by rw [← hr]; exact pow_orderOf_eq_one _
  have hdivr : Div Λ 1 (k ^ r - 1) := by
    rw [← geom_sum_mul]
    exact hdiv.mul_left (Preserves.sum _ fun i _ => hpres.pow i)
  have := eq_one_of_prime_order spans hp hpow hdivr
  rw [this, orderOf_one] at hr
  exact hp.one_lt.ne hr

end SymPlGH.Decision.GroupBound
