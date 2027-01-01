module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# Conditioning a Gaussian sum

See Lemma 10.8. A Boolean sum `A = ∑_{z ∈ 𝔽₂ⁿ} i^{Q(z)}` whose
exponent `Q` modulo four has polar form `2 D` for an `𝔽₂`-bilinear `D`
satisfies
`|A|² = 2ⁿ ∑_{h ∈ rad D} i^{Q(h) - Q(0)}`, and the summand is a
character on the radical, so `|A|²` is `0` or `2^{n + dim rad D}`. A
Gaussian integer of norm `2^j` is a unit times `(1+i)^j`. Hence two
nonzero such sums with the same polar form differ by a fourth root of
unity (`gaussSum_ratio_isOfFinOrder`), so the nonzero sums at one
coordinate differ by Gaussian units.
-/

@[expose] public section

namespace SymPlGH.Hardness.Ordinary

open Complex
open scoped ComplexConjugate Classical

/-! ### Powers of `i` indexed by residues modulo four -/

/-- `i` to a residue modulo four. -/
noncomputable def ipow (a : ZMod 4) : ℂ := I ^ a.val

/-- Powers of `i` depend only on the exponent modulo four. -/
alias I_pow_mod_four := Complex.I_pow_eq_pow_mod

/-- The map `a ↦ i ^ a` on `ZMod 4` is a homomorphism. -/
theorem ipow_add (a b : ZMod 4) : ipow (a + b) = ipow a * ipow b := by
  unfold ipow
  rw [ZMod.val_add, ← I_pow_mod_four, pow_add]

/-- `i ^ 0 = 1`. -/
theorem ipow_zero : ipow 0 = 1 := by simp [ipow]

/-- Every power of `i` has unit modulus. -/
theorem ipow_mul_conj (a : ZMod 4) : ipow a * conj (ipow a) = 1 := by
  unfold ipow
  rw [Complex.mul_conj, map_pow, Complex.normSq_I, one_pow, Complex.ofReal_one]

/-- `i ^ (-a)` is the conjugate of `i ^ a`. -/
theorem ipow_neg (a : ZMod 4) : ipow (-a) = conj (ipow a) := by
  have h1 : ipow (-a) * ipow a = 1 := by rw [← ipow_add, neg_add_cancel, ipow_zero]
  have h2 := ipow_mul_conj a
  have h0 : ipow a ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    exact zero_ne_one h2
  calc ipow (-a) = ipow (-a) * (ipow a * conj (ipow a)) := by rw [h2, mul_one]
    _ = conj (ipow a) := by rw [← mul_assoc, h1, one_mul]

/-- `i ^ (a - b) = i ^ a · conj(i ^ b)`. -/
theorem ipow_sub (a b : ZMod 4) : ipow (a - b) = ipow a * conj (ipow b) := by
  rw [sub_eq_add_neg, ipow_add, ipow_neg]

/-- The sign `(-1)^d` of a bit, as `i^{2d}`. -/
noncomputable def bitSign (d : ZMod 2) : ℂ := ipow (2 * (d.val : ZMod 4))

/-- The sign of a sum of bits is the product of the signs. -/
theorem bitSign_add (d e : ZMod 2) : bitSign (d + e) = bitSign d * bitSign e := by
  unfold bitSign
  rw [← ipow_add]
  fin_cases d <;> fin_cases e <;> rfl

/-- The sign of the zero bit is one. -/
theorem bitSign_zero : bitSign 0 = 1 := by
  unfold bitSign
  simp [ipow]

/-- The sign of the one bit is minus one. -/
theorem bitSign_one : bitSign 1 = -1 := by
  unfold bitSign ipow
  have : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := rfl
  rw [this, I_sq]

/-! ### The Boolean setting -/

variable {n : ℕ}

/-- The Boolean sum `∑_z i^{Q(z)}`. -/
noncomputable def gaussSum (Q : (Fin n → ZMod 2) → ZMod 4) : ℂ := ∑ z, ipow (Q z)

/-- The polar form of `Q` is twice the bilinear form `D` Lemma 10.8. -/
def PolarForm (Q : (Fin n → ZMod 2) → ZMod 4)
    (D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ z h, Q (z + h) - Q z - Q h + Q 0 = 2 * ((D z h).val : ZMod 4)

/-- The radical: `h` with `D z h = 0` for every `z`. -/
def polarRad (D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker D.flip

/-- A vector lies in the radical exactly when it pairs to zero with everything. -/
theorem mem_polarRad {D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    {h : Fin n → ZMod 2} : h ∈ polarRad D ↔ ∀ z, D z h = 0 := by
  simp only [polarRad, LinearMap.mem_ker]
  constructor
  · intro hh z
    have := LinearMap.congr_fun hh z
    simpa using this
  · intro hh
    refine LinearMap.ext fun z => ?_
    simpa using hh z

/-- There are `2 ^ n` vectors in `(ZMod 2) ^ n`. -/
theorem card_boolVec : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

/-- A character sum over `𝔽₂ⁿ`: `∑_w (-1)^{f w}` is `2ⁿ` or `0`. -/
theorem sum_bitSign (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∑ w, bitSign (f w) = if f = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with hf
  · subst hf
    simp only [LinearMap.zero_apply, bitSign_zero, Finset.sum_const, Finset.card_univ,
      card_boolVec, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · obtain ⟨w0, hw0⟩ : ∃ w0, f w0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (LinearMap.ext hall)
    have h1 : f w0 = 1 := by
      have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact key _ hw0
    set S := ∑ w, bitSign (f w)
    have hS : S = -S := by
      calc S = ∑ w, bitSign (f (w + w0)) :=
            (Equiv.sum_comp (Equiv.addRight w0) (fun w => bitSign (f w))).symm
        _ = ∑ w, -bitSign (f w) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [map_add, bitSign_add, h1, bitSign_one, mul_neg_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this

/-- **The squared norm of a conditioned Gaussian sum** (Lemma 10.8):
`A Ā = 2ⁿ ∑_{h ∈ rad D} i^{Q(h) - Q(0)}`. -/
theorem gaussSum_mul_conj {Q : (Fin n → ZMod 2) → ZMod 4}
    {D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hQ : PolarForm Q D) :
    gaussSum Q * conj (gaussSum Q) =
      (2 : ℂ) ^ n * ∑ h, if h ∈ polarRad D then ipow (Q h - Q 0) else 0 := by
  unfold gaussSum
  rw [map_sum, Finset.sum_mul_sum]
  have step : ∀ z w, ipow (Q z) * conj (ipow (Q w)) = ipow (Q z - Q w) := fun z w =>
    (ipow_sub _ _).symm
  simp only [step]
  rw [Finset.sum_comm]
  have shift : ∀ w, ∑ z, ipow (Q z - Q w) = ∑ h, ipow (Q (w + h) - Q w) := fun w =>
    (Equiv.sum_comp (Equiv.addLeft w) (fun z => ipow (Q z - Q w))).symm
  simp only [shift]
  have polar : ∀ w h, ipow (Q (w + h) - Q w) = ipow (Q h - Q 0) * bitSign (D.flip h w) := by
    intro w h
    have e : Q (w + h) - Q w = (Q h - Q 0) + 2 * ((D w h).val : ZMod 4) := by
      rw [← hQ w h]; ring
    rw [e, ipow_add]
    rfl
  simp only [polar]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_bitSign]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hmem : h ∈ polarRad D ↔ D.flip h = 0 := LinearMap.mem_ker
  by_cases hh : D.flip h = 0
  · have hh' := hmem.mpr hh
    simp only [hh, hh', ↓reduceIte]; ring
  · have hh' : h ∉ polarRad D := fun m => hh (hmem.mp m)
    simp only [hh, hh', ↓reduceIte]; ring

/-- On the radical, `h ↦ i^{Q(h) - Q(0)}` is a character, so its sum is
zero or the order of the radical. -/
theorem radSum_eq {Q : (Fin n → ZMod 2) → ZMod 4}
    {D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hQ : PolarForm Q D) :
    (∑ h, if h ∈ polarRad D then ipow (Q h - Q 0) else 0) = 0 ∨
      (∑ h, if h ∈ polarRad D then ipow (Q h - Q 0) else 0) =
        (Nat.card (polarRad D) : ℂ) := by
  classical
  set f : (Fin n → ZMod 2) → ℂ := fun h => if h ∈ polarRad D then ipow (Q h - Q 0) else 0
  have hchar : ∀ h0 ∈ polarRad D, ∀ h, f (h + h0) = ipow (Q h0 - Q 0) * f h := by
    intro h0 hh0 h
    by_cases hh : h ∈ polarRad D
    · have hs : h + h0 ∈ polarRad D := (polarRad D).add_mem hh hh0
      simp only [f, hs, hh, ↓reduceIte]
      have hd : D h h0 = 0 := mem_polarRad.mp hh0 h
      have e : Q (h + h0) - Q 0 = (Q h0 - Q 0) + (Q h - Q 0) := by
        have := hQ h h0
        rw [hd] at this
        simp only [ZMod.val_zero, Nat.cast_zero, mul_zero] at this
        linear_combination this
      rw [e, ipow_add]
    · have hs : h + h0 ∉ polarRad D := by
        intro m
        apply hh
        have := (polarRad D).sub_mem m hh0
        simpa using this
      simp only [f, hs, hh, ↓reduceIte, mul_zero]
  by_cases triv : ∀ h0 ∈ polarRad D, ipow (Q h0 - Q 0) = 1
  · right
    have : ∀ h, f h = if h ∈ polarRad D then 1 else 0 := by
      intro h
      simp only [f]
      split_ifs with hh
      · exact triv h hh
      · rfl
    change ∑ h, f h = _
    simp only [this, Finset.sum_boole]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · left
    push Not at triv
    obtain ⟨h0, hh0, hne⟩ := triv
    set S := ∑ h, f h
    have hS : S = ipow (Q h0 - Q 0) * S := by
      calc S = ∑ h, f (h + h0) := (Equiv.sum_comp (Equiv.addRight h0) f).symm
        _ = ipow (Q h0 - Q 0) * S := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => hchar h0 hh0 h
    have : (1 - ipow (Q h0 - Q 0)) * S = 0 := by linear_combination hS
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linear_combination -h) hne
    · exact h

/-- **(Lemma 10.8), squared norm**: `A Ā` is `0` or `2^{n + dim rad D}`. -/
theorem gaussSum_mul_conj_eq {Q : (Fin n → ZMod 2) → ZMod 4}
    {D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hQ : PolarForm Q D) :
    gaussSum Q * conj (gaussSum Q) = 0 ∨
      gaussSum Q * conj (gaussSum Q) =
        (2 : ℂ) ^ (n + Module.finrank (ZMod 2) (polarRad D)) := by
  rw [gaussSum_mul_conj hQ]
  rcases radSum_eq hQ with h | h
  · left; rw [h, mul_zero]
  · right
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [h, pow_add, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := polarRad D),
      Nat.card_zmod]
    push_cast
    rfl

/-! ### Gaussian integers of norm a power of two -/

/-- A complex number with integer coordinates. -/
def IsGaussInt (z : ℂ) : Prop := ∃ a b : ℤ, z = a + b * I

/-- The sum of two Gaussian integers is a Gaussian integer. -/
theorem IsGaussInt.add {z w : ℂ} (hz : IsGaussInt z) (hw : IsGaussInt w) :
    IsGaussInt (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

/-- A Gaussian integer times `i` is a Gaussian integer. -/
theorem IsGaussInt.mul_I {z : ℂ} (hz : IsGaussInt z) : IsGaussInt (z * I) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨-b, a, by push_cast; ring_nf; rw [I_sq]; ring⟩

/-- Every power of `i` is a Gaussian integer. -/
theorem isGaussInt_I_pow (k : ℕ) : IsGaussInt (I ^ k) := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul_I

/-- Every Gaussian sum is a Gaussian integer. -/
theorem isGaussInt_gaussSum (Q : (Fin n → ZMod 2) → ZMod 4) : IsGaussInt (gaussSum Q) := by
  unfold gaussSum
  induction (Finset.univ : Finset (Fin n → ZMod 2)) using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (isGaussInt_I_pow _).add ih

/-- A Gaussian integer of norm `2^j` is a unit times `(1+i)^j`. -/
theorem gauss_norm_two_pow : ∀ (j : ℕ) (a b : ℤ), a ^ 2 + b ^ 2 = 2 ^ j →
    ∃ k : ℕ, (a + b * I : ℂ) = I ^ k * (1 + I) ^ j
  | 0, a, b, h => by
    have ha : a ≤ 1 := by nlinarith
    have ha' : -1 ≤ a := by nlinarith
    have hb : b ≤ 1 := by nlinarith
    have hb' : -1 ≤ b := by nlinarith
    interval_cases a <;> interval_cases b
    · norm_num at h
    · exact ⟨2, by push_cast; rw [I_sq]; ring⟩
    · norm_num at h
    · exact ⟨3, by push_cast; rw [pow_succ, I_sq]; ring⟩
    · norm_num at h
    · exact ⟨1, by push_cast; ring⟩
    · norm_num at h
    · exact ⟨0, by push_cast; ring⟩
    · norm_num at h
  | j + 1, a, b, h => by
    have hpar : 2 ∣ a + b := by
      have h2 : (2 : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨2 ^ j, by rw [h, pow_succ]; ring⟩
      have : a ^ 2 + b ^ 2 = (a + b) ^ 2 - 2 * (a * b) := by ring
      rw [this] at h2
      have h3 : (2 : ℤ) ∣ (a + b) ^ 2 := by
        have := dvd_add h2 (dvd_mul_right 2 (a * b))
        simpa using this
      exact Int.prime_two.dvd_of_dvd_pow h3
    obtain ⟨s, hs⟩ := hpar
    have hb' : b - a = 2 * (s - a) := by linarith
    set c := s - a
    have hnorm : s ^ 2 + c ^ 2 = 2 ^ j := by
      have : 2 * (s ^ 2 + c ^ 2) = a ^ 2 + b ^ 2 := by
        have ha : a = s - c := by simp only [c]; ring
        have hb : b = s + c := by linarith
        rw [ha, hb]; ring
      have h2 : 2 * (s ^ 2 + c ^ 2) = 2 * 2 ^ j := by rw [this, h, pow_succ, mul_comm]
      linarith
    obtain ⟨k, hk⟩ := gauss_norm_two_pow j s c hnorm
    refine ⟨k, ?_⟩
    have ha : (a : ℂ) = s - c := by
      have : a = s - c := by simp only [c]; ring
      rw [this]; push_cast; ring
    have hb : (b : ℂ) = s + c := by
      have : b = s + c := by linarith
      rw [this]; push_cast; ring
    rw [ha, hb, pow_succ, ← mul_assoc, ← hk]
    ring_nf
    rw [I_sq]
    ring

/-- The squared modulus of `a + b i` is `a ^ 2 + b ^ 2`. -/
theorem normSq_gauss (a b : ℤ) : normSq (a + b * I : ℂ) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  rw [Complex.normSq_apply]
  simp
  ring

/-- Two Gaussian integers of the same squared norm `2^j` differ by a
fourth root of unity. -/
theorem gauss_ratio_isOfFinOrder {z w : ℂ} (hz : IsGaussInt z) (hw : IsGaussInt w) (j : ℕ)
    (hzj : z * conj z = (2 : ℂ) ^ j) (hwj : w * conj w = (2 : ℂ) ^ j) :
    IsOfFinOrder (z / w) := by
  have key : ∀ {u : ℂ}, IsGaussInt u → u * conj u = (2 : ℂ) ^ j →
      ∃ k : ℕ, u = I ^ k * (1 + I) ^ j := by
    intro u hu huj
    obtain ⟨a, b, rfl⟩ := hu
    apply gauss_norm_two_pow
    rw [Complex.mul_conj, normSq_gauss] at huj
    exact_mod_cast huj
  obtain ⟨k, rfl⟩ := key hz hzj
  obtain ⟨k', rfl⟩ := key hw hwj
  have h1 : (1 + I) ^ j ≠ 0 := pow_ne_zero _ (by
    intro h
    have := congrArg Complex.re h
    simp at this)
  have hI : ∀ m : ℕ, I ^ m ≠ 0 := fun m => pow_ne_zero _ I_ne_zero
  rw [mul_div_mul_right _ _ h1]
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨4, by norm_num, ?_⟩
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k 4, mul_comm k' 4, pow_mul, pow_mul, I_pow_four,
    one_pow, one_pow, div_one]

/-- **(Lemma 10.8)**: two nonzero conditioned Gaussian sums with the same polar
form differ by a Gaussian unit, a fourth root of unity. -/
theorem gaussSum_ratio_isOfFinOrder {Q Q' : (Fin n → ZMod 2) → ZMod 4}
    {D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hQ : PolarForm Q D) (hQ' : PolarForm Q' D) (h0 : gaussSum Q ≠ 0) (h0' : gaussSum Q' ≠ 0) :
    IsOfFinOrder (gaussSum Q / gaussSum Q') := by
  have nz : ∀ {u : ℂ}, u ≠ 0 → u * conj u ≠ 0 := fun hu =>
    mul_ne_zero hu ((map_ne_zero _).mpr hu)
  exact gauss_ratio_isOfFinOrder (isGaussInt_gaussSum Q) (isGaussInt_gaussSum Q') _
    ((gaussSum_mul_conj_eq hQ).resolve_left (nz h0))
    ((gaussSum_mul_conj_eq hQ').resolve_left (nz h0'))

end SymPlGH.Hardness.Ordinary
