module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Defs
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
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
# The terminal overlap: quadratic phases on cosets and their elimination

Theorem 15.22 (a joint eigenvector of
such a stabiliser has affine support and quadratic phase, and eliminating a coordinate of a
coset phase keeps this class). The terminal overlap is compiled as coset constraints and a
quadratic phase.

The coordinate group is a finite additive commutative group `G`; phases are complex
numbers of modulus one, written `star z * z = 1`.

* `quadraticPhase_of_shifts`: Lemma 10.8, for a joint eigenvector `v` of shift-clock
  monomials `v(x+t) = c_t χ_t(x) v(x)` and a base point `a` with `v(a) ≠ 0`, the normalized
  amplitude `q(t) = v(a+t)/v(a)` satisfies `q(s+t) = q(s) q(t) χ_t(s)`, its polar is
  symmetric, and `v` is supported on the whole coset `a + J` (`support_of_shifts`).
* `characterSum_eq`: the sum of a character of a finite group is `|G|` or `0`.
* `gaussSum_normSq`: Lemma 10.8, for a quadratic phase `q` with polar `b` and a character
  `χ`, `|∑_k q(k) χ(k)|² = |K| ∑_{r ∈ rad b} q(r) χ(r)`.
* `gaussSum_normSq_radical`: on the radical `q χ` is a character, so the fibre sum survives
  exactly when `q χ` is trivial on the radical (a character equation, hence a coset
  condition), and then its squared modulus is the constant `|K| · |rad b|`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open scoped BigOperators

/-! ## Characters of finite groups -/

section Characters

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A character `G → ℂ` (multiplicative on sums). -/
def IsCharacter (χ : G → ℂ) : Prop := ∀ s t, χ (s + t) = χ s * χ t

/-- **Character sums.** A character of a finite group sums to `|G|` if it is trivial and to
`0` otherwise. -/
theorem characterSum_eq {χ : G → ℂ} (hχ : IsCharacter χ) :
    ∑ g, χ g = if ∀ g, χ g = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨g₀, hg₀⟩ := h
    have shift : ∑ g, χ g = χ g₀ * ∑ g, χ g := by
      rw [Finset.mul_sum]
      calc ∑ g, χ g = ∑ g, χ (g₀ + g) :=
            (Fintype.sum_equiv (Equiv.addLeft g₀) _ _ (fun _ => rfl)).symm
        _ = ∑ g, χ g₀ * χ g := Finset.sum_congr rfl fun g _ => hχ g₀ g
    have : (1 - χ g₀) * ∑ g, χ g = 0 := by rw [sub_mul, one_mul, ← shift, sub_self]
    rcases mul_eq_zero.mp this with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm hg₀
    · exact h2

end Characters

/-! ## Quadratic phases from shift equations -/

section Shifts

variable {D : Type} [AddCommGroup D]

/-- **(Lemma 10.8).** Let `v` be a joint eigenvector of the monomials `x ↦ x + t` composed with
the clock characters, `v(x + t) = c_t χ_t(x) v(x)` for `t` in a subgroup `J`, with nonzero
scalars `c_t` and nowhere-vanishing characters `χ_t`. At a base point with `v(a) ≠ 0` the
normalized amplitude `q(t) = v(a+t)/v(a)` satisfies the quadratic phase identity
`q(s+t) = q(s) q(t) χ_t(s)` on `J`. -/
theorem quadraticPhase_of_shifts (J : AddSubgroup D) (v : D → ℂ) (c : D → ℂ) (χ : D → D → ℂ)
    (hχ : ∀ t, IsCharacter (χ t)) (shift : ∀ t ∈ J, ∀ x, v (x + t) = c t * χ t x * v x)
    {a : D} (ha : v a ≠ 0) {s t : D} (ht : t ∈ J) :
    v (a + (s + t)) / v a = (v (a + s) / v a) * (v (a + t) / v a) * χ t s := by
  have e1 : v (a + (s + t)) = c t * χ t (a + s) * v (a + s) := by
    rw [← add_assoc]; exact shift t ht (a + s)
  have e2 : v (a + t) = c t * χ t a * v a := shift t ht a
  rw [e1, e2, hχ t a s]
  field_simp

/-- The support of such an eigenvector contains the whole coset `a + J` when the scalars and
characters do not vanish (Theorem 15.22: the shifts propagate any nonzero entry over that
coset). -/
theorem support_of_shifts (J : AddSubgroup D) (v : D → ℂ) (c : D → ℂ) (χ : D → D → ℂ)
    (shift : ∀ t ∈ J, ∀ x, v (x + t) = c t * χ t x * v x) (hc : ∀ t ∈ J, c t ≠ 0)
    (hχ0 : ∀ t x, χ t x ≠ 0) {a : D} (ha : v a ≠ 0) {t : D} (ht : t ∈ J) : v (a + t) ≠ 0 := by
  rw [shift t ht a]
  exact mul_ne_zero (mul_ne_zero (hc t ht) (hχ0 t a)) ha

/-- The polar of the quadratic phase is symmetric on `J` (Theorem 15.22: by
interchanging `s, t`). -/
theorem polar_symm (J : AddSubgroup D) (v : D → ℂ) (c : D → ℂ) (χ : D → D → ℂ)
    (hχ : ∀ t, IsCharacter (χ t)) (shift : ∀ t ∈ J, ∀ x, v (x + t) = c t * χ t x * v x)
    (hc : ∀ t ∈ J, c t ≠ 0) (hχ0 : ∀ t x, χ t x ≠ 0) {a : D} (ha : v a ≠ 0) {s t : D}
    (hs : s ∈ J) (ht : t ∈ J) : χ t s = χ s t := by
  have h1 := quadraticPhase_of_shifts J v c χ hχ shift ha (s := s) ht
  have h2 := quadraticPhase_of_shifts J v c χ hχ shift ha (s := t) hs
  rw [add_comm t s] at h2
  have ns : v (a + s) / v a ≠ 0 := div_ne_zero (support_of_shifts J v c χ shift hc hχ0 ha hs) ha
  have nt : v (a + t) / v a ≠ 0 := div_ne_zero (support_of_shifts J v c χ shift hc hχ0 ha ht) ha
  have := h1.symm.trans h2
  rw [mul_comm (v (a + t) / v a) (v (a + s) / v a)] at this
  exact mul_left_cancel₀ (mul_ne_zero ns nt) this

end Shifts

/-! ## Elimination of a coordinate: Gauss sums -/

section Gauss

variable {K : Type} [AddCommGroup K] [Fintype K]

/-- A quadratic phase on `K` with polar `b`: `q(s+t) = q(s) q(t) b(s,t)`, `|q| = 1`, `b` a
bicharacter Lemma 10.8. -/
structure IsQuadraticPhase (q : K → ℂ) (b : K → K → ℂ) : Prop where
  polar : ∀ s t, q (s + t) = q s * q t * b s t
  unit : ∀ s, star (q s) * q s = 1
  left : ∀ t, IsCharacter fun s => b s t

/-- The radical of the polar: `{r | ∀ l, b(l, r) = 1}`. -/
def polarRadical (b : K → K → ℂ) : Set K := {r | ∀ l, b l r = 1}

open Classical in
/-- **Theorem 15.22, elimination.** For a quadratic phase `q` with polar `b` and a character `χ`
of modulus one, `|∑_k q(k) χ(k)|² = |K| ∑_{r ∈ rad b} q(r) χ(r)` (subtracting two indices gives
the squared modulus `|K| ∑_{r ∈ rad(b|_K)} q(r) b(w,r)`). -/
theorem gaussSum_normSq {q : K → ℂ}
    {b : K → K → ℂ} (hq : IsQuadraticPhase q b) {χ : K → ℂ} (hχ : IsCharacter χ)
    (hχu : ∀ s, star (χ s) * χ s = 1) :
    (∑ k, q k * χ k) * star (∑ k, q k * χ k) =
      (Fintype.card K : ℂ) * ∑ r ∈ Finset.univ.filter (· ∈ polarRadical b), q r * χ r := by
  classical
  rw [star_sum, Finset.sum_mul_sum]
  -- reindex `k = l + r`
  have reindex : ∀ l, ∑ k, q k * χ k * star (q l * χ l) =
      ∑ r, q r * χ r * b l r := by
    intro l
    calc ∑ k, q k * χ k * star (q l * χ l)
        = ∑ r, q (l + r) * χ (l + r) * star (q l * χ l) :=
          (Fintype.sum_equiv (Equiv.addLeft l) _ _ (fun _ => rfl)).symm
      _ = ∑ r, q r * χ r * b l r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hq.polar, hχ, star_mul]
          have u1 := hq.unit l
          have u2 := hχu l
          calc q l * q r * b l r * (χ l * χ r) * (star (χ l) * star (q l))
              = (star (q l) * q l) * (star (χ l) * χ l) * (q r * χ r * b l r) := by ring
            _ = q r * χ r * b l r := by rw [u1, u2, one_mul, one_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => reindex l, Finset.sum_comm]
  have inner : ∀ r, ∑ l, q r * χ r * b l r =
      if r ∈ polarRadical b then (Fintype.card K : ℂ) * (q r * χ r) else 0 := by
    intro r
    rw [← Finset.mul_sum, characterSum_eq (hq.left r)]
    by_cases hr : r ∈ polarRadical b
    · have : ∀ g, b g r = 1 := hr
      simp only [this, implies_true, ↓reduceIte, hr]
      ring
    · have : ¬ ∀ g, b g r = 1 := hr
      simp only [this, ↓reduceIte, hr, mul_zero]
  rw [Finset.sum_congr rfl fun r _ => inner r, Finset.mul_sum, Finset.sum_filter]

omit [Fintype K] in
/-- On the radical the quadratic phase is a character (its polar is trivial there). -/
theorem IsQuadraticPhase.character_on_radical {q : K → ℂ} {b : K → K → ℂ}
    (hq : IsQuadraticPhase q b) {s r : K} (hr : r ∈ polarRadical b) :
    q (s + r) = q s * q r := by
  rw [hq.polar, show b s r = 1 from hr s, mul_one]

open Classical in
/-- **(Lemma 10.8), survival.** When the radical is a subgroup `R`, the fibre sum survives
exactly when `q χ` is trivial on `R` (a character equation on a subgroup, hence a coset
condition on the lift), and then its squared modulus is `|K| · |R|`, a constant. -/
theorem gaussSum_normSq_radical (R : AddSubgroup K) {q : K → ℂ} {b : K → K → ℂ}
    (hq : IsQuadraticPhase q b) (hR : ∀ r, r ∈ R ↔ r ∈ polarRadical b) {χ : K → ℂ}
    (hχ : IsCharacter χ) (hχu : ∀ s, star (χ s) * χ s = 1) :
    (∑ k, q k * χ k) * star (∑ k, q k * χ k) =
      if ∀ r ∈ R, q r * χ r = 1 then (Fintype.card K : ℂ) * (Fintype.card R : ℂ) else 0 := by
  classical
  rw [gaussSum_normSq hq hχ hχu]
  -- the sum over the radical is a character sum on `R`
  have conv : ∑ r ∈ Finset.univ.filter (· ∈ polarRadical b), q r * χ r =
      ∑ r : R, q r * χ r := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ R)) (by simp) (fun a => q a * χ a),
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hR]
  rw [conv]
  have hchar : IsCharacter (fun r : R => q r * χ r) := by
    intro s t
    change q (↑s + ↑t) * χ (↑s + ↑t) = q s * χ s * (q t * χ t)
    rw [hq.character_on_radical ((hR t).mp t.2), hχ]
    ring
  rw [characterSum_eq hchar]
  by_cases h : ∀ r ∈ R, q r * χ r = 1
  · have h' : ∀ g : R, q g * χ g = 1 := fun g => h g g.2
    simp only [h', implies_true, ↓reduceIte]
    split_ifs
    rfl
  · have h' : ¬ ∀ g : R, q g * χ g = 1 := fun h'' => h fun r hr => h'' ⟨r, hr⟩
    simp only [h', ↓reduceIte, mul_zero]
    split_ifs
    rfl

end Gauss

end SymPlGH.Evaluation.Odd.Overlap
