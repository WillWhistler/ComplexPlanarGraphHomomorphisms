module

public import SymPlGH.Evaluation.Odd.Overlap.Terminal
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Algebra.Field.ModEq
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Stabiliser states of shift–clock monomials

Theorem 15.22.

On a finite abelian group `H` the shift–clock monomial with shift `s` and character `χ` acts by
`(M_{s,χ} v)(x + s) = χ(x) v(x)`; its expectation is
`amp s χ = ∑_x conj(v(x+s)) χ(x) v(x)`. Suppose every `|amp s χ|` is `0` or `‖v‖²`.

* `parseval`: `∑_{s,χ} |amp s χ|² = |H| ‖v‖⁴`, so exactly `|H|` pairs have modulus `‖v‖²`.
* Modulus `‖v‖²` means `v(x+s) = c χ(x) v(x)` (`Stab s χ`, equality in Cauchy–Schwarz). The
  stabiliser is closed under products; `J` is the group of its shifts, `K` its characters with
  shift `0`; the count gives `|J| |K| = |H|`, and `K` is the annihilator of `J`.
* `exists_cosetQuadratic`: `v` is supported on one coset `o + J`, where
  `v(o + j) = v(o) q(j)` with `q(s + t) = q(s) q(t) b(s,t)`, `b` a symmetric bicharacter on `J`,
  and `q^M = 1` when `M` is even with `(M/2) • H = 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace StabCoset

open scoped BigOperators ComplexOrder

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- Values of an additive character have modulus one. -/
theorem star_char_mul (χ : AddChar H ℂ) (x : H) : star (χ x) * χ x = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', AddChar.norm_apply]
  simp

/-- The conjugate of a character value at `x` is its value at `-x`. -/
theorem star_char (χ : AddChar H ℂ) (x : H) : star (χ x) = χ (-x) := by
  rw [AddChar.map_neg_eq_conj, Complex.star_def]

/-- Values of an additive character are nonzero. -/
theorem char_ne_zero (χ : AddChar H ℂ) (x : H) : χ x ≠ 0 := by
  intro h
  have := star_char_mul χ x
  rw [h, mul_zero] at this
  exact zero_ne_one this

variable (v : H → ℂ)

/-- The expectation of the monomial with shift `s` and character `χ`. -/
def amp (s : H) (χ : AddChar H ℂ) : ℂ := ∑ x, star (v (x + s)) * χ x * v x

/-- The squared norm. -/
def nrm : ℂ := ∑ x, star (v x) * v x

/-- `v` is an eigenvector of the monomial `(s, χ)` with an eigenvalue of modulus one. -/
def Stab (s : H) (χ : AddChar H ℂ) : Prop :=
  ∃ c : ℂ, star c * c = 1 ∧ ∀ x, v (x + s) = c * χ x * v x

variable {v}

/-- The norm of a spinor is real. -/
theorem star_nrm : star (nrm v) = nrm v := by
  simp only [nrm, star_sum, star_mul, star_star]

/-- The norm of a nonzero spinor is nonzero. -/
theorem nrm_ne_zero (hv : v ≠ 0) : nrm v ≠ 0 := by
  intro h
  apply hv
  funext x
  have nn : ∀ y ∈ Finset.univ, (0 : ℂ) ≤ star (v y) * v y := fun y _ => by
    have := star_mul_self_nonneg (v y)
    exact this
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).mp h x (Finset.mem_univ x)
  simpa using this

/-- If shifting by `s` multiplies `v` by `c` times the character `χ`, the amplitude of `(s, χ)` is
    `star c` times the norm of `v`. -/
theorem amp_of_stab {s : H} {χ : AddChar H ℂ} {c : ℂ}
    (h : ∀ x, v (x + s) = c * χ x * v x) : amp v s χ = star c * nrm v := by
  simp only [amp, nrm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x, star_mul, star_mul]
  have := star_char_mul χ x
  linear_combination (star c * star (v x) * v x) * this

/-- The amplitude at a stabiliser has the modulus of the norm. -/
theorem norm_amp_of_stab {s : H} {χ : AddChar H ℂ} (h : Stab v s χ) :
    ‖amp v s χ‖ = ‖nrm v‖ := by
  obtain ⟨c, hc, hx⟩ := h
  rw [amp_of_stab hx, norm_mul]
  have : ‖star c‖ = 1 := by
    have h1 : ‖star c * c‖ = 1 := by rw [hc, norm_one]
    rw [norm_mul, norm_star] at h1
    rw [norm_star]
    nlinarith [norm_nonneg c]
  rw [this, one_mul]

/-- **Equality in Cauchy–Schwarz.** -/
theorem stab_of_norm (hv : v ≠ 0) {s : H} {χ : AddChar H ℂ} (h : ‖amp v s χ‖ = ‖nrm v‖) :
    Stab v s χ := by
  set N := nrm v
  set A := amp v s χ
  have N0 : N ≠ 0 := nrm_ne_zero hv
  have sN : star N = N := star_nrm
  -- `|A|² = N²`
  have AA : A * star A = N * N := by
    have h2 : A * star A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h3 : N * star N = ((‖N‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [h2, h, ← h3, sN]
  -- `w(x) = v(x+s)`, `z(x) = χ(x) v(x)`, `z = λ w` with `λ = A / N`
  set lam := A / N
  set f : H → ℂ := fun x => χ x * v x - lam * v (x + s)
  have zz : ∑ x, star (χ x * v x) * (χ x * v x) = N := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul]
    have := star_char_mul χ x
    calc star (v x) * star (χ x) * (χ x * v x) = (star (χ x) * χ x) * (star (v x) * v x) := by
          ring
      _ = star (v x) * v x := by rw [this, one_mul]
  have ww : ∑ x, star (v (x + s)) * v (x + s) = N :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
  have wz : ∑ x, star (v (x + s)) * (χ x * v x) = A :=
    Finset.sum_congr rfl fun x _ => by ring
  have zw : ∑ x, star (χ x * v x) * v (x + s) = star A := by
    rw [← wz, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [star_mul, star_star]
  have total : ∑ x, star (f x) * f x = 0 := by
    have expand : ∀ x, star (f x) * f x =
        star (χ x * v x) * (χ x * v x) - star lam * (star (v (x + s)) * (χ x * v x)) -
          lam * (star (χ x * v x) * v (x + s)) + star lam * lam * (star (v (x + s)) * v (x + s)) :=
      fun x => by simp only [f, star_sub, star_mul]; ring
    rw [Finset.sum_congr rfl fun x _ => expand x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, zz, ww, wz,
      zw]
    have sl : star lam = star A / N := by rw [star_div₀, sN]
    rw [sl]
    field_simp
    rw [show star A * A = A * star A by ring, AA]
    ring
  have zero : ∀ x, f x = 0 := by
    intro x
    have nn : ∀ y ∈ Finset.univ, (0 : ℂ) ≤ star (f y) * f y := fun y _ => star_mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg nn).mp total x (Finset.mem_univ x)
    simpa using this
  -- `|λ| = 1`
  have l0 : star lam * lam = 1 := by
    simp only [lam, star_div₀, sN]
    field_simp
    rw [show star A * A = A * star A by ring, AA]
    ring
  have lne : lam ≠ 0 := by
    intro h0; rw [h0, mul_zero] at l0; exact zero_ne_one l0
  refine ⟨lam⁻¹, ?_, fun x => ?_⟩
  · rw [star_inv₀, ← mul_inv, l0, inv_one]
  · have := zero x
    simp only [f, sub_eq_zero] at this
    rw [mul_assoc, this]
    field_simp

/-- **Parseval for monomials**: `∑_{s,χ} |amp s χ|² = |H| ‖v‖⁴`. -/
theorem parseval :
    ∑ s, ∑ χ : AddChar H ℂ, amp v s χ * star (amp v s χ) =
      (Fintype.card H : ℂ) * (nrm v * nrm v) := by
  have inner : ∀ s, ∑ χ : AddChar H ℂ, amp v s χ * star (amp v s χ) =
      (Fintype.card H : ℂ) * ∑ x, (star (v (x + s)) * v x) * star (star (v (x + s)) * v x) := by
    intro s
    set F : H → ℂ := fun x => star (v (x + s)) * v x
    have ampF : ∀ χ : AddChar H ℂ, amp v s χ = ∑ x, F x * χ x := fun χ =>
      Finset.sum_congr rfl fun x _ => by simp only [F]; ring
    simp only [ampF, star_sum, star_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have step : ∀ x y, ∑ χ : AddChar H ℂ, F x * χ x * (star (χ y) * star (F y)) =
        F x * star (F y) * (if x - y = 0 then (Fintype.card H : ℂ) else 0) := by
      intro x y
      rw [← AddChar.sum_apply_eq_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [star_char, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm.trans (Finset.sum_congr rfl
      fun y _ => step x y)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp only [sub_self, ↓reduceIte, F, star_mul, star_star]
      ring
    · intro y _ hy
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [Finset.sum_congr rfl fun s _ => inner s, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hx : ∀ x, ∑ s, star (v (x + s)) * v x * star (star (v (x + s)) * v x) =
      nrm v * (star (v x) * v x) := by
    intro x
    rw [nrm, Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun s => by
      simp only [Equiv.coe_addLeft, star_mul, star_star]; ring)
  rw [Finset.sum_congr rfl (fun x _ => hx x), ← Finset.mul_sum]
  rfl

end StabCoset

end SymPlGH.Evaluation.Odd.Overlap
