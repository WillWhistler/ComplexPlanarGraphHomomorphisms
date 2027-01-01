module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Monomial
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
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
# Closed columns of a Hadamard matrix form a character table

See Lemma 35.5: the `h`
columns of `u_(iX)` are distinct vectors whose entries have modulus one; they are closed under entrywise
products and include the column of ones at `i`, hence form a finite abelian group, and `j *_i k := b` carries
the group law over to `O`, with identity `i`. Each row of `u_(iX)` is a character of `(O, *_i)`, distinct rows
by orthogonality, and `(O, *_i)` has `h` characters; hence `u_(iX)` is the character table of `(O, *_i)` with
its rows in some order.

* `exists_groupLaw_of_closedColumns`: the columns of a complex Hadamard
  matrix with unimodular entries, a column of ones at `i` and closed under
  entrywise products carry an abelian group law on the column labels with
  identity `i`, and every row is a character of it.
* `exists_rowPerm_of_sameLaw`: two such matrices whose rows are characters
  of one law differ by a permutation of rows. Every character of the law is
  a row, since distinct characters are orthogonal (translation invariance)
  and the rows span.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open scoped BigOperators Matrix

variable {h : ℕ}

/-- For a square complex matrix with `u uᴴ = h I` and `h > 0`, also `uᴴ u = h I`. -/
theorem conjTranspose_mul_of_hadamard {u : Matrix (Fin h) (Fin h) ℂ}
    (orth : u * uᴴ = (h : ℂ) • 1) (hh : 0 < h) : uᴴ * u = (h : ℂ) • 1 := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : u * ((h : ℂ)⁻¹ • uᴴ) = 1 := by
    rw [Matrix.mul_smul, orth, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  calc uᴴ * u = (h : ℂ) • ((h : ℂ)⁻¹ • (uᴴ * u)) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = (h : ℂ) • 1 := by rw [h2]

/-- Columns of a Hadamard matrix are distinct. -/
theorem col_injective {u : Matrix (Fin h) (Fin h) ℂ} (orth : u * uᴴ = (h : ℂ) • 1) (hh : 0 < h)
    {j k : Fin h} (hjk : ∀ a, u a j = u a k) : j = k := by
  have hc := conjTranspose_mul_of_hadamard orth hh
  have e := congrFun (congrFun hc j) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  by_contra hne
  rw [ite_eq_right hne, mul_zero] at e
  have e2 := congrFun (congrFun hc j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at e2
  have : (∑ a, star (u a j) * u a k) = ∑ a, star (u a j) * u a j :=
    Finset.sum_congr rfl fun a _ => by rw [hjk a]
  rw [this, e2] at e
  exact (by exact_mod_cast hh.ne' : (h : ℂ) ≠ 0) e

/-- Rows of a Hadamard matrix are distinct. -/
theorem row_injective {u : Matrix (Fin h) (Fin h) ℂ} (orth : u * uᴴ = (h : ℂ) • 1) (hh : 0 < h)
    {a b : Fin h} (hab : ∀ j, u a j = u b j) : a = b := by
  have e := congrFun (congrFun orth a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  by_contra hne
  rw [ite_eq_right hne, mul_zero] at e
  have e2 := congrFun (congrFun orth b) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at e2
  have : (∑ j, u a j * star (u b j)) = ∑ j, u b j * star (u b j) :=
    Finset.sum_congr rfl fun j _ => by rw [hab j]
  rw [this, e2] at e
  exact (by exact_mod_cast hh.ne' : (h : ℂ) ≠ 0) e

/-- **The group law of closed columns** (Lemma 35.5). -/
theorem exists_groupLaw_of_closedColumns (u : Matrix (Fin h) (Fin h) ℂ) (i : Fin h)
    (unit : ∀ a j, star (u a j) * u a j = 1) (one : ∀ a, u a i = 1)
    (orth : u * uᴴ = (h : ℂ) • 1) (closed : ∀ j k, ∃ b, ∀ a, u a j * u a k = u a b) :
    ∃ mul : Fin h → Fin h → Fin h, (∀ j k l, mul (mul j k) l = mul j (mul k l)) ∧
      (∀ j k, mul j k = mul k j) ∧ (∀ j, mul j i = j) ∧ (∀ j, ∃ k, mul j k = i) ∧
      ∀ a j k, u a (mul j k) = u a j * u a k := by
  have hh : 0 < h := Fin.pos i
  choose mul hmul using closed
  have law : ∀ a j k, u a (mul j k) = u a j * u a k := fun a j k => (hmul j k a).symm
  have ne0 : ∀ a j, u a j ≠ 0 := fun a j h0 => by simpa [h0] using unit a j
  refine ⟨mul, fun j k l => ?_, fun j k => ?_, fun j => ?_, fun j => ?_, law⟩
  · exact col_injective orth hh fun a => by rw [law, law, law, law, mul_assoc]
  · exact col_injective orth hh fun a => by rw [law, law, mul_comm]
  · exact col_injective orth hh fun a => by rw [law, one, mul_one]
  · -- the powers of the column `j` repeat
    let p : ℕ → Fin h := fun m => Nat.rec i (fun _ x => mul x j) m
    have hp : ∀ a m, u a (p m) = u a j ^ m := by
      intro a m
      induction m with
      | zero => exact one a
      | succ m ih => change u a (mul (p m) j) = _; rw [law, ih, pow_succ]
    obtain ⟨m₁, m₂, hlt, heq⟩ : ∃ m₁ m₂, m₁ < m₂ ∧ p m₁ = p m₂ := by
      by_contra hcon
      push Not at hcon
      have hinj : Function.Injective (fun m : Fin (h + 1) => p m) := by
        intro x y hxy
        rcases lt_trichotomy x y with hxy' | hxy' | hxy'
        · exact absurd hxy (hcon _ _ hxy')
        · exact hxy'
        · exact absurd hxy.symm (hcon _ _ hxy')
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    refine ⟨p (m₂ - m₁ - 1), col_injective orth hh fun a => ?_⟩
    rw [law, hp, one]
    have e : u a j ^ m₁ = u a j ^ m₂ := by rw [← hp, ← hp, heq]
    have hm : m₂ = m₁ + (m₂ - m₁ - 1 + 1) := by omega
    rw [hm, pow_add] at e
    have h1 : u a j ^ (m₂ - m₁ - 1 + 1) = 1 := by
      have hne : u a j ^ m₁ ≠ 0 := pow_ne_zero _ (ne0 a j)
      exact (mul_eq_left₀ hne).mp e.symm
    rw [pow_succ] at h1
    rw [mul_comm]; exact h1

/-- Distinct characters of a law with inverses are orthogonal. -/
theorem character_orthogonal (mul : Fin h → Fin h → Fin h) (i : Fin h)
    (assoc : ∀ j k l, mul (mul j k) l = mul j (mul k l)) (comm : ∀ j k, mul j k = mul k j)
    (one : ∀ j, mul j i = j) (inv : ∀ j, ∃ k, mul j k = i)
    (χ ψ : Fin h → ℂ) (hχ : ∀ j k, χ (mul j k) = χ j * χ k)
    (hψ : ∀ j k, ψ (mul j k) = ψ j * ψ k) (uψ : ∀ j, star (ψ j) * ψ j = 1)
    (hne : χ ≠ ψ) : ∑ j, χ j * star (ψ j) = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hbij : Function.Bijective (mul k) := by
    refine (Finite.injective_iff_bijective).mp fun j j' hjj => ?_
    obtain ⟨k', hk'⟩ := inv k
    have e := congrArg (mul k') hjj
    rwa [← assoc, ← assoc, comm k' k, hk', comm i j, comm i j', one, one] at e
  set S := ∑ j, χ j * star (ψ j)
  have hS : S = χ k * star (ψ k) * S := by
    calc S = ∑ j, χ (mul k j) * star (ψ (mul k j)) :=
          (Function.Bijective.sum_comp hbij (fun j => χ j * star (ψ j))).symm
      _ = χ k * star (ψ k) * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hχ, hψ, star_mul]; ring
  have hc : χ k * star (ψ k) ≠ 1 := by
    intro h1
    apply hk
    calc χ k = χ k * (star (ψ k) * ψ k) := by rw [uψ, mul_one]
      _ = ψ k := by rw [← mul_assoc, h1, one_mul]
  have : (1 - χ k * star (ψ k)) * S = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hc))

/-- **Two character tables of one law differ by a permutation of rows**
(Lemma 35.5: permuting the hidden labels inside every `E`-class
`(i, X)` makes it one table `U_i`). -/
theorem exists_rowPerm_of_sameLaw (mul : Fin h → Fin h → Fin h) (i : Fin h)
    (assoc : ∀ j k l, mul (mul j k) l = mul j (mul k l)) (comm : ∀ j k, mul j k = mul k j)
    (one : ∀ j, mul j i = j) (inv : ∀ j, ∃ k, mul j k = i)
    (u u' : Matrix (Fin h) (Fin h) ℂ) (unit : ∀ a j, star (u a j) * u a j = 1)
    (orth : u * uᴴ = (h : ℂ) • 1)
    (orth' : u' * u'ᴴ = (h : ℂ) • 1) (law : ∀ a j k, u a (mul j k) = u a j * u a k)
    (law' : ∀ a j k, u' a (mul j k) = u' a j * u' a k) (one' : ∀ a, u' a i = 1) :
    ∃ σ : Equiv.Perm (Fin h), ∀ a j, u' a j = u (σ a) j := by
  have hh : 0 < h := Fin.pos i
  -- every row of `u'` is a row of `u`
  have hrow : ∀ a, ∃ b, ∀ j, u' a j = u b j := by
    intro a
    by_contra hcon
    push Not at hcon
    have horth : ∀ b, ∑ j, u' a j * star (u b j) = 0 := by
      intro b
      obtain ⟨j, hj⟩ := hcon b
      exact character_orthogonal mul i assoc comm one inv (u' a) (u b) (law' a) (law b)
        (unit b) (fun h0 => hj (congrFun h0 j))
    -- `uᴴ` is invertible, so the row is zero
    have hu : IsUnit u := by
      have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      have h1 : u * ((h : ℂ)⁻¹ • uᴴ) = 1 := by
        rw [Matrix.mul_smul, orth, smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact (Matrix.isUnit_iff_isUnit_det u).mpr (Matrix.isUnit_det_of_right_inverse h1)
    have hv : u *ᵥ (fun j => star (u' a j)) = 0 := by
      funext b
      have := congrArg star (horth b)
      simp only [star_sum, star_mul, star_star, star_zero] at this
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← this]
    have hz := (Matrix.mulVec_injective_iff_isUnit.mpr hu)
      (hv.trans (Matrix.mulVec_zero u).symm)
    have := congrFun hz i
    simp [one'] at this
  choose σ hσ using hrow
  have hinj : Function.Injective σ := fun a b hab =>
    row_injective orth' hh fun j => by rw [hσ, hσ, hab]
  exact ⟨Equiv.ofBijective σ hinj.bijective_of_finite, fun a j => hσ a j⟩

end SymPlGH.Hardness.Ordinary.Chart
