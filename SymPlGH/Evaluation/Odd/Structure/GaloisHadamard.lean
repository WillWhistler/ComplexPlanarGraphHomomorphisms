module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.Minpoly.Field
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Galois conjugates of a cyclotomic Hadamard matrix (Lemma 15.8)

Lemma 15.8: if the entries of a complex Hadamard matrix `H` lie in `μ_C`, then for every `s` prime to `C` the
entrywise power `H^{∘s}` is again a complex Hadamard matrix, so `U_s = q^{-1/2} H^{∘s}` is unitary; the proof uses only
`gcd(s, C) = 1` (the automorphism `ζ ↦ ζ^s` of `ℚ(ζ_C)` commutes with complex conjugation).

The proof: each Gram entry `∑_j H(i,j) conj H(i',j)` is `∑_j ζ^{e_j}` with `ζ = e^{2πi/C}`;
the polynomial `∑_j X^{e_j} - q[i = i']` over `ℚ` vanishes at `ζ`, so the cyclotomic polynomial
`Φ_C = minpoly ζ` divides it, and it vanishes at the primitive root `ζ^s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix Polynomial
open scoped BigOperators ComplexConjugate
theorem conj_pow_eq_one {x : ℂ} {C : ℕ} (h : x ^ C = 1) : conj x ^ C = 1 := by
  rw [← map_pow,h,map_one]


/-- If `∑_j x_j = c` with rational `c` and all `x_j` in `μ_C`, then `∑_j x_j^s = c` for `s`
prime to `C`. -/
theorem sum_pow_coprime_eq {ι : Type} [Fintype ι] (C : ℕ) (positive : 0 < C)
    (x : ι → ℂ) (roots : ∀ j, x j ^ C = 1) (c : ℚ) (sum : ∑ j, x j = (c : ℂ))
    (s : ℕ) (coprime : s.Coprime C) : ∑ j, x j ^ s = (c : ℂ) := by
  have : NeZero C := ⟨positive.ne'⟩
  have primitive := Complex.isPrimitiveRoot_exp C positive.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / C)
  choose e _ read using fun j => primitive.eq_pow_of_pow_eq_one (roots j)
  let p : ℚ[X] := ∑ j, X ^ e j - Polynomial.C c
  have atζ : aeval ζ p = 0 := by
    simp only [p,map_sub,map_sum,map_pow,aeval_X,aeval_C,read,sum]
    simp
  have divides : minpoly ℚ ζ ∣ p := minpoly.dvd ℚ ζ atζ
  rw [← cyclotomic_eq_minpoly_rat primitive positive] at divides
  obtain ⟨g,hg⟩ := divides
  have powered : IsPrimitiveRoot (ζ ^ s) C := primitive.pow_of_coprime s coprime
  have root : aeval (ζ ^ s) (cyclotomic C ℚ) = 0 := by
    have h := (isRoot_cyclotomic_iff (R := ℂ) (n := C)).mpr powered
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact h
  have atPower : aeval (ζ ^ s) p = 0 := by
    rw [hg,map_mul,root,zero_mul]
  simp only [p,map_sub,map_sum,map_pow,aeval_X,aeval_C,sub_eq_zero] at atPower
  rw [show ((c : ℚ) : ℂ) = algebraMap ℚ ℂ c from rfl,← atPower]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← read j,← pow_mul,← pow_mul,mul_comm]

/-- **Galois powers of a Hadamard matrix** (Lemma 15.8). A complex Hadamard matrix with entries in `μ_C` stays Hadamard
under the
entrywise power by any `s` prime to `C`. -/
theorem isHadamard_map_pow_coprime {n : Type} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hadamard : H.IsHadamard) (C : ℕ) (positive : 0 < C)
    (roots : ∀ i j, H i j ^ C = 1) (s : ℕ) (coprime : s.Coprime C) :
    (H.map (· ^ s)).IsHadamard := by
  have unit (i j : n) : (H.map (· ^ s)) i j ∈ unitary ℂ :=
    pow_mem (hadamard.apply_mem i j) s
  have gramPow : H.map (· ^ s) * (H.map (· ^ s))ᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) := by
    ext i i'
    have gram := congrFun (congrFun hadamard.mul_conjTranspose i) i'
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,
      mul_one,mul_zero,Complex.star_def] at gram
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,
      mul_one,mul_zero,Complex.star_def,map_apply,map_pow]
    have rational : (if i = i' then (Fintype.card n : ℂ) else 0) =
        ((if i = i' then (Fintype.card n : ℚ) else 0 : ℚ) : ℂ) := by
      split_ifs <;> simp
    rw [rational] at gram ⊢
    have term (j : n) : H i j ^ s * conj (H i' j) ^ s = (H i j * conj (H i' j)) ^ s := by
      rw [mul_pow]
    simp only [term]
    exact sum_pow_coprime_eq C positive _ (fun j => by
      rw [mul_pow,roots,conj_pow_eq_one (roots i' j),one_mul]) _ gram s coprime
  cases isEmpty_or_nonempty n with
  | inl empty => exact ⟨unit,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | inr inhabited =>
    exact IsHadamard.of_mul_conjTranspose unit gramPow
      (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

end SymPlGH.Evaluation.Odd.Structure
