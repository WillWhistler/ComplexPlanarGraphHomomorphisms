module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticBlockValue
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairSchurOrthogonality
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.ZMod.Units
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
/-!
# Physical prime-power block values and exact Schur factors

The automatic physical block printer reads the selected normalized
phase and Gram entries.  The direct block-value theorem and the
root-power Schur factorization identify its embedded output with the
factor removed from the complete coordinate quadratic sum.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Statement SymPlGH.Core
open scoped Classical BigOperators

private theorem range_smul_sum_eq_zmod
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X}
    (modulus : ℕ) [NeZero modulus]
    (phase : L → ℂ) (x : L) :
    ((List.range modulus).map fun k => phase (k • x)).sum =
      ∑ t : ZMod modulus, phase (t.val • x) := by
  rw [← List.map_coe_finRange_eq_range,
    List.map_map]
  change ((List.finRange modulus).map fun i =>
    phase (i.val • x)).sum = _
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  apply Fintype.sum_equiv
    (ZMod.finEquiv modulus).toEquiv
  intro i
  cases modulus with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem list_product_sum
    {α β : Type*} (xs : List α) (ys : List β)
    (f : α → β → ℂ) :
    ((xs.product ys).map fun pair =>
      f pair.1 pair.2).sum =
      (xs.map fun x =>
        (ys.map fun y => f x y).sum).sum := by
  induction xs with
  | nil =>
      change ((List.map (fun pair => f pair.1 pair.2)
        ([] : List (α × β))).sum) = 0
      rfl
  | cons x xs ih =>
      change ((List.map (fun pair => f pair.1 pair.2)
        (ys.map (fun y => (x, y)) ++ xs.product ys)).sum) =
        (ys.map fun y => f x y).sum +
          (xs.map fun a =>
            (ys.map fun y => f a y).sum).sum
      rw [List.map_append, List.sum_append, ih]
      simp [List.map_map, Function.comp_def]

private theorem range_sum_eq_zmod
    (modulus : ℕ) [NeZero modulus]
    (f : ZMod modulus → ℂ) :
    ((List.range modulus).map fun (k : ℕ) =>
      f (k : ZMod modulus)).sum =
      ∑ t : ZMod modulus, f t := by
  have hrange :
      ((List.range modulus).map fun (k : ℕ) =>
        f (k : ZMod modulus)) =
      (List.finRange modulus).map fun i =>
        f (i.val : ZMod modulus) := by
    simpa only [List.map_map, Function.comp_def] using
      (congrArg
        (fun xs : List ℕ => xs.map fun (k : ℕ) =>
          f (k : ZMod modulus))
        (List.map_coe_finRange_eq_range
          (n := modulus))).symm
  rw [hrange]
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  apply Fintype.sum_equiv
    (ZMod.finEquiv modulus).toEquiv
  intro i
  cases modulus with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change f ((i.val : ZMod (n + 1))) =
        f (i : ZMod (n + 1))
      let z : ZMod (n + 1) :=
        (ZMod.finEquiv (n + 1)) i
      have hval : z.val = i.val := rfl
      have hcast := ZMod.natCast_zmod_val z
      rw [hval] at hcast
      exact congrArg f hcast

private theorem range_product_sum_eq_zmod_pair
    (modulus : ℕ) [NeZero modulus]
    (f : ZMod modulus → ZMod modulus → ℂ) :
    (((List.range modulus).product
      (List.range modulus)).map fun (pair : ℕ × ℕ) =>
        f (pair.1 : ZMod modulus)
          (pair.2 : ZMod modulus)).sum =
      ∑ pair : ZMod modulus × ZMod modulus,
        f pair.1 pair.2 := by
  have hproduct := list_product_sum
    (List.range modulus) (List.range modulus)
    (fun (k l : ℕ) =>
      f (k : ZMod modulus) (l : ZMod modulus))
  rw [hproduct]
  have hinner (k : ℕ) :
      ((List.range modulus).map fun (l : ℕ) =>
        f (k : ZMod modulus)
          (l : ZMod modulus)).sum =
        ∑ t : ZMod modulus,
          f (k : ZMod modulus) t :=
    range_sum_eq_zmod modulus _
  simp only [hinner]
  calc
    ((List.range modulus).map fun (k : ℕ) =>
      ∑ t : ZMod modulus,
        f (k : ZMod modulus) t).sum =
      ∑ z : ZMod modulus,
        ∑ t : ZMod modulus, f z t := by
      let g : ZMod modulus → ℂ := fun z =>
        ∑ t : ZMod modulus, f z t
      exact range_sum_eq_zmod modulus g
    _ = ∑ pair : ZMod modulus × ZMod modulus,
          f pair.1 pair.2 := by
      rw [Fintype.sum_prod_type]

private theorem pair_basis_nat_decomposition
    (modulus : ℕ) [NeZero modulus]
    (u v : ZMod modulus) :
    (![u, v] : Fin 2 → ZMod modulus) =
      u.val • groupCopyCyclicUnit modulus 2 0 +
        v.val • groupCopyCyclicUnit modulus 2 1 := by
  have hcast (w : ZMod modulus) (i : Fin 2) :
      (ZMod.cast w : Fin 2 → ZMod modulus) i = w := by
    rw [ZMod.cast_eq_val]
    change (w.val : ZMod modulus) = w
    exact ZMod.natCast_zmod_val w
  funext i
  fin_cases i
  · simpa [groupCopyCyclicUnit] using (hcast u 0).symm
  · simpa [groupCopyCyclicUnit] using (hcast v 1).symm

/-- Public enumeration bridge for a directly printed cyclic block.
It is independent of any full coefficient-word equivalence. -/
theorem quadraticBlockRangeSmulSum_eq_zmod
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X}
    (modulus : ℕ) [NeZero modulus]
    (phase : L → ℂ) (x : L) :
    ((List.range modulus).map fun k => phase (k • x)).sum =
      ∑ t : ZMod modulus, phase (t.val • x) :=
  range_smul_sum_eq_zmod modulus phase x

/-- Public enumeration bridge for a directly printed pair block. -/
theorem quadraticBlockRangePairSum_eq_zmod
    (modulus : ℕ) [NeZero modulus]
    (f : ZMod modulus → ZMod modulus → ℂ) :
    (((List.range modulus).product
      (List.range modulus)).map fun (pair : ℕ × ℕ) =>
        f (pair.1 : ZMod modulus)
          (pair.2 : ZMod modulus)).sum =
      ∑ pair : ZMod modulus × ZMod modulus,
        f pair.1 pair.2 :=
  range_product_sum_eq_zmod_pair modulus f

/-- The two natural representatives generate the printed pair word. -/
theorem quadratic_pair_basis_nat_decomposition
    (modulus : ℕ) [NeZero modulus]
    (u v : ZMod modulus) :
    (![u, v] : Fin 2 → ZMod modulus) =
      u.val • groupCopyCyclicUnit modulus 2 0 +
        v.val • groupCopyCyclicUnit modulus 2 1 :=
  pair_basis_nat_decomposition modulus u v

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
