module

public import SymPlGH.Statement.CoordinateBoundScalar
public import SymPlGH.Algorithm.Pfaffian.RationalOutputSize
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Exact determinant output height in a fixed number field

The Leibniz formula has factorially many summands, but every summand
uses the same finite matrix-entry family. A common rational denominator
therefore bounds its exact coordinate word. This is the determinant
counterpart of the Pfaffian output argument; bordered determinants will
be needed for an elimination-intermediate invariant.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open scoped Classical BigOperators

/-- Every possible factor in the determinant's signed Leibniz sum. -/
noncomputable def presentationDeterminantFactors
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) : Finset P.K := by
  classical
  exact insert 1 (insert (-1)
    ((Finset.univ : Finset (Fin n × Fin n)).image
      (fun pair => M pair.1 pair.2)))

/-- The sign followed by the `n` entries of one permutation product. -/
def presentationDeterminantSignedFactor
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K)
    (σ : Equiv.Perm (Fin n)) : Fin (n + 1) → P.K :=
  Fin.cases (Equiv.Perm.sign σ : ℤ)
    (fun i : Fin n => M (σ i) i)

/-- Each signed factor is a determinant factor. -/
theorem presentationDeterminantSignedFactor_mem
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K)
    (σ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    presentationDeterminantSignedFactor P M σ i ∈
      presentationDeterminantFactors P n M := by
  classical
  induction i using Fin.cases with
  | zero =>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simp [presentationDeterminantSignedFactor,
          presentationDeterminantFactors, hs]
      · simp [presentationDeterminantSignedFactor,
          presentationDeterminantFactors, hs]
  | succ i =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨(σ i, i), Finset.mem_univ _, rfl⟩

/-- The product of the signed factors is the signed product of the entries. -/
theorem presentationDeterminantSignedFactor_prod
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin (n + 1),
      presentationDeterminantSignedFactor P M σ i) =
      (Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin n, M (σ i) i := by
  simp [presentationDeterminantSignedFactor, Fin.prod_univ_succ]

/-- The determinant is the sum of the products of the signed factors. -/
theorem presentationDeterminant_eq_sum_products
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K) :
    M.det =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin (n + 1),
          presentationDeterminantSignedFactor P M σ i := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  exact (presentationDeterminantSignedFactor_prod P M σ).symm

/-- One common denominator and numerator magnitude bound for every
rational coordinate of the exact determinant. -/
theorem presentationDeterminant_coordinateBound
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K) :
    P.CoordinateBound
      ((commonDenominator (P.heightValues
        (presentationDeterminantFactors P n M))) ^ (n + 2))
      (n.factorial *
        (commonNumeratorBound (P.heightValues
          (presentationDeterminantFactors P n M)) *
        (P.dimension * commonNumeratorBound (P.heightValues
          (presentationDeterminantFactors P n M))) ^ (n + 1)))
      M.det := by
  classical
  let factors := presentationDeterminantFactors P n M
  let D := commonDenominator (P.heightValues factors)
  let B := commonNumeratorBound (P.heightValues factors)
  have hproduct (σ : Equiv.Perm (Fin n)) :
      P.CoordinateBound (D ^ (n + 2))
        (B * (P.dimension * B) ^ (n + 1))
        (∏ i : Fin (n + 1),
          presentationDeterminantSignedFactor P M σ i) := by
    have hmem :
        ∀ value ∈ List.ofFn (presentationDeterminantSignedFactor P M σ),
          value ∈ factors := by
      intro value hvalue
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvalue
      exact presentationDeterminantSignedFactor_mem P M σ i
    have hbound := P.coordinateBound_listProd factors
      (List.ofFn (presentationDeterminantSignedFactor P M σ)) hmem
    simpa only [List.length_ofFn, List.prod_ofFn] using hbound
  have hsum := Presentation.CoordinateBound.finset_sum P
    (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => ∏ i : Fin (n + 1),
      presentationDeterminantSignedFactor P M σ i)
    (D ^ (n + 2)) (B * (P.dimension * B) ^ (n + 1))
    (pow_pos (commonDenominator_pos _) _)
    (by intro σ _; exact hproduct σ)
  rw [presentationDeterminant_eq_sum_products P M]
  simpa only [Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, factors, D, B] using hsum

/-- The exact determinant answer's coordinate word is finite and has
an explicit shared-denominator bound. The next layer will express this
bound in the size of the encoded input matrix. -/
noncomputable def presentationDeterminantHeightBound
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) : ℕ :=
  let values := P.heightValues (presentationDeterminantFactors P n M)
  max
    (n.factorial *
      (commonNumeratorBound values *
        (P.dimension * commonNumeratorBound values) ^ (n + 1)))
    ((commonDenominator values) ^ (n + 2))

/-- The encoded determinant has length at most `2 + D * (5 + 2 * Nat.size H)`, where `D` is the
    dimension of the presentation and `H` the determinant height bound. -/
theorem encodeValue_determinant_length_le
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K) :
    (encodeValue P M.det).length ≤
      2 + P.dimension *
        (5 + 2 * Nat.size (presentationDeterminantHeightBound P n M)) := by
  let H := presentationDeterminantHeightBound P n M
  have hb := presentationDeterminant_coordinateBound P M
  apply P.encodeValue_length_le_of_coordinateHeight M.det H
  intro i
  obtain ⟨numerator, hcoord, hnum⟩ := hb.coordinates i
  rw [hcoord]
  exact (ratHeight_divInt_le numerator _ hb.denominator_pos).trans
    (max_le_max hnum (le_refl _))

end SymPlGH.Problem
