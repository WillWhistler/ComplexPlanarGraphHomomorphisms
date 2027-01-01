module

public import PlanarHom.Structures
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Nonnegative structural blocks with constant positive diagonal

The Liu–Meng nonnegative class permits zero, bipartite and positive
tensor blocks. A common strictly positive diagonal excludes the first
two. The positive block's amplitudes become constant, leaving one
scalar times an Ising tensor on each support block. This is the
constant-diagonal specialization.
-/

@[expose] public section

namespace SymPlGH.TwoSorted
open PlanarHom PlanarHom.Structures

variable {C : Type*} [Nonempty C]

/-- An allowed real block with positive diagonal entries factors, after relabelling the colours as
    pairs of a class and a cube point, into positive class weights at both ends times a Boolean
    tensor with positive weights. -/
theorem allowedBlock_positive_of_diagonal_pos
    (M : Matrix C C ℝ) (hblock : AllowedBlock M)
    (hdiag : ∀ i, 0 < M i i) :
    ∃ (k d : ℕ) (_hk : 0 < k)
      (a : Fin k → ℝ) (ρ : Fin d → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < ρ j) ∧
      ∃ e : C ≃ Fin k × Boolean.Cube d,
        ∀ i j, M i j =
          a (e i).1 * a (e j).1 * Boolean.tensor ρ (e i).2 (e j).2 := by
  cases hblock with
  | zero e hM =>
      obtain ⟨i⟩ := ‹Nonempty C›
      have hi := hdiag i
      rw [hM i i] at hi
      exact (not_lt_of_ge le_rfl hi).elim
  | positive k d hk a ρ ha hρ e hM =>
      exact ⟨k,d,hk,a,ρ,ha,hρ,e,hM⟩
  | bipartite k l d hk hl a b ρ ha hb hρ e hM =>
      let i : Fin k := ⟨0,hk⟩
      let u : C := e.symm (.inl i, fun _ => false)
      have hu : M u u = 0 := by
        rw [hM]
        simp [u, bipartiteAmplitude]
      have hpos := hdiag u
      rw [hu] at hpos
      exact (not_lt_of_ge le_rfl hpos).elim


/-- An allowed nonnegative block with constant positive diagonal is the diagonal value times a
    tensor of positive Ising factors on a product of a finite set and a cube. -/
theorem allowedBlock_uniformAmplitude_of_constantDiagonal
    (M : Matrix C C ℝ) (c : ℝ) (hc : 0 < c)
    (hdiag : ∀ i, M i i = c)
    (hblock : AllowedBlock M) :
    ∃ (k d : ℕ) (_hk : 0 < k) (ρ : Fin d → ℝ),
      (∀ j, 0 < ρ j) ∧
      ∃ e : C ≃ Fin k × Boolean.Cube d,
        ∀ i j, M i j = c * Boolean.tensor ρ (e i).2 (e j).2 := by
  obtain ⟨k,d,hk,a,ρ,ha,hρ,e,hM⟩ :=
    allowedBlock_positive_of_diagonal_pos M hblock (by
      intro i
      rw [hdiag]
      exact hc)
  let u (i : Fin k) : C := e.symm (i, fun _ => false)
  have hsq (i : Fin k) : a i * a i = c := by
    have h := hdiag (u i)
    rw [hM] at h
    simpa [u] using h
  let i0 : Fin k := ⟨0,hk⟩
  have hconst (i : Fin k) : a i = a i0 := by
    nlinarith [hsq i, hsq i0, ha i, ha i0]
  have hprod (i j : Fin k) : a i * a j = c := by
    rw [hconst i, hconst j]
    exact hsq i0
  refine ⟨k,d,hk,ρ,hρ,e,?_⟩
  intro i j
  rw [hM, hprod]


/-- Direct-sum class with a common positive diagonal and uniform
amplitudes on every positive tensor block. -/
def UniformPositiveTensorClass {D : Type*}
    (M : Matrix D D ℝ) (c : ℝ) : Prop :=
  ∃ (t : ℕ) (block : D → Fin t), Function.Surjective block ∧
    (∀ i j, block i ≠ block j → M i j = 0) ∧
    ∀ r : Fin t,
      ∃ (k d : ℕ) (_hk : 0 < k) (ρ : Fin d → ℝ),
        (∀ j, 0 < ρ j) ∧
        ∃ e : {v : D // block v = r} ≃ Fin k × Boolean.Cube d,
          ∀ i j : {v : D // block v = r},
            M i.1 j.1 = c * Boolean.tensor ρ (e i).2 (e j).2

/-- A nonnegative matrix with constant positive diagonal has a uniform positive class tensor. -/
theorem nonnegativeClass_uniformPositiveTensor_of_constantDiagonal
    {D : Type*} (M : Matrix D D ℝ) (c : ℝ) (hc : 0 < c)
    (hdiag : ∀ i, M i i = c)
    (hclass : NonnegativeClass M) :
    UniformPositiveTensorClass M c := by
  obtain ⟨t, block, hsurj, hcross, hblocks⟩ := hclass
  refine ⟨t, block, hsurj, hcross, ?_⟩
  intro r
  obtain ⟨v,hv⟩ := hsurj r
  exact @allowedBlock_uniformAmplitude_of_constantDiagonal
    {a : D // block a = r} ⟨⟨v,hv⟩⟩
    (fun i j : {a : D // block a = r} => M i.1 j.1)
    c hc (fun i => hdiag i.1) (hblocks r)

/-- In a uniform positive tensor class, the class labels are exactly
the positive-entry support components: every within-block entry is
strictly positive and every cross-block entry vanishes. -/
theorem UniformPositiveTensorClass.exists_supportBlock
    {D : Type*} (M : Matrix D D ℝ) (c : ℝ) (hc : 0 < c)
    (hclass : UniformPositiveTensorClass M c) :
    ∃ (t : ℕ) (block : D → Fin t), Function.Surjective block ∧
      ∀ i j, 0 < M i j ↔ block i = block j := by
  obtain ⟨t, block, hsurj, hcross, hforms⟩ := hclass
  refine ⟨t, block, hsurj, ?_⟩
  intro i j
  constructor
  · intro hp
    by_contra hneq
    rw [hcross i j hneq] at hp
    exact (not_lt_of_ge le_rfl hp)
  · intro hij
    obtain ⟨k, d, hk, ρ, hρ, e, hM⟩ := hforms (block i)
    let ii : {v : D // block v = block i} := ⟨i, rfl⟩
    let jj : {v : D // block v = block i} := ⟨j, hij.symm⟩
    have h := hM ii jj
    change M i j = c * Boolean.tensor ρ (e ii).2 (e jj).2 at h
    rw [h]
    exact mul_pos hc (Boolean.tensor_pos hρ _ _)

private def rankPair {D : Type*} (y z : D) (i : Fin 2) : D :=
  if i.val = 0 then y else z

/-- For a real positive semidefinite matrix with constant diagonal,
every off-diagonal entry is at most that diagonal. The two-by-two
principal determinant gives the bound even when the indices coincide. -/
theorem posSemidef_entry_le_constantDiagonal
    {D : Type*} (M : Matrix D D ℝ) (hM : M.PosSemidef)
    (c : ℝ) (hc : 0 ≤ c) (hdiag : ∀ i, M i i = c)
    (y z : D) : M y z ≤ c := by
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    M.submatrix (rankPair y z) (rankPair y z)
  have hN : N.PosSemidef := hM.submatrix (rankPair y z)
  have hdet : 0 ≤ N.det := hN.det_nonneg
  have hsym : M z y = M y z := by
    simpa using hM.isHermitian.apply y z
  have hineq : 0 ≤ c * c - M y z * M y z := by
    simpa [N, rankPair, Matrix.det_fin_two, hdiag, hsym] using hdet
  nlinarith

/-- A uniform positive tensor class with every Ising parameter in
`(0,1]`. Parameters equal to one are retained, rather than silently
deleted from the Boolean coordinate system. -/
def BoundedUniformPositiveTensorClass {D : Type*}
    (M : Matrix D D ℝ) (c : ℝ) : Prop :=
  ∃ (t : ℕ) (block : D → Fin t), Function.Surjective block ∧
    (∀ i j, block i ≠ block j → M i j = 0) ∧
    ∀ r : Fin t,
      ∃ (k d : ℕ) (_hk : 0 < k) (ρ : Fin d → ℝ),
        (∀ j, 0 < ρ j ∧ ρ j ≤ 1) ∧
        ∃ e : {v : D // block v = r} ≃ Fin k × Boolean.Cube d,
          ∀ i j : {v : D // block v = r},
            M i.1 j.1 = c * Boolean.tensor ρ (e i).2 (e j).2

/-- Positive semidefiniteness bounds every Ising parameter by one:
choose two colours differing only in that coordinate and apply the
principal two-by-two determinant bound. -/
theorem UniformPositiveTensorClass.bounded_of_posSemidef
    {D : Type*} (M : Matrix D D ℝ) (c : ℝ) (hc : 0 < c)
    (hdiag : ∀ i, M i i = c) (hpsd : M.PosSemidef)
    (hclass : UniformPositiveTensorClass M c) :
    BoundedUniformPositiveTensorClass M c := by
  obtain ⟨t, block, hsurj, hcross, hforms⟩ := hclass
  refine ⟨t, block, hsurj, hcross, ?_⟩
  intro r
  obtain ⟨k, d, hk, ρ, hρ, e, hM⟩ := hforms r
  refine ⟨k, d, hk, ρ, ?_, e, hM⟩
  intro j
  refine ⟨hρ j, ?_⟩
  let i0 : Fin k := ⟨0, hk⟩
  let u : {v : D // block v = r} := e.symm (i0, fun _ => false)
  let v : {v : D // block v = r} := e.symm (i0, Boolean.unitBit j)
  have hentry : M u.1 v.1 = c * ρ j := by
    have h := hM u v
    simpa [u, v, Boolean.tensor_unitBit] using h
  have hbound := posSemidef_entry_le_constantDiagonal
    M hpsd c hc.le hdiag u.1 v.1
  rw [hentry] at hbound
  nlinarith

end SymPlGH.TwoSorted
