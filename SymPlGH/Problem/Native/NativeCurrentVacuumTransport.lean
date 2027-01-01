module

public import SymPlGH.Core.RectangularCornerPadding
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Matrix.PosDef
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
# The vacuum equation through a live old word

Reading a single target row of the occupied current gives its
vacuum coefficient. For an isometric transport the complete
coefficient is then supported on that target vacuum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Classical ComplexOrder

section Isometry

variable {Y Z X : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z] [DecidableEq X]

/-- An isometric transport with identity read on the target
inclusion sends the source inclusion to that target. -/
theorem isometric_transport_of_crossRead
    (T : Matrix Y Z ℂ) (E : Matrix Z X ℂ) (F : Matrix Y X ℂ)
    (transport : Tᴴ*T=1) (source : Eᴴ*E=1) (target : Fᴴ*F=1)
    (read : Fᴴ*(T*E)=1) : T*E=F := by
  let L := T*E
  have iso : Lᴴ*L=1 := by
    change (T*E)ᴴ*(T*E)=1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc Tᴴ, transport, Matrix.one_mul, source]
  have reverse : Lᴴ*F=1 := by
    simpa only [L, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose read
  have zero : (L-F)ᴴ*(L-F)=0 := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, iso, reverse,
      show Fᴴ*L=1 from read, target, sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp zero)

end Isometry

variable {I X G : Type*} [Fintype I] [Fintype X] [Fintype G]

/-- On any matrix with constant row sum, the cabled coefficient
of one output row has that same scalar on the whole old word. -/
theorem currentCable_rowSum [DecidableEq X]
    (h : I → I → Matrix X X ℂ)
    (rows : ∀ z, ∑ i, h z i = 1) (cols : ∀ j, ∑ w, h w j = 1)
    (M : Matrix I I ℂ) (c : ℂ) (sumM : ∀ i, ∑ j, M i j = c) (z : I) :
    (∑ w, ∑ i, ∑ j, M i j • (h w j * h z i)) = c • 1 := by
  calc
    _ = ∑ i, ∑ j, ∑ w, M i j • (h w j * h z i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, M i j • ((∑ w, h w j) * h z i) := by
      simp only [Matrix.sum_mul, Finset.smul_sum]
    _ = c • 1 := by
      simp only [cols, Matrix.one_mul, ← Finset.sum_smul, sumM, ← Finset.smul_sum, rows]

/-- The output coefficients of the restricted current on the
source vacuum have an identity block on the marked target atom.
The hypotheses keep the actual two-rail restriction equation. -/
theorem currentCable_onVacuumBlock [DecidableEq X] [DecidableEq G]
    (h : I → I → Matrix X X ℂ)
    (rows : ∀ z, ∑ i, h z i = 1) (cols : ∀ j, ∑ w, h w j = 1)
    (M : Matrix I I ℂ) (c : ℂ) (live : c ≠ 0) (sumM : ∀ i, ∑ j, M i j = c)
    (N : G → Matrix I I ℂ) (root : G) (z : I)
    (sumN : ∀ g, ∑ w, N g z w = if g = root then c else 0)
    (block : G → Matrix X X ℂ)
    (actual : ∀ w, ∑ g, N g z w • block g =
      ∑ i, ∑ j, M i j • (h w j * h z i)) :
    block root = 1 := by
  have transported := currentCable_rowSum h rows cols M c sumM z
  simp only [← actual] at transported
  rw [Finset.sum_comm] at transported
  simp only [← Finset.sum_smul, sumN, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at transported
  exact smul_right_injective _ live transported

/-- The vacuum supplied on the right of the live word. -/
def sourceVacuum (root : G) : X ↪ X × G :=
  ⟨fun x => (x,root), fun _ _ h => congrArg Prod.fst h⟩

/-- The vacuum returned on the left of the live word. -/
def targetVacuum (root : G) : X ↪ G × X :=
  ⟨fun x => (root,x), fun _ _ h => congrArg Prod.snd h⟩

private theorem inclusion_isometry {U V : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]
    (e : U ↪ V) :
    (cornerRegisterEmbedding (F := ℂ) e)ᴴ * cornerRegisterEmbedding (F := ℂ) e = 1 := by
  have starRead :
      (cornerRegisterEmbedding (F := ℂ) e)ᴴ = (cornerRegisterEmbedding (F := ℂ) e).transpose := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, cornerRegisterEmbedding, Matrix.of_apply]
    split <;> simp
  rw [starRead, cornerRegisterEmbedding_transpose_mul]

/-- Exact equality of the two whole maps that feed the specified
source and target vacua on opposite sides of the live old word. -/
theorem currentTransport_vacuum [DecidableEq X] [DecidableEq G]
    (T : Matrix (G × X) (X × G) ℂ) (input output : G)
    (isometry : Tᴴ*T=1)
    (read : ∀ x y, T (output,x) (y,input) = if x = y then 1 else 0) :
    T * cornerRegisterEmbedding (sourceVacuum (X := X) input) =
      cornerRegisterEmbedding (targetVacuum (X := X) output) := by
  let E := cornerRegisterEmbedding (F := ℂ) (sourceVacuum (X := X) input)
  let F := cornerRegisterEmbedding (F := ℂ) (targetVacuum (X := X) output)
  have sourceEntry (p : X × G) (y : X) : E p y = if p = (y,input) then 1 else 0 := rfl
  have targetEntry (p : G × X) (y : X) : F p y = if p = (output,y) then 1 else 0 := rfl
  apply isometric_transport_of_crossRead T E F isometry (inclusion_isometry _) (inclusion_isometry _)
  have atLeft (x : X) (a : X × G) : (Fᴴ * T) x a = T (output,x) a := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (output,x)]
    · simp [targetEntry, Matrix.conjTranspose_apply]
    · intro p _ off
      simp [targetEntry, Matrix.conjTranspose_apply, off]
    · simp
  ext x y
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (y,input)]
  · simp [sourceEntry, atLeft, read, Matrix.one_apply]
  · intro p _ off
    simp [sourceEntry, off]
  · simp

end SymPlGH.TwoSorted
