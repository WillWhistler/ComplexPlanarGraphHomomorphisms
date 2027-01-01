module

public import SymPlGH.Core.RestrictedProbePassageUnitary
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Matrix.PosDef
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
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
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# An isometric compressed passage preserves its chart

The two supported inclusions give isometric input and output
coordinates. If both the original and compressed passage are
isometries, the perpendicular residual has zero Gram and vanishes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker ComplexOrder

variable {D X Y : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y]

omit [Fintype Y] in
/-- Compressing every host block is the original passage
between the ordered supported input and output inclusions. -/
theorem restrictProbePassage_eq_compression (J : Matrix X Y ℂ) (R : Matrix (X×D) (D×X) ℂ) :
    restrictProbePassage J R =
      (J ⊗ₖ (1 : Matrix D D ℂ))ᴴ * R * ((1 : Matrix D D ℂ) ⊗ₖ J) := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  have output (y : Y) (x : X) (u v : D) :
      ((Jᴴ ⊗ₖ (1 : Matrix D D ℂ))*R) (y,u) (v,x) = (Jᴴ*passageBlock R u v) y x := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,
      mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,passageBlock]
  ext ⟨y,u⟩ ⟨v,z⟩
  change (Jᴴ * passageBlock R u v * J) y z = _
  symm
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  rw [Finset.sum_eq_single v]
  · simp only [ite_true,output,Matrix.mul_apply]
  · intro n _ off
    simp [off]
  · simp

variable [DecidableEq X] [DecidableEq Y]

/-- The ambient passage and its compressed isometry have the
same action on the supported product. -/
theorem restrictProbePassage_slide_of_isometry
    (J : Matrix X Y ℂ) (iso : Jᴴ*J=1)
    (R : Matrix (X×D) (D×X) ℂ) (rIso : Rᴴ*R=1)
    (compressed : (restrictProbePassage J R)ᴴ * restrictProbePassage J R = 1) :
    R * ((1 : Matrix D D ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix D D ℂ)) * restrictProbePassage J R := by
  let L := (1 : Matrix D D ℂ) ⊗ₖ J
  let K := J ⊗ₖ (1 : Matrix D D ℂ)
  let S := restrictProbePassage J R
  let P := R*L
  let Q := K*S
  have lIso : Lᴴ*L=1 := by
    simp only [L,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,iso,Matrix.one_kronecker_one]
  have kIso : Kᴴ*K=1 := by
    simp only [K,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,iso,Matrix.one_kronecker_one]
  have pIso : Pᴴ*P=1 := by
    simp only [P,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᴴ,rIso,Matrix.one_mul,lIso]
  have qIso : Qᴴ*Q=1 := by
    simp only [Q,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul]
    exact compressed
  have projected : Kᴴ*P = S := by
    change Kᴴ*(R*L) = _
    rw [← Matrix.mul_assoc]
    exact (restrictProbePassage_eq_compression J R).symm
  have qp : Qᴴ*P=1 := by
    rw [show Q=K*S from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,projected]
    exact compressed
  have pq : Pᴴ*Q=1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose qp
  have zero : (P-Q)ᴴ*(P-Q) = 0 := by
    simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,pIso,qp,pq,qIso,sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp zero)

/-- The compressed native isometry determines each block slide
on its original occupied chart. -/
theorem restrictProbePassage_block_slide_of_isometry
    (J : Matrix X Y ℂ) (iso : Jᴴ*J=1)
    (R : Matrix (X×D) (D×X) ℂ) (rIso : Rᴴ*R=1)
    (compressed : (restrictProbePassage J R)ᴴ * restrictProbePassage J R = 1) :
    ∀ a b, passageBlock R a b * J = J * passageBlock (restrictProbePassage J R) a b :=
  (matrixCarrierNaturality_iff_block (restrictProbePassage J R) R J).mp
    (restrictProbePassage_slide_of_isometry J iso R rIso compressed)

end SymPlGH.CopyPartition
