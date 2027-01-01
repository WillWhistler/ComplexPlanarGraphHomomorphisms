module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Mul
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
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
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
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
# Compressing a resolution to orthonormal coordinates of a central projection (Lemma 13.27)

See Lemma 13.27. Let `m` be a special product (`m m^* = 1`) on a finite-dimensional space,
`E` a projection central for `m` (`m (E ⊗ 1) = E m = m (1 ⊗ E)`), `ι` orthonormal coordinates of the
hrange of `E`, and `ρ` a unitary representation of a finite group by automorphisms of `m` commuting
with `E` and fixing the unit. On the coordinates put `α_g = ι^* ρ_g ι`, the compressed product
`ι^* m (ι ⊗ ι)` and the compressed unit, and `π_g = m (1 ⊗ α_g)` (in the compressed algebra).

* `compressed_alpha_*`: `α` is a unitary group action by unital algebra automorphisms.
* `compressed_pi_gram`: `π_g π_g^* = 1`.
* `compressed_pi_complete`: `∑_g π_g^* π_g = 1`, from the uncompressed identity
  `∑_g (1 ⊗ ρ_g)^* m^* E m (1 ⊗ ρ_g) (E ⊗ E) = E ⊗ E`.
* `pi_orth_of_complete`: for any family with `π_g π_g^* = 1` and `∑_g π_g^* π_g = 1`, also
  `π_g π_h^* = 0` for `g ≠ h` (the projections `π_g^* π_g` summing to `1` are orthogonal).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix Finset
open scoped Matrix Kronecker

/-- **Orthogonality of a complete family of coisometries.** -/
theorem pi_orth_of_complete {G A B : Type} [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (π : G → Matrix A B ℂ) (gram : ∀ g, π g * (π g)ᴴ = 1)
    (complete : ∑ g, (π g)ᴴ * π g = 1) (g h : G) :
    π g * (π h)ᴴ = if g = h then 1 else 0 := by
  by_cases e : g = h
  · subst e; rw [ite_eq_left rfl, gram]
  · rw [ite_eq_right e]
    have expand : (1 : Matrix A A ℂ) = ∑ h', (π g * (π h')ᴴ) * (π g * (π h')ᴴ)ᴴ := by
      calc (1 : Matrix A A ℂ) = π g * (∑ h', (π h')ᴴ * π h') * (π g)ᴴ := by
            rw [complete, Matrix.mul_one, gram]
        _ = _ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine sum_congr rfl fun h' _ => ?_
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
    have hg : (π g * (π g)ᴴ) * (π g * (π g)ᴴ)ᴴ = 1 := by
      rw [gram, conjTranspose_one, Matrix.mul_one]
    rw [← add_sum_erase _ _ (mem_univ g), hg, left_eq_add] at expand
    have tr := congrArg Matrix.trace expand
    rw [trace_sum, trace_zero] at tr
    open scoped ComplexOrder in
    have nonneg : ∀ h' ∈ univ.erase g,
        0 ≤ ((π g * (π h')ᴴ) * (π g * (π h')ᴴ)ᴴ).trace := fun h' _ =>
      (posSemidef_self_mul_conjTranspose _).trace_nonneg
    open scoped ComplexOrder in
    have each := (sum_eq_zero_iff_of_nonneg nonneg).1 tr h (mem_erase.2 ⟨Ne.symm e, mem_univ h⟩)
    exact trace_mul_conjTranspose_self_eq_zero_iff.1 each

section Compress

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {G : Type} [Group G] [Fintype G]
  (m : Matrix V (V × V) ℂ) (one : V → ℂ) (E : Matrix V V ℂ) (ρ : G →* Matrix V V ℂ)
  (ι : Matrix V (Fin k) ℂ)

/-- The compressed slot action. -/
def cAlpha (g : G) : Matrix (Fin k) (Fin k) ℂ := ιᴴ * ρ g * ι

/-- The compressed product. -/
def cMul : Matrix (Fin k) (Fin k × Fin k) ℂ := ιᴴ * m * (ι ⊗ₖ ι)

/-- `π_g = m (1 ⊗ α_g)` in the compressed algebra. -/
def cPi (g : G) : Matrix (Fin k) (Fin k × Fin k) ℂ :=
  cMul m ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cAlpha ρ ι g)

variable {m one E ρ ι}
variable (iso : ιᴴ * ι = 1) (hrange : ι * ιᴴ = E)
include iso hrange

/-- The central projection `E` fixes its orthonormal coordinates `ι`. -/
theorem compress_E_iota : E * ι = ι := by rw [← hrange, Matrix.mul_assoc, iso, Matrix.mul_one]

/-- The adjoint coordinates absorb the central projection. -/
theorem compress_iota_E : ιᴴ * E = ιᴴ := by
  rw [← hrange, ← Matrix.mul_assoc, iso, Matrix.one_mul]

omit [Fintype G] in
/-- The compressed action of the identity is the identity. -/
theorem compressed_alpha_one : cAlpha ρ ι 1 = 1 := by
  rw [cAlpha, map_one, Matrix.mul_one, iso]

omit [Fintype G] in
/-- If the action commutes with `E`, the compressed action is multiplicative. -/
theorem compressed_alpha_mul (comm : ∀ g, ρ g * E = E * ρ g) (g h : G) :
    cAlpha ρ ι (g * h) = cAlpha ρ ι g * cAlpha ρ ι h := by
  symm
  calc cAlpha ρ ι g * cAlpha ρ ι h = ιᴴ * (ρ g * (ι * ιᴴ)) * ρ h * ι := by
        simp only [cAlpha, Matrix.mul_assoc]
    _ = ιᴴ * E * (ρ g * ρ h) * ι := by rw [hrange, comm]; simp only [Matrix.mul_assoc]
    _ = cAlpha ρ ι (g * h) := by rw [compress_iota_E iso hrange, cAlpha, map_mul]

omit [Fintype G] in
/-- If the action is unitary and commutes with `E`, the compressed action is unitary. -/
theorem compressed_alpha_unitary (comm : ∀ g, ρ g * E = E * ρ g)
    (unitary : ∀ g, ρ g * (ρ g)ᴴ = 1) (g : G) :
    cAlpha ρ ι g * (cAlpha ρ ι g)ᴴ = 1 := by
  calc cAlpha ρ ι g * (cAlpha ρ ι g)ᴴ = ιᴴ * (ρ g * (ι * ιᴴ)) * (ρ g)ᴴ * ι := by
        simp only [cAlpha, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ιᴴ * E * (ρ g * (ρ g)ᴴ) * ι := by rw [hrange, comm]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [compress_iota_E iso hrange, unitary, Matrix.mul_one, iso]

omit [Fintype G] in
/-- The action intertwines the coordinates with the compressed action. -/
theorem compressed_iota_alpha (comm : ∀ g, ρ g * E = E * ρ g) (g : G) :
    ρ g * ι = ι * cAlpha ρ ι g := by
  calc ρ g * ι = ρ g * (E * ι) := by rw [compress_E_iota iso hrange]
    _ = E * ρ g * ι := by rw [← Matrix.mul_assoc, comm]
    _ = ι * cAlpha ρ ι g := by rw [← hrange]; simp only [cAlpha, Matrix.mul_assoc]

omit [Fintype G] in
/-- If the action respects the multiplication and commutes with `E`, the compressed action respects
    the compressed multiplication. -/
theorem compressed_alpha_mul_hom (comm : ∀ g, ρ g * E = E * ρ g)
    (centralL : m * (E ⊗ₖ (1 : Matrix V V ℂ)) = E * m)
    (hom : ∀ g, m * (ρ g ⊗ₖ ρ g) = ρ g * m) (g : G) :
    cAlpha ρ ι g * cMul m ι = cMul m ι * (cAlpha ρ ι g ⊗ₖ cAlpha ρ ι g) := by
  calc cAlpha ρ ι g * cMul m ι = ιᴴ * ρ g * (E * m) * (ι ⊗ₖ ι) := by
        rw [← hrange]; simp only [cAlpha, cMul, Matrix.mul_assoc]
    _ = ιᴴ * ρ g * m * ((E ⊗ₖ (1 : Matrix V V ℂ)) * (ι ⊗ₖ ι)) := by
        rw [← centralL]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * ρ g * m * (ι ⊗ₖ ι) := by
        rw [← mul_kronecker_mul, compress_E_iota iso hrange, Matrix.one_mul]
    _ = ιᴴ * (m * (ρ g ⊗ₖ ρ g)) * (ι ⊗ₖ ι) := by rw [hom]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * m * ((ρ g * ι) ⊗ₖ (ρ g * ι)) := by rw [mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * m * ((ι * cAlpha ρ ι g) ⊗ₖ (ι * cAlpha ρ ι g)) := by
        rw [compressed_iota_alpha iso hrange comm]
    _ = _ := by rw [mul_kronecker_mul]; simp only [cMul, Matrix.mul_assoc]

omit [Fintype G] in
/-- If the action fixes the unit and commutes with `E`, the compressed action fixes the compressed
    unit. -/
theorem compressed_alpha_unit (comm : ∀ g, ρ g * E = E * ρ g)
    (unit : ∀ g, ρ g *ᵥ one = one) (g : G) :
    cAlpha ρ ι g *ᵥ (ιᴴ *ᵥ one) = ιᴴ *ᵥ one := by
  calc cAlpha ρ ι g *ᵥ (ιᴴ *ᵥ one) = (ιᴴ * ρ g * ι * ιᴴ) *ᵥ one := by rw [cAlpha, mulVec_mulVec]
    _ = (ιᴴ * E * ρ g) *ᵥ one := by
        rw [Matrix.mul_assoc (ιᴴ * ρ g), hrange, Matrix.mul_assoc, comm, ← Matrix.mul_assoc]
    _ = ιᴴ *ᵥ one := by rw [compress_iota_E iso hrange, ← mulVec_mulVec, unit]

omit [Fintype G] in
/-- The compressed resolution component of `g` as a conjugate of the multiplication. -/
theorem cPi_eq (comm : ∀ g, ρ g * E = E * ρ g) (g : G) :
    cPi m ρ ι g = ιᴴ * m * ((1 : Matrix V V ℂ) ⊗ₖ ρ g) * (ι ⊗ₖ ι) := by
  rw [cPi, cMul, Matrix.mul_assoc (ιᴴ * m), ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc (ιᴴ * m) _ (ι ⊗ₖ ι), ← mul_kronecker_mul, Matrix.one_mul,
    compressed_iota_alpha iso hrange comm]

omit [Fintype G] in
/-- Each compressed resolution component is a coisometry: `cPi m ρ ι g * (cPi m ρ ι g)ᴴ = 1`. -/
theorem compressed_pi_gram (comm : ∀ g, ρ g * E = E * ρ g) (unitary : ∀ g, ρ g * (ρ g)ᴴ = 1)
    (special : m * mᴴ = 1) (centralL : m * (E ⊗ₖ (1 : Matrix V V ℂ)) = E * m)
    (centralR : m * ((1 : Matrix V V ℂ) ⊗ₖ E) = E * m) (g : G) :
    cPi m ρ ι g * (cPi m ρ ι g)ᴴ = 1 := by
  have Eadj : Eᴴ = E := by rw [← hrange, conjTranspose_mul, conjTranspose_conjTranspose]
  have Eidem : E * E = E := by rw [← hrange, Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ, iso,
    Matrix.one_mul]
  have mEE : m * (E ⊗ₖ E) = E * m := by
    rw [show E ⊗ₖ E = (E ⊗ₖ (1 : Matrix V V ℂ)) * ((1 : Matrix V V ℂ) ⊗ₖ E) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc, centralL,
      Matrix.mul_assoc, centralR, ← Matrix.mul_assoc, Eidem]
  have mid : ((1 : Matrix V V ℂ) ⊗ₖ ρ g) * ((ι ⊗ₖ ι) * (ι ⊗ₖ ι)ᴴ) * ((1 : Matrix V V ℂ) ⊗ₖ ρ g)ᴴ =
      E ⊗ₖ E := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      hrange, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, comm,
      Matrix.mul_assoc, unitary, Matrix.mul_one]
  rw [cPi_eq iso hrange comm]
  calc ιᴴ * m * ((1 : Matrix V V ℂ) ⊗ₖ ρ g) * (ι ⊗ₖ ι) *
        (ιᴴ * m * ((1 : Matrix V V ℂ) ⊗ₖ ρ g) * (ι ⊗ₖ ι))ᴴ =
      ιᴴ * m * (((1 : Matrix V V ℂ) ⊗ₖ ρ g) * ((ι ⊗ₖ ι) * (ι ⊗ₖ ι)ᴴ) *
        ((1 : Matrix V V ℂ) ⊗ₖ ρ g)ᴴ) * mᴴ * ι := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ιᴴ * (E * (m * mᴴ)) * ι := by
        rw [mid, Matrix.mul_assoc ιᴴ m, mEE]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [special, Matrix.mul_one, compress_iota_E iso hrange, iso]

/-- The compressed resolution components are complete: their Gram sum is the identity. -/
theorem compressed_pi_complete (comm : ∀ g, ρ g * E = E * ρ g)
    (complete : ∑ g, ((1 : Matrix V V ℂ) ⊗ₖ ρ g)ᴴ * (mᴴ * E * m) * ((1 : Matrix V V ℂ) ⊗ₖ ρ g) *
      (E ⊗ₖ E) = E ⊗ₖ E) :
    ∑ g, (cPi m ρ ι g)ᴴ * cPi m ρ ι g = 1 := by
  have EE : (E ⊗ₖ E) * (ι ⊗ₖ ι) = ι ⊗ₖ ι := by
    rw [← mul_kronecker_mul, compress_E_iota iso hrange]
  have term : ∀ g, (cPi m ρ ι g)ᴴ * cPi m ρ ι g = (ι ⊗ₖ ι)ᴴ *
      (((1 : Matrix V V ℂ) ⊗ₖ ρ g)ᴴ * (mᴴ * E * m) * ((1 : Matrix V V ℂ) ⊗ₖ ρ g) * (E ⊗ₖ E)) *
        (ι ⊗ₖ ι) := by
    intro g
    rw [cPi_eq iso hrange comm, ← hrange]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hrange, EE]
  simp only [term, ← Matrix.sum_mul, ← Matrix.mul_sum, complete]
  rw [Matrix.mul_assoc, EE, conjTranspose_kronecker, ← mul_kronecker_mul, iso, one_kronecker_one]

end Compress

end SymPlGH.Evaluation.Frames
