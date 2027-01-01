module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import SymPlGH.Algebra.Super.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Graded-simple `*`-subalgebras of a matrix superalgebra: definitions and statements

Lemma 15.21 (the averaging, and the two types of graded-simple blocks).

`ℂ^n` carries the parity `par` of its basis vectors and the grading operator `Γ`. The statements:
the graded commutant of a graded-simple subalgebra splits off; the classification of a
graded-simple subalgebra inside `End(ℂ^n)` (matrix or queer type, with multiplicity); the
averaging map onto the graded commutant; the graded block decomposition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The grading operator `Γ` of `ℂ^n` with the parity `par` of the basis vectors. -/
def gradingOp (par : n → ZMod 2) : Matrix n n ℂ := diagonal fun i => sgn (par i)

/-- The even part `(x + Γ x Γ)/2` and the odd part `(x - Γ x Γ)/2`. -/
def evenPart (par : n → ZMod 2) (x : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (x + gradingOp par * x * gradingOp par)
/-- The odd part of a matrix for a `ZMod 2` parity on its indices: the entries between indices of
    different parity. -/
def oddPart (par : n → ZMod 2) (x : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (x - gradingOp par * x * gradingOp par)

/-- A graded unital `*`-subalgebra of `End(ℂ^n)`: a unital subalgebra closed under the adjoint
and under `x ↦ Γ x Γ`. -/
structure GradedStarSub (par : n → ZMod 2) where
  carrier : Subalgebra ℂ (Matrix n n ℂ)
  star_mem : ∀ x ∈ carrier, xᴴ ∈ carrier
  graded_mem : ∀ x ∈ carrier, gradingOp par * x * gradingOp par ∈ carrier

/-- `z` supercommutes with `y`: the even part of `z` commutes with `y`, and the odd part of `z`
commutes with the even part of `y` and anticommutes with its odd part. -/
def Supercommutes (par : n → ZMod 2) (z y : Matrix n n ℂ) : Prop :=
  evenPart par z * y = y * evenPart par z ∧
    oddPart par z * evenPart par y = evenPart par y * oddPart par z ∧
    oddPart par z * oddPart par y = -(oddPart par y * oddPart par z)

/-- The graded commutant of a set of operators. -/
def gradedCommutant (par : n → ZMod 2) (A : Set (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {z | ∀ y ∈ A, Supercommutes par z y}

/-- Graded-simple: the graded centre (the elements of `A` supercommuting with `A`) is the scalars. -/
def GradedSimple {par : n → ZMod 2} (A : GradedStarSub par) : Prop :=
  ∀ z ∈ A.carrier, z ∈ gradedCommutant par A.carrier → ∃ c : ℂ, z = c • 1

/-- **The graded commutant splits off.** For a graded-simple `A`, the graded commutant `V`
is a graded-simple graded unital `*`-subalgebra, and multiplication `A ⊗ V → End(ℂ^n)` is a linear
isomorphism. -/
def GradedSplitStatement : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (par : n → ZMod 2) (A : GradedStarSub par),
    GradedSimple A →
    ∃ V : GradedStarSub par, (V.carrier : Set (Matrix n n ℂ)) = gradedCommutant par A.carrier ∧
      GradedSimple V ∧
      Module.finrank ℂ A.carrier * Module.finrank ℂ V.carrier = Fintype.card n ^ 2 ∧
      Submodule.span ℂ {w | ∃ a ∈ A.carrier, ∃ v ∈ V.carrier, w = a * v} = ⊤

/-- The model of a matrix-type factor `End(ℂ^{p|q}) ⊗ 1_m` on `ℂ^{p+q} ⊗ ℂ^m`. -/
def matrixModel (p q m : ℕ) : Set (Matrix ((Fin p ⊕ Fin q) × Fin m) ((Fin p ⊕ Fin q) × Fin m) ℂ) :=
  {x | ∃ y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ, x = y ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)}

/-- The model of a queer factor `M_k ⊗ Cl_1` on `ℂ^k ⊗ ℂ^{1|1} ⊗ ℂ^m`: `y ⊗ (a 1 + b σ_x) ⊗ 1`. -/
def queerModel (k m : ℕ) : Set (Matrix ((Fin k × Fin 2) × Fin m) ((Fin k × Fin 2) × Fin m) ℂ) :=
  {x | ∃ (y z : Matrix (Fin k) (Fin k) ℂ), x =
      (y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + z ⊗ₖ !![0, 1; 1, 0]) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)}

/-- **Classification of a graded-simple subalgebra inside `End(ℂ^n)`.** There is a unitary
`W`, even for the gradings (`par` on `ℂ^n`; on the model, `p`/`q` for matrix type, the grading
of `ℂ^{1|1}` for queer type, times a grading `parM` of the multiplicity space), carrying `A` onto
the model. If every element of a spanning set of `A` has algebraic entries, `W` can be chosen
with algebraic entries. -/
def GradedClassificationStatement : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (par : n → ZMod 2) (A : GradedStarSub par),
    GradedSimple A →
    (∃ (p q m : ℕ) (parM : Fin m → ZMod 2)
        (W : Matrix n ((Fin p ⊕ Fin q) × Fin m) ℂ),
        Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        (∀ i j, W i j ≠ 0 → par i = Sum.elim (fun _ => 0) (fun _ => 1) j.1 + parM j.2) ∧
        (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = matrixModel p q m) ∨
    (∃ (k m : ℕ) (parM : Fin m → ZMod 2) (W : Matrix n ((Fin k × Fin 2) × Fin m) ℂ),
        Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        (∀ i j, W i j ≠ 0 → par i = ((j.1.2 : ℕ) : ZMod 2) + parM j.2) ∧
        (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = queerModel k m)

/-- Algebraic clause of the classification: if `A` is spanned by finitely many matrices with algebraic entries,
the unitary `W` of the classification can be chosen with algebraic entries. -/
def GradedClassificationAlgebraicStatement : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (par : n → ZMod 2) (A : GradedStarSub par),
    GradedSimple A →
    (∃ s : Finset (Matrix n n ℂ),
        Submodule.span ℂ (s : Set (Matrix n n ℂ)) = Subalgebra.toSubmodule A.carrier ∧
        ∀ x ∈ s, ∀ i j, IsAlgebraic ℚ (x i j)) →
    (∃ (p q m : ℕ) (parM : Fin m → ZMod 2)
        (W : Matrix n ((Fin p ⊕ Fin q) × Fin m) ℂ),
        Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        (∀ i j, W i j ≠ 0 → par i = Sum.elim (fun _ => 0) (fun _ => 1) j.1 + parM j.2) ∧
        (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = matrixModel p q m ∧
        ∀ i j, IsAlgebraic ℚ (W i j)) ∨
    (∃ (k m : ℕ) (parM : Fin m → ZMod 2) (W : Matrix n ((Fin k × Fin 2) × Fin m) ℂ),
        Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        (∀ i j, W i j ≠ 0 → par i = ((j.1.2 : ℕ) : ZMod 2) + parM j.2) ∧
        (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = queerModel k m ∧
        ∀ i j, IsAlgebraic ℚ (W i j))

/-- **Averaging.** For an orthonormal basis `v` of `A` for the trace form, consisting of
homogeneous elements, `x ↦ ∑_v (-1)^{|x||v|} v x v^*` (on homogeneous `x`) is the orthogonal
map into the graded commutant of `A`, equal to `x ↦ x ∑_v v v^*` on it. -/
def AveragingStatement : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (par : n → ZMod 2) (A : GradedStarSub par)
    {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Matrix n n ℂ) (pv : ι → ZMod 2),
    (∀ i, v i ∈ A.carrier) → (∀ i, ∀ a b, v i a b ≠ 0 → par a + par b = pv i) →
    (∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0) →
    Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier →
    ∀ (x : Matrix n n ℂ) (px : ZMod 2), (∀ a b, x a b ≠ 0 → par a + par b = px) →
      let avg := ∑ i, sgn (px * pv i) • (v i * x * (v i)ᴴ)
      avg ∈ gradedCommutant par A.carrier ∧
        (x ∈ gradedCommutant par A.carrier → avg = x * ∑ i, v i * (v i)ᴴ)

/-- **Graded block decomposition.** The even central self-adjoint idempotents of a graded
unital `*`-subalgebra that are minimal give a decomposition `A = ⊕ z_d A` with every `z_d A` a
graded-simple graded `*`-algebra (on the range of `z_d`). Stated: there are pairwise orthogonal
nonzero even self-adjoint idempotents `z_d ∈ A`, summing to `1`, each supercommuting with `A`,
such that every element of `A` supercommuting with `A` is a combination of the `z_d`. -/
def GradedBlocksStatement : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (par : n → ZMod 2) (A : GradedStarSub par),
    ∃ (r : ℕ) (z : Fin r → Matrix n n ℂ),
      (∀ d, z d ∈ A.carrier ∧ z d ≠ 0 ∧ z d * z d = z d ∧ (z d)ᴴ = z d ∧
        gradingOp par * z d = z d * gradingOp par ∧ z d ∈ gradedCommutant par A.carrier) ∧
      (∀ d e, d ≠ e → z d * z e = 0) ∧ ∑ d, z d = 1 ∧
      ∀ w ∈ A.carrier, w ∈ gradedCommutant par A.carrier → ∃ c : Fin r → ℂ, w = ∑ d, c d • z d

end SymPlGH.Algebra.Super
