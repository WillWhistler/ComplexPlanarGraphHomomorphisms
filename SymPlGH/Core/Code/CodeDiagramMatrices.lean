module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Matrix reads of the diagrams on one code

The seed matrices are the two-wire product, the unit, the vacuum
state, and the two-wire exchange. A diagram is built with those
labels, identities, ordered juxtaposition, composition, and adjoint.
The Hom spaces are the complex linear spans of the literal diagram
reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Kronecker

/-- The basis coordinates of a word of copies of one code. -/
abbrev CodeWordIndex (I : Type) (length : ℕ) := Fin length → I

/-- A map from an input word to an output word in their tensor bases. -/
abbrev CodeWordMatrix (I : Type) (input output : ℕ) :=
  Matrix (CodeWordIndex I output) (CodeWordIndex I input) ℂ

/-- Juxtapose two matrix maps in left-to-right wire order. -/
def codeWordKronecker {I : Type} {a b c d : ℕ}
    (f : CodeWordMatrix I a b) (g : CodeWordMatrix I c d) :
    CodeWordMatrix I (a + c) (b + d) :=
  (f ⊗ₖ g).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm

/-- The Kronecker product of code-word matrices has, at concatenated indices, the product of the
    entries. -/
@[simp]
theorem codeWordKronecker_append {I : Type} {a b c d : ℕ}
    (f : CodeWordMatrix I a b) (g : CodeWordMatrix I c d)
    (x : CodeWordIndex I b) (y : CodeWordIndex I d)
    (u : CodeWordIndex I a) (v : CodeWordIndex I c) :
    codeWordKronecker f g (Fin.append x y) (Fin.append u v) = f x u * g y v := by
  change (f ⊗ₖ g) ((Fin.appendEquiv b d).symm (Fin.appendEquiv b d (x, y)))
    ((Fin.appendEquiv a c).symm (Fin.appendEquiv a c (u, v))) = _
  simp only [Equiv.symm_apply_apply, Matrix.kronecker_apply]

/-- The Kronecker product of code word matrices is multiplicative. -/
theorem codeWordKronecker_mul {I : Type} [Fintype I] {a b c d e f : ℕ}
    (left : CodeWordMatrix I a b) (right : CodeWordMatrix I d e)
    (left' : CodeWordMatrix I b c) (right' : CodeWordMatrix I e f) :
    codeWordKronecker (left' * left) (right' * right) =
      codeWordKronecker left' right' * codeWordKronecker left right := by
  unfold codeWordKronecker
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- The Kronecker product of identities is the identity. -/
theorem codeWordKronecker_one {I : Type} [DecidableEq I] (a b : ℕ) :
    codeWordKronecker (1 : CodeWordMatrix I a a) (1 : CodeWordMatrix I b b) = 1 := by
  unfold codeWordKronecker
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The four distinguished generating maps on the chosen code basis. -/
structure CodeDiagramSeed (I : Type) where
  mul : CodeWordMatrix I 2 1
  unit : CodeWordMatrix I 0 1
  vacuum : CodeWordMatrix I 0 1
  exchange : CodeWordMatrix I 2 2

/-- Ordered diagrams built from the four code labels. The syntax has
no linear-combination constructor. -/
inductive CodeDiagram : ℕ → ℕ → Type
  | identity (n : ℕ) : CodeDiagram n n
  | mul : CodeDiagram 2 1
  | unit : CodeDiagram 0 1
  | vacuum : CodeDiagram 0 1
  | exchange : CodeDiagram 2 2
  | comp {a b c} : CodeDiagram a b → CodeDiagram b c → CodeDiagram a c
  | tensor {a b c d} : CodeDiagram a b → CodeDiagram c d → CodeDiagram (a + c) (b + d)
  | adjoint {a b} : CodeDiagram a b → CodeDiagram b a

namespace CodeDiagramSeed

variable {I : Type} [Fintype I] [DecidableEq I] (S : CodeDiagramSeed I)

/-- Evaluate an ordered diagram as the matrix on its original ordered
input and output wire bases. -/
def read : {a b : ℕ} → CodeDiagram a b → CodeWordMatrix I a b
  | _, _, .identity _ => 1
  | _, _, .mul => S.mul
  | _, _, .unit => S.unit
  | _, _, .vacuum => S.vacuum
  | _, _, .exchange => S.exchange
  | _, _, .comp f g => read g * read f
  | _, _, .tensor f g => codeWordKronecker (read f) (read g)
  | _, _, .adjoint f => (read f)ᴴ

/-- Matrix Hom space generated by the literal diagram reads. -/
def homSpan (a b : ℕ) : Submodule ℂ (CodeWordMatrix I a b) :=
  Submodule.span ℂ (Set.range (S.read : CodeDiagram a b → CodeWordMatrix I a b))

/-- The matrix read of a code diagram lies in the hom span. -/
theorem read_mem_homSpan {a b : ℕ} (D : CodeDiagram a b) :
    S.read D ∈ S.homSpan a b :=
  Submodule.subset_span ⟨D, rfl⟩

/-- The identity matrix lies in the hom span. -/
theorem one_mem_homSpan (a : ℕ) : (1 : CodeWordMatrix I a a) ∈ S.homSpan a a :=
  S.read_mem_homSpan (.identity a)

/-- The hom spans are closed under composition. -/
theorem mul_mem_homSpan {a b c : ℕ} {f : CodeWordMatrix I a b} {g : CodeWordMatrix I b c}
    (hf : f ∈ S.homSpan a b) (hg : g ∈ S.homSpan b c) : g * f ∈ S.homSpan a c := by
  refine Submodule.span_induction₂ (p := fun F G _ _ => G * F ∈ S.homSpan a c)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact S.read_mem_homSpan (.comp F G)
  · intro _ _
    rw [Matrix.mul_zero]
    exact (S.homSpan a c).zero_mem
  · intro _ _
    rw [Matrix.zero_mul]
    exact (S.homSpan a c).zero_mem
  · intro _ _ _ _ _ _ x y
    rw [Matrix.mul_add]
    exact (S.homSpan a c).add_mem x y
  · intro _ _ _ _ _ _ x y
    rw [Matrix.add_mul]
    exact (S.homSpan a c).add_mem x y
  · intro r _ _ _ _ h
    rw [Matrix.mul_smul]
    exact (S.homSpan a c).smul_mem r h
  · intro r _ _ _ _ h
    rw [Matrix.smul_mul]
    exact (S.homSpan a c).smul_mem r h

/-- The hom spans are closed under adjoints. -/
theorem adjoint_mem_homSpan {a b : ℕ} {f : CodeWordMatrix I a b}
    (hf : f ∈ S.homSpan a b) : fᴴ ∈ S.homSpan b a := by
  refine Submodule.span_induction (p := fun F _ => Fᴴ ∈ S.homSpan b a) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨F, rfl⟩
    exact S.read_mem_homSpan (.adjoint F)
  · rw [Matrix.conjTranspose_zero]
    exact (S.homSpan b a).zero_mem
  · intro _ _ _ _ x y
    rw [Matrix.conjTranspose_add]
    exact (S.homSpan b a).add_mem x y
  · intro r _ _ h
    rw [Matrix.conjTranspose_smul]
    exact (S.homSpan b a).smul_mem (star r) h

/-- The hom spans are closed under Kronecker products. -/
theorem kronecker_mem_homSpan {a b c d : ℕ} {f : CodeWordMatrix I a b} {g : CodeWordMatrix I c d}
    (hf : f ∈ S.homSpan a b) (hg : g ∈ S.homSpan c d) :
    codeWordKronecker f g ∈ S.homSpan (a + c) (b + d) := by
  let T := S.homSpan (a + c) (b + d)
  refine Submodule.span_induction₂ (p := fun F G _ _ => codeWordKronecker F G ∈ T)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact S.read_mem_homSpan (.tensor F G)
  · intro _ _
    rw [codeWordKronecker, Matrix.zero_kronecker]
    exact T.zero_mem
  · intro _ _
    rw [codeWordKronecker, Matrix.kronecker_zero]
    exact T.zero_mem
  · intro _ _ _ _ _ _ x y
    rw [codeWordKronecker, Matrix.add_kronecker]
    exact T.add_mem x y
  · intro _ _ _ _ _ _ x y
    rw [codeWordKronecker, Matrix.kronecker_add]
    exact T.add_mem x y
  · intro r _ _ _ _ h
    rw [codeWordKronecker, Matrix.smul_kronecker]
    exact T.smul_mem r h
  · intro r _ _ _ _ h
    rw [codeWordKronecker, Matrix.kronecker_smul]
    exact T.smul_mem r h

end CodeDiagramSeed

end SymPlGH
