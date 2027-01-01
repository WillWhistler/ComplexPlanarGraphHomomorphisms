module

public import SymPlGH.Evaluation.Odd.Selection.Grades
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Data.Fintype.Order
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The neutral algebra at the matching cut and its grading (Lemma 15.16)

Lemma 15.16: at one old slot pair, on one common unit
component, the algebra `C = S S^v ⊆ End(S)` at the matching cut is graded by the product `G` of
the two position groups, `C = ⊕_g C_g`; the restriction `μ_{g,h}` of `μ = s^{1/2} m_C` to
`C_g ⊗ C_h` is a coisometry onto `C_{g+h}`; the unit lies in `C_0`, the adjoint carries `C_g` onto
`C_{-g}`, and `C_0 = B` is the vacuum. By Lemma 15.16 the algebra `C` is the sum of the endomorphism
algebras of the columns of `S`, block diagonal in `End(S)`.

In matrices: `S = ℂ^ι`, the grades are subspaces `C_g` of `Matrix ι ι ℂ`, closed under products,
pairwise orthogonal for the Hilbert–Schmidt form `⟨a, b⟩ = Tr(aᴴ b)` of `S`. The coisometry of
`μ_{g,h}` is, for every `x ∈ C_{g+h}`, `μ_{g,h} μ_{g,h}^* x = x Q_h` with
`Q_h = ∑ bᴴ b` over a Parseval frame `b` of `C_h`; it is the statement that every `Q_h` is one
scalar `κ` (take `x = 1`). The centre of `C` may be larger than the scalars, the loop algebras of
Lemma 15.17 and the diagonal pairs of Lemma 15.17 being commutative group algebras.

The condition that a central element of `C` lying in the vacuum `B` is a scalar (`Factor`) is not
part of the data: Lemma 15.17 allows several blocks on one common unit component, and the grades need
not move them transitively. It holds exactly when they do (`BlockDims.blockMove_surjective`), and it
is assumed only where a consumer moves one block onto another.

* `MatchingCutAlgebra`: these data.
* `MatchingCutAlgebra.grading`: the `Grading G` of `Grades.lean` on the ambient matrix ring.
* `MatchingCutAlgebra.split`: the split of the unit at every grade, `u_g = μ_{g,-g}^* ι`.
* `MatchingCutAlgebra.vacuum`: `B = C_0` as a `StarSubalgebra`.
* `MatchingCutAlgebra.Factor`: a central element of `C` in the vacuum is a scalar.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators

/-- **The graded neutral algebra of the matching cut in matrices** (Lemma 15.16): the graded neutral algebra
`C = ⊕_g C_g` of the matching cut on
the coordinates `ι` of `S`, with the coisometric graded products (a Parseval frame of every grade
with the same Gram scalar `κ = s^{-1}`) and the scalars as the central elements of the vacuum (one
common unit component, Lemma 15.17). -/
structure MatchingCutAlgebra where
  /-- The coordinates of `S`. -/
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  /-- The product of the two position groups. -/
  G : Type
  [grp : AddCommGroup G]
  [finG : Fintype G]
  [decG : DecidableEq G]
  /-- The grade `C_g`. -/
  part : G → Submodule ℂ (Matrix ι ι ℂ)
  mul_mem : ∀ {g h : G} {a b : Matrix ι ι ℂ}, a ∈ part g → b ∈ part h → a * b ∈ part (g + h)
  one_mem : (1 : Matrix ι ι ℂ) ∈ part 0
  /-- The adjoint carries `C_g` onto `C_{-g}`. -/
  star_mem : ∀ {g : G} {a : Matrix ι ι ℂ}, a ∈ part g → aᴴ ∈ part (-g)
  /-- Distinct grades are orthogonal for the form of `S`. -/
  orthogonal : ∀ {g h : G} {a b : Matrix ι ι ℂ}, g ≠ h → a ∈ part g → b ∈ part h →
    (aᴴ * b).trace = 0
  /-- The Gram scalar `s^{-1}` of the coisometric products. -/
  gramScalar : ℝ
  gramScalar_pos : 0 < gramScalar
  /-- The grading by positions: every grade has a Parseval frame `b` with `∑ bᴴ b = s^{-1}`. -/
  gram : ∀ g : G, ∃ (κ : Type) (_ : Fintype κ) (b : κ → Matrix ι ι ℂ), (∀ k, b k ∈ part g) ∧
    (∀ x ∈ part g, x = ∑ k, ((b k)ᴴ * x).trace • b k) ∧
    ∑ k, (b k)ᴴ * b k = (gramScalar : ℂ) • (1 : Matrix ι ι ℂ)

namespace MatchingCutAlgebra

attribute [instance] MatchingCutAlgebra.fin MatchingCutAlgebra.dec MatchingCutAlgebra.grp
  MatchingCutAlgebra.finG MatchingCutAlgebra.decG

variable (A : MatchingCutAlgebra)

/-- **A central element of the algebra in the vacuum is a scalar**: the grades move the blocks of the vacuum
transitively. The centre of `C` may be larger (the loops of Lemma 15.17). -/
def Factor : Prop :=
  ∀ z : Matrix A.ι A.ι ℂ, z ∈ A.part 0 → (∀ c ∈ (⨆ g, A.part g), z * c = c * z) →
    ∃ t : ℂ, z = t • (1 : Matrix A.ι A.ι ℂ)

/-- The algebra `C = ⊕_g C_g`. -/
def C : Submodule ℂ (Matrix A.ι A.ι ℂ) := ⨆ g, A.part g

/-- The grading of `Grades.lean`, on the ambient matrix ring. -/
def grading : Grading A.G (Matrix A.ι A.ι ℂ) where
  part g := (A.part g).toAddSubgroup
  mul_mem := A.mul_mem
  one_mem := A.one_mem

/-- Membership in a part of the grading is membership in the corresponding graded part. -/
@[simp] theorem mem_grading_part {g : A.G} {a : Matrix A.ι A.ι ℂ} :
    a ∈ A.grading.part g ↔ a ∈ A.part g := Iff.rfl

/-- Each graded part lies in the neutral algebra. -/
theorem part_le_C (g : A.G) : A.part g ≤ A.C := le_iSup A.part g

/-- A chosen Parseval frame of the grade `g`. -/
structure Frame (g : A.G) where
  κ : Type
  [fin : Fintype κ]
  b : κ → Matrix A.ι A.ι ℂ
  mem : ∀ k, b k ∈ A.part g
  parseval : ∀ x ∈ A.part g, x = ∑ k, ((b k)ᴴ * x).trace • b k
  gram : ∑ k, (b k)ᴴ * b k = (A.gramScalar : ℂ) • (1 : Matrix A.ι A.ι ℂ)

attribute [instance] Frame.fin

/-- The chosen frame of every grade. -/
def frame (g : A.G) : A.Frame g :=
  let h := A.gram g
  let κ := Classical.choose h
  let h₁ := Classical.choose_spec h
  let fκ := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let b := Classical.choose h₂
  let p := Classical.choose_spec h₂
  @Frame.mk A g κ fκ b p.1 p.2.1 p.2.2

/-- **The split of the unit at grade `g`** (Lemma 15.16): `x_k = s bᴴ_k ∈ C_g`, `y_k = b_k ∈ C_{-g}`
for the frame `b` of `C_{-g}`: `∑ x_k y_k = 1`. -/
def split (g : A.G) : A.grading.Split g where
  ι := (A.frame (-g)).κ
  x k := ((A.gramScalar : ℂ)⁻¹) • ((A.frame (-g)).b k)ᴴ
  y k := (A.frame (-g)).b k
  x_mem k := by
    have h := A.star_mem ((A.frame (-g)).mem k)
    rw [neg_neg] at h
    exact (A.part g).smul_mem _ h
  y_mem k := (A.frame (-g)).mem k
  sum := by
    have hs : (A.gramScalar : ℂ) ≠ 0 := by exact_mod_cast A.gramScalar_pos.ne'
    simp only [Matrix.smul_mul, ← Finset.smul_sum, (A.frame (-g)).gram, smul_smul,
      inv_mul_cancel₀ hs, one_smul]

/-- The vacuum `B = C_0`, a unital star subalgebra of the matrices. -/
def vacuum : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ) where
  carrier := A.part 0
  mul_mem' {a b} ha hb := by
    have := A.mul_mem ha hb
    rwa [add_zero] at this
  one_mem' := A.one_mem
  add_mem' := (A.part 0).add_mem
  zero_mem' := (A.part 0).zero_mem
  algebraMap_mem' t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (A.part 0).smul_mem t A.one_mem
  star_mem' {a} ha := by
    have := A.star_mem ha
    rwa [neg_zero] at this

/-- The vacuum consists of the elements of grade zero. -/
@[simp] theorem mem_vacuum {a : Matrix A.ι A.ι ℂ} : a ∈ A.vacuum ↔ a ∈ A.part 0 := Iff.rfl

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
