module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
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
# Pins and centre images commute on a piece read by the central cut of its copy (Lemma 15.17)

Lemma 15.17 (the `c` copy of the input goes to the `c` summand of the output, where `e` is the central cut `z_c`,
zero on the other middle positions; the cuts of the copies are central: the copied point flips through every code).

Let the piece `Θ` lie under one pin `u` (`F_t Θ = [t = u] Θ`), and let every centre image act on `Θ` as an element
commuting with all pins, the reading of the central cut of the copy (`R_h Θ = Z_h Θ`, `F_t Z_h = Z_h F_t`), all beside
the identity of a second factor. Then `F_t` and `R_h` commute on `Θ` for all `t, h` (`pin_centre_comm_on_copyCentral`).
`CopyCentralRead` packages these inputs; it gives the commutation field `hFRL` of the unit pin data
(`CopyCentralRead.comm`) using no crossing at a point other than the copied one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r Y T H Z : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] [DecidableEq T]

/-- Products beside the identity of a second factor act one after the other. -/
theorem kron_one_mul_act (M N : Matrix r r ℂ) (Θ : Matrix (r × Y) Z ℂ) :
    ((M * N) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = (M ⊗ₖ (1 : Matrix Y Y ℂ)) * ((N ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **Pins and centre images commute on a piece read by the central cut of its copy** (Lemma 15.17): if `Θ` lies
under the pin `u` and each centre image acts on `Θ` as an element `Z_h` commuting with every pin, then
`F_t R_h Θ = R_h F_t Θ` beside the identity of a second factor. -/
theorem pin_centre_comm_on_copyCentral (F : T → Matrix r r ℂ) (R Zc : H → Matrix r r ℂ) (Θ : Matrix (r × Y) Z ℂ)
    (u : T) (hP1 : ∀ t, (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if t = u then Θ else 0)
    (hZ : ∀ h, (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = (Zc h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ)
    (hZc : ∀ t h, F t * Zc h = Zc h * F t) (t : T) (h : H) :
    (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) =
      (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * ((F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) := by
  rw [hZ h, ← kron_one_mul_act, hZc t h, kron_one_mul_act, hP1 t]
  by_cases ht : t = u
  · simp only [ht, ↓reduceIte, hZ h]
  · simp only [ht, ↓reduceIte, Matrix.mul_zero]

/-- **A piece read by the central cut of its copy** (Lemma 15.17): the piece lies under one pin `u`, and every centre
image acts on it as an element commuting with all pins. -/
def CopyCentralRead (F : T → Matrix r r ℂ) (R : H → Matrix r r ℂ) (Θ : Matrix (r × Y) Z ℂ) : Prop :=
  ∃ (u : T) (Zc : H → Matrix r r ℂ),
    (∀ t, (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = if t = u then Θ else 0) ∧
    (∀ h, (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = (Zc h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) ∧
    ∀ t h, F t * Zc h = Zc h * F t

/-- **On a piece read by the central cut of its copy the pins and the centre images commute** (Lemma 15.17). -/
theorem CopyCentralRead.comm {F : T → Matrix r r ℂ} {R : H → Matrix r r ℂ} {Θ : Matrix (r × Y) Z ℂ}
    (hO : CopyCentralRead F R Θ) (t : T) (h : H) :
    (F t ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R h ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) =
      (R h ⊗ₖ (1 : Matrix Y Y ℂ)) * ((F t ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ) := by
  obtain ⟨u, Zc, hP1, hZ, hZc⟩ := hO
  exact pin_centre_comm_on_copyCentral F R Zc Θ u hP1 hZ hZc t h

end SymPlGH.Evaluation.Odd.Record
