module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Carry one whole passage through an ordered host product

A block of a host passage is a linear map on the host algebra.
Naturality for multiplication contracts the intermediate index of
the same old word. The regular embeddings retain their shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open scoped BigOperators

variable {K C X : Type*} [Semiring K] [Semiring C] [Module K C] [Fintype X] [DecidableEq X]

/-- The coordinate form of the unit and product naturality
squares for a whole old word on one host algebra. -/
structure HostProductPassage (K C X : Type*) [Semiring K] [Semiring C] [Module K C] [Fintype X] [DecidableEq X] where
  block : X → X → C →ₗ[K] C
  unit : ∀ t s, block t s 1 = if t = s then 1 else 0
  product : ∀ t s f g, block t s (f*g) = ∑ m, block t m f * block m s g

namespace HostProductPassage

variable (Γ : HostProductPassage K C X)

/-- The input and output indices both belong to the whole old word. -/
def matrix (x : C) : Matrix X X C := fun t s => Γ.block t s x

/-- The passage matrix of the identity is the identity. -/
@[simp] theorem matrix_one : Γ.matrix 1 = 1 := by
  ext t s
  exact (Γ.unit t s).trans (Matrix.one_apply (i := t) (j := s)).symm

/-- The host matrix of a product is the product of the host matrices. -/
@[simp] theorem matrix_mul (f g : C) : Γ.matrix (f*g) = Γ.matrix f * Γ.matrix g := by
  ext t s
  rw [Matrix.mul_apply]
  exact Γ.product t s f g

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The second host passage follows the first one, with the
separate old inputs in their original tensor order. -/
def successive (Δ : HostProductPassage K C Y) : HostProductPassage K C (X × Y) where
  block t s := (Δ.block t.2 s.2).comp (Γ.block t.1 s.1)
  unit t s := by
    change Δ.block t.2 s.2 (Γ.block t.1 s.1 1) = _
    rw [Γ.unit]
    by_cases first : t.1 = s.1
    · simp [first,Δ.unit,Prod.ext_iff]
    · simp [first,Prod.ext_iff]
  product t s f g := by
    change (Δ.block t.2 s.2) (Γ.block t.1 s.1 (f*g)) =
      ∑ m : X × Y, Δ.block t.2 m.2 (Γ.block t.1 m.1 f) * Δ.block m.2 s.2 (Γ.block m.1 s.1 g)
    rw [Γ.product,map_sum,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun m _ => Δ.product t.2 s.2 (Γ.block t.1 m f) (Γ.block m s.1 g))

variable {A : Bool → Type*} (embed : (b : Bool) → A b → C)

/-- A source-one passage sends a regular factor back to the
same regular embedding, with the corresponding shore block. -/
def ReadsRegular (pass : (b : Bool) → X → X → A b → A b) : Prop :=
  ∀ b t s a, Γ.block t s (embed b a) = embed b (pass b t s a)

/-- Reading regular passages through two successive host factors reads the regular passage of the
    product. -/
theorem ReadsRegular.successive (Δ : HostProductPassage K C Y)
    {first : (b : Bool) → X → X → A b → A b} {second : (b : Bool) → Y → Y → A b → A b}
    (left : Γ.ReadsRegular embed first) (right : Δ.ReadsRegular embed second) :
    (Γ.successive Δ).ReadsRegular embed (fun b t s a => second b t.2 s.2 (first b t.1 s.1 a)) := by
  intro b t s a
  change Δ.block t.2 s.2 (Γ.block t.1 s.1 (embed b a)) = _
  rw [left,right]

end HostProductPassage

end SymPlGH.NativeOwner
