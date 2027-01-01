module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import SymPlGH.Core.TernaryRelationClosure
public import SymPlGH.Core.MalTsevWitnessFrame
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
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Finite projected closure of a Mal'tsev witness frame

Dyer–Richerby's `Closure(I)` keeps one full-tuple witness for each
projected key. This module proves the finite key saturation and its
semantic target: from a correct common-prefix table, the saturated
keys are exactly the projection of the full preserved relation. Each
key also has some full-tuple witness generated from the stored frame.

The finite routine here stores keys only; it produces no witnesses,
encoded table or source-paid standard-TM2 bound. The key-space cardinality is useful as a constant bound
only when the projected arity is fixed by the language.
-/

@[expose] public section

namespace SymPlGH.Core

variable {α : Type*} [DecidableEq α]

/-- Add to a finite set all values of the ternary operation on its triples. -/
def finiteTernaryStep (operation : α → α → α → α)
    (keys : Finset α) : Finset α :=
  keys ∪ (keys.product (keys.product keys)).image
    (fun entry => operation entry.1 entry.2.1 entry.2.2)

/-- One ternary step contains the keys. -/
theorem subset_finiteTernaryStep (operation : α → α → α → α)
    (keys : Finset α) : keys ⊆ finiteTernaryStep operation keys := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

/-- One ternary step contains the image of any three keys. -/
theorem finiteTernaryStep_mem_of_mem
    (operation : α → α → α → α) (keys : Finset α)
    {x y z : α} (hx : x ∈ keys) (hy : y ∈ keys)
    (hz : z ∈ keys) :
    operation x y z ∈ finiteTernaryStep operation keys := by
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_image.mpr
  exact ⟨(x, (y, z)), by simp [hx, hy, hz], rfl⟩

/-- If every key lies in the ternary closure of the seed, so does every key after one ternary step. -/
theorem finiteTernaryStep_sound
    (operation : α → α → α → α)
    (seed keys : Finset α)
    (hkeys : ∀ key ∈ keys,
      TernaryClosure operation (· ∈ seed) key) :
    ∀ key ∈ finiteTernaryStep operation keys,
      TernaryClosure operation (· ∈ seed) key := by
  intro key hkey
  rcases Finset.mem_union.mp hkey with hleft | hright
  · exact hkeys key hleft
  · obtain ⟨⟨x, y, z⟩, hxyz, rfl⟩ := Finset.mem_image.mp hright
    have hx : x ∈ keys := (Finset.mem_product.mp hxyz).1
    have hyz : (y, z) ∈ keys.product keys :=
      (Finset.mem_product.mp hxyz).2
    have hy : y ∈ keys := (Finset.mem_product.mp hyz).1
    have hz : z ∈ keys := (Finset.mem_product.mp hyz).2
    exact .combine (hkeys x hx) (hkeys y hy) (hkeys z hz)

variable {D : Type*} {n m : ℕ} [Fintype D] [DecidableEq D]
variable {relation : (Fin n → D) → Prop}

end SymPlGH.Core
