module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.LocallyFinite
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
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-!
# Paste homeomorphisms on named closed patches

A finite closed cover suffices for continuity in both
directions. The common patch values retain the same names
on every overlap.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

/-- Compatible homeomorphisms on two finite closed covers
give one homeomorphism with each exact supplied restriction. -/
theorem exists_homeomorph_of_finiteClosedCover {ι X Y : Type*} [Finite ι] [TopologicalSpace X] [TopologicalSpace Y]
    (A : ι → Set X) (B : ι → Set Y) (coversA : ⋃ i, A i = univ) (coversB : ⋃ i, B i = univ)
    (closedA : ∀ i, IsClosed (A i)) (closedB : ∀ i, IsClosed (B i))
    (patch : ∀ i, A i ≃ₜ B i)
    (agrees : ∀ i j (x : X) (atI : x ∈ A i) (atJ : x ∈ A j),
      (patch i ⟨x,atI⟩).val = (patch j ⟨x,atJ⟩).val)
    (undoAgrees : ∀ i j (y : Y) (atI : y ∈ B i) (atJ : y ∈ B j),
      ((patch i).symm ⟨y,atI⟩).val = ((patch j).symm ⟨y,atJ⟩).val) :
    ∃ H : X ≃ₜ Y,
      (∀ i (x : A i), H x.val = (patch i x).val) ∧
      ∀ i (y : B i), H.symm y.val = ((patch i).symm y).val := by
  have foundA (x : X) : ∃ i, x ∈ A i := mem_iUnion.mp (coversA.symm ▸ mem_univ x)
  have foundB (y : Y) : ∃ i, y ∈ B i := mem_iUnion.mp (coversB.symm ▸ mem_univ y)
  let forward (x : X) := (patch (Classical.choose (foundA x)) ⟨x,Classical.choose_spec (foundA x)⟩).val
  let backward (y : Y) := ((patch (Classical.choose (foundB y))).symm ⟨y,Classical.choose_spec (foundB y)⟩).val
  have forwardRead (i : ι) (x : A i) : forward x.val = (patch i x).val :=
    agrees _ i x.val (Classical.choose_spec (foundA x.val)) x.prop
  have backwardRead (i : ι) (y : B i) : backward y.val = ((patch i).symm y).val :=
    undoAgrees _ i y.val (Classical.choose_spec (foundB y.val)) y.prop
  have left : Function.LeftInverse backward forward := by
    intro x
    obtain ⟨i,site⟩ := foundA x
    let q : A i := ⟨x,site⟩
    let p := patch i q
    have names : forward x = p.val := forwardRead i q
    rw [names,backwardRead i p]
    exact congrArg Subtype.val ((patch i).symm_apply_apply q)
  have right : Function.RightInverse backward forward := by
    intro y
    obtain ⟨i,site⟩ := foundB y
    let p : B i := ⟨y,site⟩
    let q := (patch i).symm p
    have names : backward y = q.val := backwardRead i p
    rw [names,forwardRead i q]
    exact congrArg Subtype.val ((patch i).apply_symm_apply p)
  have contF : Continuous forward := by
    apply (locallyFinite_of_finite A).continuous coversA closedA
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp (patch i).continuous using 1
    funext x
    exact forwardRead i x
  have contG : Continuous backward := by
    apply (locallyFinite_of_finite B).continuous coversB closedB
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp (patch i).symm.continuous using 1
    funext y
    exact backwardRead i y
  exact ⟨⟨⟨forward,backward,left,right⟩,contF,contG⟩,forwardRead,backwardRead⟩

end PlanarHom.MultiGraph
