module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Order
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
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# An innermost component occupies an entire port interval

A finite component partition of a linear rim word is noncrossing
when labels of distinct components cannot alternate. Among its
components, one of minimal span occupies an uninterrupted block.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

/-- Components of the rim word never alternate. -/
def RimComponentsNoncrossing {P J : Type*} (word : List P) (component : P → J) : Prop :=
  ∀ a b c d : Fin word.length, a < b → b < c → c < d →
    component (word.get a) = component (word.get c) →
    component (word.get b) = component (word.get d) →
    component (word.get a) = component (word.get b)

namespace RimComponentsNoncrossing

variable {P J : Type*} {word : List P} {component : P → J}

/-- A component of minimal first-to-last span supplies a contiguous
block, including the case of a single retained port. -/
theorem exists_interval (planar : RimComponentsNoncrossing word component) (live : word ≠ []) :
    ∃ (a b : Fin word.length) (label : J), a ≤ b ∧
      ∀ j : Fin word.length, component (word.get j) = label ↔ a ≤ j ∧ j ≤ b := by
  classical
  let rank (i : Fin word.length) := component (word.get i)
  let occurrences (i : Fin word.length) : Finset (Fin word.length) :=
    Finset.univ.filter (fun j => rank j = rank i)
  have inClass (i j : Fin word.length) : j ∈ occurrences i ↔ rank j = rank i := by simp [occurrences]
  have present (i : Fin word.length) : (occurrences i).Nonempty := ⟨i,(inClass i i).mpr rfl⟩
  let first (i : Fin word.length) := (occurrences i).min' (present i)
  let last (i : Fin word.length) := (occurrences i).max' (present i)
  have firstRead (i : Fin word.length) : rank (first i) = rank i :=
    (inClass i _).mp (Finset.min'_mem _ _)
  have lastRead (i : Fin word.length) : rank (last i) = rank i :=
    (inClass i _).mp (Finset.max'_mem _ _)
  have between {a b : Fin word.length} (same : rank a = rank b) :
      first b ≤ a ∧ a ≤ last b := by
    have has := (inClass b a).mpr same
    exact ⟨Finset.min'_le _ _ has,Finset.le_max' _ _ has⟩
  let span (i : Fin word.length) := (last i).val - (first i).val
  let start : Fin word.length := ⟨0,List.length_pos_iff.mpr live⟩
  have hasSpan : ∃ n, ∃ i, span i = n := ⟨span start,start,rfl⟩
  obtain ⟨chosen,minimal⟩ := Nat.find_spec hasSpan
  have least (i) : span chosen ≤ span i := by
    rw [minimal]
    exact Nat.find_min' hasSpan ⟨i,rfl⟩
  refine ⟨first chosen,last chosen,rank chosen,
    ((between (a := chosen) (b := chosen) rfl).1.trans
      (between (a := chosen) (b := chosen) rfl).2),fun j => ⟨between,?_⟩⟩
  rintro ⟨hLo,hHi⟩
  by_contra separate
  have chosenFirst : first chosen < j := lt_of_le_of_ne hLo
    (fun same => separate (same ▸ firstRead chosen))
  have chosenLast : j < last chosen := lt_of_le_of_ne hHi
    (fun same => separate (same.symm ▸ lastRead chosen))
  have starts : first chosen < first j := by
    rcases lt_trichotomy (first chosen) (first j) with proper | same | earlier
    · exact proper
    · exact (separate ((firstRead j).symm.trans
        ((congrArg rank same).symm.trans (firstRead chosen)))).elim
    · have alternating := planar (first j) (first chosen) j (last chosen)
        earlier chosenFirst chosenLast (firstRead j) ((firstRead chosen).trans (lastRead chosen).symm)
      exact (separate ((firstRead j).symm.trans (alternating.trans (firstRead chosen)))).elim
  have ends : last j < last chosen := by
    rcases lt_trichotomy (last j) (last chosen) with proper | same | later
    · exact proper
    · exact (separate ((lastRead j).symm.trans
        ((congrArg rank same).trans (lastRead chosen)))).elim
    · have alternating := planar (first chosen) j (last chosen) (last j)
        chosenFirst chosenLast later ((firstRead chosen).trans (lastRead chosen).symm) (lastRead j).symm
      exact (separate (alternating.symm.trans (firstRead chosen))).elim
  have compare := least j
  change (last chosen).val - (first chosen).val ≤ (last j).val - (first j).val at compare
  have jRange := between (a := j) (b := j) rfl
  omega

end RimComponentsNoncrossing
end PlanarHom.MultiGraph
