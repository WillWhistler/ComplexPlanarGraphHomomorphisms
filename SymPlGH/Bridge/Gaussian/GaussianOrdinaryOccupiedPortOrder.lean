module

public import SymPlGH.Core.GaussianOrdinaryMatchgateChart
public import Mathlib.Data.Finset.Sort
public import SymPlGH.Core.GaussianBorderedForcedAux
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
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The exact order of occupied Boolean ports

The chart's occupied physical positions use `Finset.orderEmbOfFin`.
The public row compiler retains ports by filtering their original
list. These two orders coincide, including when no port is occupied.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Core.Gaussian

/-- The ordered occupied positions are exactly the original finite
range filtered by the Boolean assignment. -/
theorem occupiedBooleanPorts_sort_eq_filter_finRange
    {n : ℕ} (assignment : Fin n → Fin 2) :
    (occupiedBooleanPorts assignment).sort (· ≤ ·) =
      (List.finRange n).filter
        (fun port => decide (assignment port = 1)) := by
  let occupied := occupiedBooleanPorts assignment
  have hsorted :
      ((List.finRange n).filter
        (fun port => decide (assignment port = 1))).SortedLT :=
    ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
  apply occupied.sortedLT_sort.eq_of_mem_iff hsorted
  intro port
  simp [occupied, occupiedBooleanPorts]

/-- The order embedding used by the occupied bordered matrix reads
the same physical position word as the compiler's Boolean filter. -/
theorem occupiedBooleanPorts_orderWord
    {n : ℕ} (assignment : Fin n → Fin 2) :
    List.ofFn (fun index : Fin
      (occupiedBooleanPorts assignment).card =>
        (occupiedBooleanPorts assignment).orderEmbOfFin
          rfl index) =
      (List.finRange n).filter
        (fun port => decide (assignment port = 1)) := by
  rw [List.ofFn_eq_map,
    Finset.listMap_orderEmbOfFin_finRange,
    occupiedBooleanPorts_sort_eq_filter_finRange]

/-- Any payload attached to each original port is retained in the
same order as the occupied chart's finite-set order embedding. -/
theorem occupiedBooleanPorts_orderWord_map
    {n : ℕ} {α : Type}
    (assignment : Fin n → Fin 2)
    (payload : Fin n → α) :
    ((List.finRange n).filter
      (fun port => decide (assignment port = 1))).map payload =
      List.ofFn (fun index : Fin
        (occupiedBooleanPorts assignment).card =>
        payload ((occupiedBooleanPorts assignment).orderEmbOfFin
          rfl index)) := by
  rw [← occupiedBooleanPorts_orderWord assignment]
  exact List.map_ofFn

/-- Selecting positions from an arbitrary physical-plus-auxiliary
word by the chart's forced-auxiliary map prints the Boolean-filtered
physical word followed by the complete auxiliary word. -/
theorem forcedAuxWord_get_append
    {α : Type} (physical auxiliary : List α)
    (assignment : Fin physical.length → Fin 2) :
    List.ofFn (fun index : Fin
      ((occupiedBooleanPorts assignment).card +
        auxiliary.length) =>
      (physical ++ auxiliary).get
        (Fin.cast (by simp :
          physical.length + auxiliary.length =
            (physical ++ auxiliary).length)
          (forcedAuxModeIndex
            (r := auxiliary.length)
            (occupiedBooleanPorts assignment) index))) =
      ((List.finRange physical.length).filter
        (fun port => decide (assignment port = 1))).map
          physical.get ++ auxiliary := by
  let occupied := occupiedBooleanPorts assignment
  let hsize : physical.length + auxiliary.length =
      (physical ++ auxiliary).length := by simp
  have hfun :
      (fun index : Fin (occupied.card + auxiliary.length) =>
        (physical ++ auxiliary).get
          (Fin.cast hsize
            (forcedAuxModeIndex (r := auxiliary.length)
              occupied index))) =
      Fin.append
        (fun index : Fin occupied.card =>
          physical.get (occupied.orderEmbOfFin rfl index))
        (fun index : Fin auxiliary.length =>
          auxiliary.get index) := by
    funext index
    cases index using Fin.addCases with
    | left index =>
        simp [forcedAuxModeIndex, Fin.append_left,
          List.get_eq_getElem, Fin.cast]
    | right index =>
        simp [forcedAuxModeIndex, Fin.append_right,
          List.get_eq_getElem, Fin.cast]
  change List.ofFn (fun index : Fin
      (occupied.card + auxiliary.length) =>
        (physical ++ auxiliary).get
          (Fin.cast hsize
            (forcedAuxModeIndex (r := auxiliary.length)
              occupied index))) = _
  rw [hfun, List.ofFn_fin_append,
    List.ofFn_get]
  exact congrArg (· ++ auxiliary)
    (occupiedBooleanPorts_orderWord_map
      assignment physical.get).symm

/-- A numeric keep predicate that agrees with the Boolean port bits
and keeps every auxiliary mode yields precisely the forced-auxiliary
selected word of the original concatenated mode list. -/
theorem forcedAuxWord_filter_append
    {α : Type} (physical auxiliary : List α)
    (assignment : Fin physical.length → Fin 2)
    (keep : α → Bool)
    (hphysical : ∀ index : Fin physical.length,
      keep (physical.get index) =
        decide (assignment index = 1))
    (hauxiliary : ∀ mode ∈ auxiliary, keep mode = true) :
    (physical ++ auxiliary).filter keep =
      List.ofFn (fun index : Fin
        ((occupiedBooleanPorts assignment).card +
          auxiliary.length) =>
        (physical ++ auxiliary).get
          (Fin.cast (by simp :
            physical.length + auxiliary.length =
              (physical ++ auxiliary).length)
            (forcedAuxModeIndex
              (r := auxiliary.length)
              (occupiedBooleanPorts assignment) index))) := by
  have hphysicalWord :
      physical.filter keep =
        ((List.finRange physical.length).filter
          (fun port => decide (assignment port = 1))).map
            physical.get := by
    calc
      physical.filter keep =
          ((List.finRange physical.length).map physical.get).filter
            keep := by
        rw [← List.ofFn_eq_map, List.ofFn_get]
      _ = ((List.finRange physical.length).filter
            (keep ∘ physical.get)).map physical.get := by
        rw [List.filter_map]
      _ = ((List.finRange physical.length).filter
            (fun port => decide (assignment port = 1))).map
              physical.get := by
        have hpred : (keep ∘ physical.get) =
            (fun port => decide (assignment port = 1)) := by
          funext port
          exact hphysical port
        rw [hpred]
  have hauxiliaryWord : auxiliary.filter keep = auxiliary :=
    List.filter_eq_self.mpr (by
      intro mode hmode
      simpa only [hauxiliary mode hmode])
  rw [List.filter_append, hphysicalWord, hauxiliaryWord]
  exact (forcedAuxWord_get_append
    physical auxiliary assignment).symm

end SymPlGH.Bridge.Gaussian
