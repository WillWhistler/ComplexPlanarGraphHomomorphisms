module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic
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
# Number the cuts of a finite interval in order

A list of interior indices, with the two interval endpoints
adjoined, determines the consecutive gaps used by a contour.
-/

@[expose] public section

namespace SymPlGH.Source

/-- Insert all selected interior indices between the two
endpoints in increasing order. No selected position lies in
a gap between consecutive cuts. -/
theorem exists_finiteIntervalCuts (length : ℕ) (positive : 0 < length)
    (selected : Set ℕ) (interior : ∀ k ∈ selected, 0 < k ∧ k < length) :
    ∃ (count : ℕ) (cut : Fin (count + 2) → ℕ),
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (count + 1)) = length ∧
      (∀ k, k ∈ selected ↔ ∃ i : Fin count, cut i.castSucc.succ = k) ∧
      ∀ i : Fin (count + 1), ∀ k, cut i.castSucc < k → k < cut i.succ → k ∉ selected := by
  classical
  let row := ((Finset.range length).filter (· ∈ selected)).sort
  have exactRow (k : ℕ) : k ∈ row ↔ k ∈ selected := by
    change k ∈ ((Finset.range length).filter (· ∈ selected)).sort ↔ _
    rw [Finset.mem_sort,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun keep => ⟨(interior k keep).2,keep⟩⟩
  have sorted : StrictMono row.get := (Finset.sortedLT_sort _).strictMono_get
  let cut : Fin (row.length + 2) → ℕ := Fin.cases 0 (Fin.lastCases length row.get)
  have first : cut 0 = 0 := rfl
  have last : cut (Fin.last (row.length+1)) = length := by
    change Fin.cases 0 (Fin.lastCases length row.get) (Fin.last row.length).succ = length
    rw [Fin.cases_succ,Fin.lastCases_last]
  have middle (i : Fin row.length) : cut i.castSucc.succ = row.get i := by simp [cut]
  have interiorCuts (k : ℕ) : k ∈ selected ↔ ∃ i : Fin row.length, cut i.castSucc.succ = k := by
    rw [← exactRow]
    simp only [middle,List.mem_iff_get]
  have increasing : StrictMono cut := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_cases atFirst : i.val = 0
    · have z : i.castSucc = 0 := Fin.ext atFirst
      rw [z,first]
      by_cases wide : row.length = 0
      · have endCut : i.succ = Fin.last (row.length+1) := Fin.ext (by simp [atFirst,wide])
        rw [endCut,last]
        exact positive
      · let a : Fin row.length := ⟨0,by omega⟩
        have next : i.succ = a.castSucc.succ := Fin.ext (by exact congrArg (· + 1) atFirst)
        rw [next,middle]
        exact (interior _ ((exactRow _).mp (List.get_mem row a))).1
    · have prevInside : i.val - 1 < row.length := by have := i.isLt; omega
      let back : Fin row.length := ⟨i.val-1,prevInside⟩
      have prior : i.castSucc = back.castSucc.succ := Fin.ext (by change i.val = i.val-1+1; omega)
      rw [prior,middle]
      by_cases endCut : i.val = row.length
      · have endAt : i.succ = Fin.last (row.length+1) := Fin.ext (congrArg (· + 1) endCut)
        rw [endAt,last]
        exact (interior _ ((exactRow _).mp (List.get_mem row back))).2
      · let next : Fin row.length := ⟨i.val,by have := i.isLt; omega⟩
        have nextAt : i.succ = next.castSucc.succ := Fin.ext rfl
        rw [nextAt,middle]
        exact sorted (show back.val < next.val by change i.val-1<i.val; omega)
  refine ⟨row.length,cut,increasing,first,last,interiorCuts,?_⟩
  intro i k after before selectedK
  obtain ⟨c,read⟩ := (interiorCuts k).mp selectedK
  rw [← read] at after before
  have left := increasing.lt_iff_lt.mp after
  have right := increasing.lt_iff_lt.mp before
  change i.val < c.val+1 at left
  change c.val+1 < i.val+1 at right
  omega

end SymPlGH.Source
