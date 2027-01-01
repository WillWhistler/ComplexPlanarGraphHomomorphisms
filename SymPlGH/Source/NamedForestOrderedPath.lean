module

public import SymPlGH.Source.NamedEdgeForest
public import Mathlib.Order.Fin.Basic
public import Batteries.Linter.Simp
public import Mathlib.Data.Int.DivMod

/-!
# A trail of named forest edges has no repeated vertex

The portion after any cut uses only the later edge names. If
it returned to the earlier vertex, deleting the first edge
would still leave its two endpoints connected.
-/

@[expose] public section

namespace SymPlGH.Source

open Relation

variable {V E : Type*} {n : ℕ}

/-- Distinct original forest edges along a walk force distinct
vertices along that same walk. -/
theorem NamedEdgeForest.vertices_injective_of_trail {source target : E → V} {used : Set E}
    (forest : NamedEdgeForest source target used)
    (vertex : Fin (n+1) → V) (edge : Fin n → E)
    (uses : ∀ i, edge i ∈ used) (distinct : Function.Injective edge)
    (adjacent : ∀ i, (source (edge i) = vertex i.castSucc ∧ target (edge i) = vertex i.succ) ∨
      (source (edge i) = vertex i.succ ∧ target (edge i) = vertex i.castSucc)) :
    Function.Injective vertex := by
  have walk (S : Set E) (a b : Fin (n+1)) (order : a ≤ b)
      (keep : ∀ i : Fin n, a.val ≤ i.val → i.val < b.val → edge i ∈ S) :
      NamedEdgeConnected source target S (vertex a) (vertex b) := by
    induction b using Fin.induction generalizing a with
    | zero =>
      have same : a = 0 := Fin.le_zero_iff.mp order
      rw [same]
      exact EqvGen.refl _
    | succ i ih =>
      by_cases same : a = i.succ
      · rw [same]
        exact EqvGen.refl _
      have before : a ≤ i.castSucc := by
        have strict := lt_of_le_of_ne order same
        change a.val < i.val+1 at strict
        change a.val ≤ i.val
        omega
      have prior := ih a before (fun j low high => keep j low (by change j.val < i.val at high; exact high.trans (Nat.lt_succ_self _)))
      have crosses : NamedEdgeConnected source target S (vertex i.castSucc) (vertex i.succ) := by
        have retained := keep i before (Nat.lt_succ_self _)
        rcases adjacent i with ⟨left,right⟩ | ⟨left,right⟩
        · exact EqvGen.rel _ _ ⟨edge i,retained,left,right⟩
        · exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨edge i,retained,left,right⟩)
      exact EqvGen.trans _ _ _ prior crosses
  have forbid (first last : Fin (n+1)) (strict : first < last) (same : vertex first = vertex last) : False := by
    let cut : Fin n := ⟨first.val,by have := last.isLt; change first.val < last.val at strict; omega⟩
    have start : cut.castSucc = first := Fin.ext rfl
    have order : cut.succ ≤ last := by
      change first.val+1 ≤ last.val
      exact strict
    have bypass := walk (used \ {edge cut}) cut.succ last order
      (fun i later _ => ⟨uses i,fun equal => by
        have identical := distinct (Set.mem_singleton_iff.mp equal)
        change cut.val+1 ≤ i.val at later
        rw [identical] at later
        omega⟩)
    have loop : NamedEdgeConnected source target (used \ {edge cut}) (vertex cut.succ) (vertex cut.castSucc) := by
      rwa [start,same]
    apply forest (edge cut) (uses cut)
    rcases adjacent cut with ⟨left,right⟩ | ⟨left,right⟩
    · rw [left,right]
      exact EqvGen.symm _ _ loop
    · rw [left,right]
      exact loop
  intro first last same
  rcases lt_trichotomy first last with before | equal | after
  · exact (forbid first last before same).elim
  · exact equal
  · exact (forbid last first after same.symm).elim

end SymPlGH.Source
