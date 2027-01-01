module

public import SymPlGH.Source.NamedEdgeForest
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Data.List.Pairwise
public import Batteries.Linter.Simp
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.TakeDrop

/-!
# Steiner subtrees of a finite forest of named edges

An edge belongs to the subtree exactly when deleting it separates
two specified terminals. The definition keeps the actual edge
names, including parallel occurrence labels in the ambient graph.
-/

@[expose] public section

namespace SymPlGH.Source

open Relation

variable {V E : Type*} (source target : E → V)

/-- A path in a subforest can avoid a removed edge whenever the larger forest admits that avoidance. -/
theorem namedEdgeConnected_delete_of_forest
    {full used : Set E} (forest : NamedEdgeForest source target full)
    (subset : used ⊆ full) {e : E} (live : e ∈ used) {a b : V}
    (path : NamedEdgeConnected source target used a b)
    (avoids : NamedEdgeConnected source target (full \ {e}) a b) :
    NamedEdgeConnected source target (used \ {e}) a b := by
  have restored : insert e (used \ {e}) = used := by rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem live]
  rw [← restored,namedEdgeConnected_insert] at path
  rcases path with path | ⟨left,right⟩ | ⟨left,right⟩
  · exact path
  · exfalso
    have lift := namedEdgeConnected_mono source target (Set.sdiff_subset_sdiff_left subset : used \ {e} ⊆ full \ {e})
    exact forest e (subset live) (EqvGen.trans _ a _
      (EqvGen.symm _ _ (lift _ _ left)) (EqvGen.trans _ b _ avoids (EqvGen.symm _ _ (lift _ _ right))))
  · exfalso
    have lift := namedEdgeConnected_mono source target (Set.sdiff_subset_sdiff_left subset : used \ {e} ⊆ full \ {e})
    exact forest e (subset live) (EqvGen.trans _ b _
      (lift _ _ right) (EqvGen.trans _ a _ (EqvGen.symm _ _ avoids) (lift _ _ left)))

/-- The named edges required to connect every pair of terminals. -/
def namedSteinerEdges (full : Set E) (terminal : Set V) : Set E :=
  {e ∈ full | ∃ a ∈ terminal, ∃ b ∈ terminal,
    ¬NamedEdgeConnected source target (full \ {e}) a b}

/-- The Steiner edges lie in the full edge set. -/
theorem namedSteinerEdges_subset (full : Set E) (terminal : Set V) :
    namedSteinerEdges source target full terminal ⊆ full :=
  fun _ used => used.1

/-- The cut-selected edges connect all terminal pairs in one
component of the finite forest. This includes a singleton terminal. -/
theorem namedSteinerEdges_connect [Finite E] {full : Set E} {terminal : Set V}
    (forest : NamedEdgeForest source target full)
    (connected : ∀ a ∈ terminal, ∀ b ∈ terminal, NamedEdgeConnected source target full a b) :
    ∀ a ∈ terminal, ∀ b ∈ terminal,
      NamedEdgeConnected source target (namedSteinerEdges source target full terminal) a b := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let preserves (S : Finset E) := (↑S : Set E) ⊆ full ∧
    ∀ a ∈ terminal, ∀ b ∈ terminal, NamedEdgeConnected source target (↑S : Set E) a b
  have possible : ∃ n, ∃ S : Finset E, S.card = n ∧ preserves S := by
    let S := Finset.univ.filter (· ∈ full)
    have exactS : (↑S : Set E) = full := by ext e; simp [S]
    refine ⟨S.card,S,rfl,?_⟩
    change (↑S : Set E) ⊆ full ∧ _
    rw [exactS]
    exact ⟨Set.Subset.rfl,connected⟩
  obtain ⟨chosen,count,inForest,connects⟩ := Nat.find_spec possible
  have necessary : (↑chosen : Set E) ⊆ namedSteinerEdges source target full terminal := by
    intro e live
    refine ⟨inForest live,?_⟩
    by_contra! canAvoid
    have same : (↑(chosen.erase e) : Set E) = (↑chosen : Set E) \ {e} := by
      ext x
      simp [and_comm]
    have less : preserves (chosen.erase e) := by
      change (↑(chosen.erase e) : Set E) ⊆ full ∧ _
      rw [same]
      exact ⟨Set.sdiff_subset.trans inForest,fun a ha b hb =>
        namedEdgeConnected_delete_of_forest source target forest inForest live
          (connects a ha b hb) (canAvoid a ha b hb)⟩
    have least := Nat.find_min' possible ⟨chosen.erase e,rfl,less⟩
    rw [← count,Finset.card_erase_of_mem live] at least
    have positive : 0 < chosen.card := Finset.card_pos.mpr ⟨e,live⟩
    omega
  exact fun a ha b hb => namedEdgeConnected_mono source target necessary a b (connects a ha b hb)

/-- Either endpoint of a used edge joins a terminal using only
the selected Steiner edges. -/
theorem namedSteinerEdges_endpoints [Finite E] {full : Set E} {terminal : Set V}
    (forest : NamedEdgeForest source target full)
    (connected : ∀ a ∈ terminal, ∀ b ∈ terminal, NamedEdgeConnected source target full a b)
    {e : E} (live : e ∈ namedSteinerEdges source target full terminal) :
    ∃ a ∈ terminal, NamedEdgeConnected source target (namedSteinerEdges source target full terminal) a (source e) ∧
      NamedEdgeConnected source target (namedSteinerEdges source target full terminal) a (target e) := by
  let S := namedSteinerEdges source target full terminal
  have separation := live
  obtain ⟨_,a,ha,b,hb,separates⟩ := separation
  have reached := namedSteinerEdges_connect source target forest connected a ha b hb
  change NamedEdgeConnected source target S a b at reached
  have restored : insert e (S \ {e}) = S := by rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem live]
  rw [← restored,namedEdgeConnected_insert] at reached
  have lift := namedEdgeConnected_mono source target (Set.sdiff_subset : S \ {e} ⊆ S)
  have edge : NamedEdgeConnected source target S (source e) (target e) :=
    EqvGen.rel _ _ ⟨e,live,rfl,rfl⟩
  rcases reached with impossible | ⟨left,_⟩ | ⟨left,_⟩
  · exact (separates (namedEdgeConnected_mono source target
      (Set.sdiff_subset_sdiff_left (namedSteinerEdges_subset source target full terminal)) _ _ impossible)).elim
  · exact ⟨a,ha,lift _ _ left,EqvGen.trans _ _ _ (lift _ _ left) edge⟩
  · exact ⟨a,ha,EqvGen.trans _ _ _ (lift _ _ left) (EqvGen.symm _ _ edge),lift _ _ left⟩

end SymPlGH.Source
