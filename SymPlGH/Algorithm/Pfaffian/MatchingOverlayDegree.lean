module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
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
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Pairwise.List
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.Relation
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Principal
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

@[expose] public section

attribute [local simp] Function.swap

/-!
# Endpoint count in a connected overlay of two matchings

Keep edge labels when counting degree, including parallel edges and
an edge used in both matchings. The simple graph with the same
adjacencies is used only for connectivity and its spanning-tree bound.
-/

namespace SymPlGH.Algorithm.Pfaffian

open scoped BigOperators

variable {V E : Type*}

/-- Adjacency induced by the selected undirected edge occurrences. -/
def matchingOverlayShadow (source target : E → V) (selected : Finset E)
    (distinct : ∀ edge ∈ selected, source edge ≠ target edge) : SimpleGraph V where
  Adj a b := ∃ edge ∈ selected,
    (source edge = a ∧ target edge = b) ∨ (source edge = b ∧ target edge = a)
  symm := by
    constructor
    rintro a b ⟨edge, member, ends⟩
    exact ⟨edge, member, ends.symm⟩
  loopless := by
    constructor
    rintro vertex ⟨edge, member, ends | ends⟩ <;> exact distinct edge member (ends.1.trans ends.2.symm)

def matchingOverlayDegree [DecidableEq V] (source target : E → V)
    (selected : Finset E) (vertex : V) : ℕ :=
  (selected.filter fun edge => source edge = vertex ∨ target edge = vertex).card

theorem matchingOverlayDegree_sum [Fintype V] [DecidableEq V]
    (source target : E → V) (selected : Finset E)
    (distinct : ∀ edge ∈ selected, source edge ≠ target edge) :
    (∑ vertex, matchingOverlayDegree source target selected vertex) = 2 * selected.card := by
  have indicator (edge : E) (member : edge ∈ selected) (vertex : V) :
      (if source edge = vertex ∨ target edge = vertex then (1 : ℕ) else 0) =
        (if source edge = vertex then 1 else 0) + (if target edge = vertex then 1 else 0) := by
    by_cases hs : source edge = vertex <;> by_cases ht : target edge = vertex
    · exact False.elim (distinct edge member (hs.trans ht.symm))
    all_goals simp [hs, ht]
  have expand (vertex : V) : matchingOverlayDegree source target selected vertex =
      ∑ edge ∈ selected, (if source edge = vertex ∨ target edge = vertex then (1 : ℕ) else 0) :=
    (Finset.sum_boole (fun edge => source edge = vertex ∨ target edge = vertex) selected).symm
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ edge ∈ selected, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro edge member
      simp_rw [indicator edge member]
      rw [Finset.sum_add_distrib]
      simp [eq_comm]
    _ = _ := by simp [Nat.mul_comm]

private theorem matchingOverlayShadow_edgeCount_le [Fintype V]
    (source target : E → V) (selected : Finset E)
    (distinct : ∀ edge ∈ selected, source edge ≠ target edge) :
    Nat.card (matchingOverlayShadow source target selected distinct).edgeSet ≤ selected.card := by
  classical
  let G := matchingOverlayShadow source target selected distinct
  let pair : E → Sym2 V := fun edge => s(source edge, target edge)
  have subset : G.edgeFinset ⊆ selected.image pair := by
    intro edge member
    induction edge using Sym2.ind with
    | mk a b =>
        have adj : G.Adj a b := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp member)
        obtain ⟨row, picked, endpoints | endpoints⟩ := adj
        · exact Finset.mem_image.mpr ⟨row, picked, by simp [pair, endpoints.1, endpoints.2]⟩
        · exact Finset.mem_image.mpr ⟨row, picked, by
            simp only [pair, endpoints.1, endpoints.2, Sym2.eq_swap]⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact (Finset.card_le_card subset).trans Finset.card_image_le

/-- A connected labelled graph whose degrees are one or two has
either two degree-one endpoints or none. -/
theorem matchingOverlay_degreeOne_card [Fintype V] [DecidableEq V]
    (source target : E → V) (selected : Finset E)
    (distinct : ∀ edge ∈ selected, source edge ≠ target edge)
    (connected : (matchingOverlayShadow source target selected distinct).Connected)
    (degrees : ∀ vertex, matchingOverlayDegree source target selected vertex = 1 ∨
      matchingOverlayDegree source target selected vertex = 2) :
    let endpoints := Finset.univ.filter fun vertex => matchingOverlayDegree source target selected vertex = 1
    endpoints.card = 0 ∨ endpoints.card = 2 := by
  let endpoints := Finset.univ.filter fun vertex => matchingOverlayDegree source target selected vertex = 1
  change endpoints.card = 0 ∨ endpoints.card = 2
  have spanning := connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at spanning
  have edges := matchingOverlayShadow_edgeCount_le source target selected distinct
  have degreeSum := matchingOverlayDegree_sum source target selected distinct
  have counts : (∑ vertex, (matchingOverlayDegree source target selected vertex +
        (if matchingOverlayDegree source target selected vertex = 1 then 1 else 0))) =
      ∑ _ : V, (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro vertex _
    rcases degrees vertex with h | h <;> simp [h]
  rw [Finset.sum_add_distrib, degreeSum, Finset.sum_boole] at counts
  have total : (∑ _ : V, (2 : ℕ)) = 2 * Fintype.card V := by simp [Nat.mul_comm]
  rw [total] at counts
  change 2 * selected.card + endpoints.card = 2 * Fintype.card V at counts
  have gap : Fintype.card V = selected.card ∨ Fintype.card V = selected.card + 1 := by omega
  rcases gap with gap | gap
  · left
    omega
  · right
    omega

end SymPlGH.Algorithm.Pfaffian
