module

public import SymPlGH.Paper.Witnesses.FaceSurgeryPaths
public import SymPlGH.Paper.Witnesses.OrdinaryPinInput

/-!
# Two reductions on the pins

* `pinnedValue_eq_sum_addPin`: the pinned value is the sum over the colours `x` of the pinned
  values with one more pin `x` at the base vertex of the prescribed face, which has a corner on
  that face.
* `pinnedValue_pathInput`: with consistent pins, drawing the paths through the pin corners
  multiplies the pinned value by the entries of the new edges at the prescribed colours of their
  ends (Section 48: the product of the new edge entries is a known scalar since all visits
  are pinned).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators Classical

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q)

/-- The input with one more pin, of colour `x`, at the base vertex of the prescribed face. -/
def addPin (x : Fin q) : PinnedFaceInput q where
  graph := input.graph
  valid := input.valid
  rotation := input.rotation
  connected := input.connected
  genusZero := input.genusZero
  face := input.face
  pins := (input.baseVertex, x) :: input.pins
  cofacial p hp hm := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨input.face, rfl, rfl⟩
    · exact input.cofacial p hp hm

/-- **One more pin at the base vertex**: summing over its colour gives the pinned value. -/
theorem pinnedValue_eq_sum_addPin (P : Presentation q) :
    pinnedValue P input = ∑ x, pinnedValue P (input.addPin x) := by
  unfold pinnedValue
  change _ = ∑ x : Fin q, ∑ σ : Fin input.graph.vertices → Fin q,
    (if ∀ p ∈ (input.baseVertex, x) :: input.pins, σ p.1 = p.2 then
      ∏ e : Fin input.graph.edges.length, P.interaction.table
          (σ ((codeGraph input.graph input.valid).src e))
        (σ ((codeGraph input.graph input.valid).dst e)) else 0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  symm
  rw [Finset.sum_eq_single (σ input.baseVertex)]
  · simp only [List.mem_cons, forall_eq_or_imp, true_and]
  · intro x _ hx
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ite_eq_right_iff.mpr fun h => absurd h.1.symm hx
  · simp

/-- The colour prescribed at a vertex, or the default colour. -/
def pinColour [Inhabited (Fin q)] (v : Fin input.graph.vertices) : Fin q :=
  (input.pinOf v).getD default

variable (marked : Fin input.graph.vertices → Bool)

/-- The new edges of the paths. -/
abbrev newEdges : List (ℕ × ℕ) :=
  (input.chordList marked).map fun j => ((input.pinAt j).val, (input.pinAt (j + 1)).val)

theorem pinAt_pinned (j : ℕ) (hj : j < input.sortedPins.length) :
    ∃ y, input.pinOf (input.pinAt j) = some y := by
  obtain ⟨y, hy⟩ := (input.mem_pinnedVertices _).mp (input.pinAt_mem hj)
  cases h : input.pinOf (input.pinAt j) with
  | none => exact ((input.pinOf_eq_none _).mp h _ hy rfl).elim
  | some y' => exact ⟨y', rfl⟩

theorem readColour_pinAt [Inhabited (Fin q)] (σ : Fin input.graph.vertices → Fin q)
    (hσ : ∀ v y, input.pinOf v = some y → σ v = y) {j : ℕ} (hj : j < input.sortedPins.length) :
    readColour σ (input.pinAt j).val = input.pinColour (input.pinAt j) := by
  obtain ⟨y, hy⟩ := input.pinAt_pinned j hj
  simp only [readColour, (input.pinAt j).isLt, dite_true, Fin.eta, pinColour, hy, Option.getD_some]
  exact hσ _ _ hy

theorem readColour_pinColour [Inhabited (Fin q)] (j : ℕ) :
    readColour input.pinColour (input.pinAt j).val = input.pinColour (input.pinAt j) := by
  simp [readColour]

/-- **Drawing the paths** multiplies the pinned value by the entries of the new edges at the
prescribed colours. -/
theorem pinnedValue_pathInput [Inhabited (Fin q)] (P : Presentation q) (hc : input.Consistent) :
    pinnedValue P (input.pathInput marked) =
      edgeListProd (Matrix.of P.interaction.table) input.pinColour (input.newEdges marked) *
        pinnedValue P input := by
  rw [pinnedValue_eq_weightedValue P (input.pathInput marked) hc,
      pinnedValue_eq_weightedValue P input hc,
    weightedValue_toGraph, weightedValue_toGraph, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (σ : Fin input.graph.vertices → Fin q) _ => ?_
  change (∏ v, pinWeight input.pinOf v (σ v)) *
      edgeListProd (Matrix.of P.interaction.table) σ (input.graph.edges ++ input.newEdges marked) =
          _
  unfold edgeListProd
  rw [List.map_append, List.prod_append]
  by_cases hσ : ∀ v y, input.pinOf v = some y → σ v = y
  · have hnew : ((input.newEdges marked).map fun e => (Matrix.of P.interaction.table)
        (readColour σ e.1) (readColour σ e.2)) = ((input.newEdges marked).map fun e =>
          (Matrix.of P.interaction.table) (readColour input.pinColour e.1)
              (readColour input.pinColour e.2)) := by
      simp only [newEdges, List.map_map]
      apply List.map_congr_left
      intro j hj
      have hj' := (input.mem_chordList marked j).mp hj
      simp only [Function.comp_apply]
      rw [input.readColour_pinAt σ hσ (by omega), input.readColour_pinAt σ hσ hj'.1,
        input.readColour_pinColour, input.readColour_pinColour]
    rw [hnew]
    ring
  · push Not at hσ
    obtain ⟨v, y, hv, hne⟩ := hσ
    have hz : ∏ v, pinWeight (K := P.field.K) input.pinOf v (σ v) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [pinWeight, hv, hne])
    rw [hz]
    ring

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
