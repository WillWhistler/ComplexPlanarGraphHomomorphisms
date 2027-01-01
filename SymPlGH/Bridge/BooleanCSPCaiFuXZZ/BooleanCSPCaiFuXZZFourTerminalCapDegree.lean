module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3CapPaperRows

/-!
# Incidence degrees of the literal XZZ two-terminal cap

The four corners of an uncapped main part have degree two. Each gains
one spoke to a cubic hub. The two new exposed terminals have degree
one, so identifying either with an endpoint of a replaced host edge
preserves the host's degree three.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

noncomputable section

private theorem xzzCapDegree_eq_sum {W E : Type*}
    [Fintype E] [DecidableEq W]
    (graph : MultiGraph W E) (vertex : W) :
    graph.degree vertex =
      ∑ edge : E,
        ((if graph.src edge = vertex then (1 : ℕ) else 0) +
          (if graph.dst edge = vertex then (1 : ℕ) else 0)) := by
  classical
  rw [MultiGraph.degree, Finset.card_filter, Finset.card_filter]
  simp only [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro edge _
    by_cases h : graph.src edge = vertex <;> simp [h]
  · apply Finset.sum_congr rfl
    intro edge _
    by_cases h : graph.dst edge = vertex <;> simp [h]

/-- Each terminal of the capped block has degree one. -/
theorem xzzFourCap_degree_terminal {I F : Type*} [Fintype F]
    (block : XZZFourBlock I F) (side : Bool) :
    (xzzFourCap block).degree (.inl side) = 1 := by
  classical
  rw [xzzCapDegree_eq_sum]
  cases side <;> simp [xzzFourCap, Fintype.sum_sum_type]

/-- Each corner of the capped block has one more edge than in the block. -/
theorem xzzFourCap_degree_corner {I F : Type*} [Fintype F]
    (block : XZZFourBlock I F) (pair : Bool × Fin 2) :
    (xzzFourCap block).degree (.inr (.inl (.inl pair))) =
      block.degree (.inl pair) + 1 := by
  classical
  rw [xzzCapDegree_eq_sum, xzzCapDegree_eq_sum]
  rcases pair with ⟨side, port⟩
  cases side <;> fin_cases port <;>
    simp [xzzFourCap, Fintype.sum_sum_type]

/-- The internal vertices keep their degrees in the capped block. -/
theorem xzzFourCap_degree_oldInternal {I F : Type*} [Fintype F]
    (block : XZZFourBlock I F) (index : I) :
    (xzzFourCap block).degree (.inr (.inl (.inr index))) =
      block.degree (.inr index) := by
  classical
  rw [xzzCapDegree_eq_sum, xzzCapDegree_eq_sum]
  simp [xzzFourCap, Fintype.sum_sum_type]

/-- Each hub of the capped block has degree three. -/
theorem xzzFourCap_degree_hub {I F : Type*} [Fintype F]
    (block : XZZFourBlock I F) (side : Bool) :
    (xzzFourCap block).degree (.inr (.inr side)) = 3 := by
  classical
  rw [xzzCapDegree_eq_sum]
  cases side <;> simp [xzzFourCap, Fintype.sum_sum_type] <;>
    decide +kernel

/-- The terminals have degree one and every internal vertex has degree three. -/
def XZZTwoTerminalCubicProfile {I F : Type*} [Fintype F]
    (block : MultiGraph (Bool ⊕ I) F) : Prop :=
  (∀ side : Bool, block.degree (.inl side) = 1) ∧
  (∀ index : I, block.degree (.inr index) = 3)

/-- The capped block has the two-terminal cubic degree profile. -/
theorem xzzFourCap_cubic_of_partDegree {I F : Type*} [Fintype F]
    (block : XZZFourBlock I F)
    (hdegree : XZZFourPartDegreeProfile block) :
    XZZTwoTerminalCubicProfile (xzzFourCap block) := by
  rcases hdegree with ⟨hleft, hright, hinternal⟩
  constructor
  · exact xzzFourCap_degree_terminal block
  · intro index
    cases index with
    | inl old =>
        cases old with
        | inl pair =>
            rcases pair with ⟨side, port⟩
            rw [xzzFourCap_degree_corner]
            cases side
            · rw [hleft port]
            · rw [hright port]
        | inr i =>
            rw [xzzFourCap_degree_oldInternal, hinternal i]
    | inr side => exact xzzFourCap_degree_hub block side

/-- Every actual capped `B_s` has two degree-one replacement ports and
all other vertices cubic, for every number of Fig. 3 devices. -/
theorem xzzFig3CappedPart_degree (n : ℕ) :
    XZZTwoTerminalCubicProfile
      (xzzFourCap
        (xzzFourIteratedGraph
          (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
          (xzzFourSwapDevice xzzFig3Device) n)) :=
  xzzFourCap_cubic_of_partDegree _ (xzzFig3Part_degree n)

end

end SymPlGH.Bridge
