module

public import SymPlGH.Paper.Witnesses.PinnedFormula
public import SymPlGH.Paper.Witnesses.PinnedInputs

/-!
# Pinned values as sums over pinned colourings

The value `Z_M(G; τ)` of a pinned plane input (`pinnedValue`) read in the
complex numbers is the sum over the colourings agreeing with the pins of the
product of the complex entries (`complex_pinnedValue`). For a consistent list
of pins it is the sum over the pinned colour types of the vertices
(`complex_pinnedValue_eq_pinTy`), and for an inconsistent list it is zero
(`pinnedValue_eq_zero_of_inconsistent`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

/-- The complex value of a pinned plane input. -/
theorem complex_pinnedValue {q : ℕ} (P : Presentation q) (input : PinnedFaceInput q) :
    P.field.complexEmbedding (pinnedValue P input) =
      ∑ σ : Fin input.graph.vertices → Fin q,
        if ∀ p ∈ input.pins, σ p.1 = p.2 then
          ∏ e : Fin input.graph.edges.length,
            P.field.complexEmbedding (P.interaction.table
              (σ ((codeGraph input.graph input.valid).src e))
              (σ ((codeGraph input.graph input.valid).dst e)))
        else 0 := by
  unfold pinnedValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp [map_prod]

/-- With pins giving two colours to one vertex the pinned value is zero. -/
theorem pinnedValue_eq_zero_of_inconsistent {q : ℕ} (P : Presentation q) (input : PinnedFaceInput q)
    (inconsistent : ¬ PinsConsistent input.pins) : pinnedValue P input = 0 := by
  classical
  unfold pinnedValue
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with h
  · refine absurd ?_ inconsistent
    intro p hp p' hp' he
    rw [← h p hp, ← h p' hp', he]
  · rfl

/-- For a consistent list of pins, the complex value of a pinned plane input
is the sum over the pinned colour types of its vertices. -/
theorem complex_pinnedValue_eq_pinTy {q : ℕ} (P : Presentation q) (input : PinnedFaceInput q)
    (consistent : PinsConsistent input.pins) :
    P.field.complexEmbedding (pinnedValue P input) =
      ∑ σ : (∀ v, PinTy (fun _ => Fin q) (pinOfList input.pins) v),
        ∏ e : Fin input.graph.edges.length,
          P.field.complexEmbedding (P.interaction.table
            (σ ((codeGraph input.graph input.valid).src e)).1
            (σ ((codeGraph input.graph input.valid).dst e)).1) := by
  classical
  rw [complex_pinnedValue]
  exact sum_agree_eq_sum_pinTy consistent _

end SymPlGH.Paper.Witnesses
