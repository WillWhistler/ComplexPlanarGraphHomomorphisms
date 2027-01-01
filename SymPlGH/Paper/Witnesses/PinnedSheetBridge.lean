module

public import SymPlGH.Paper.Witnesses.PinnedOrdinary
public import SymPlGH.Paper.Witnesses.PinnedBridge

/-!
# The pinned zero sheet as a pinned value

The zero sheet of an ordinary presentation of the lift is a presentation
(`ordinaryZeroSheet`) on the colours of word zero. Its pinned value on an
input whose pins are recoloured into those colours is the sum over the
colourings of word zero agreeing with the pins, the form in which the zero
sheet appears in `pinned_ordinary_formula_of_transport`
(`complex_pinnedValue_zeroSheet`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula
open scoped BigOperators

/-! ### The pinned zero sheet -/

/-- A pinned plane input with its pins recoloured by `f`. -/
def PinnedFaceInput.mapPins {q m : ℕ} (input : PinnedFaceInput q) (f : Fin q → Fin m) :
    PinnedFaceInput m where
  graph := input.graph
  valid := input.valid
  rotation := input.rotation
  connected := input.connected
  genusZero := input.genusZero
  face := input.face
  pins := input.pins.map fun p => (p.1, f p.2)
  cofacial := fun p hp hE => by
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    exact input.cofacial p₀ hp₀ hE

/-- **The pinned zero sheet in ordinary mode.** For a consistent list of pins
and a map `p` into the colours of word zero of the lift, the complex value of
the zero sheet on the input with the pins recoloured by `p` is the sum over
the colourings by colours of word zero agreeing with the pins `p x_v`. -/
theorem complex_pinnedValue_zeroSheet {q q' : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P))) (ordinary : G.IsOrdinary)
    (p : Fin q' → {y : Fin (EdgeProblem.ordinary P).rows // G.leftWord y = fun _ => false})
    (input : PinnedFaceInput q') (consistent : PinsConsistent input.pins) :
    let rows : Fin (EdgeProblem.zeroRowCount (S := .ordinary P) G) ≃
        {y : Fin (EdgeProblem.ordinary P).rows // G.leftWord y = fun _ => false} :=
      Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := .ordinary P) G i,
          EdgeProblem.zeroRow_word (S := .ordinary P) G i⟩)
        ⟨fun i j h => EdgeProblem.zeroRow_injective (S := .ordinary P) G (congrArg Subtype.val h),
          fun x => by
            obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := .ordinary P) G x.1 x.2
            exact ⟨i, Subtype.ext hi⟩⟩
    (ordinaryZeroSheet P G).field.complexEmbedding
        (pinnedValue (ordinaryZeroSheet P G) (input.mapPins fun x => rows.symm (p x))) =
      ∑ σ : Fin input.graph.vertices →
          {y : Fin (EdgeProblem.ordinary P).rows // G.leftWord y = fun _ => false},
        if ∀ v x, pinOfList input.pins v = some x → σ v = p x then
          ∏ ε, G.scale * G.leftPhase (σ ((codeGraph input.graph input.valid).src ε)).1 *
            G.leftPhase (σ ((codeGraph input.graph input.valid).dst ε)).1 *
            G.core (G.leftCore (σ ((codeGraph input.graph input.valid).src ε)).1)
              (G.leftCore (σ ((codeGraph input.graph input.valid).dst ε)).1)
        else 0 := by
  intro rows
  obtain ⟨hc, hw, hp, -⟩ := ordinary
  rw [complex_pinnedValue]
  refine Fintype.sum_equiv ((Equiv.refl (Fin input.graph.vertices)).arrowCongr rows) _ _ fun σ => ?_
  have hcond : (∀ p' ∈ (input.mapPins fun x => rows.symm (p x)).pins, σ p'.1 = p'.2) ↔
      ∀ v x, pinOfList input.pins v = some x → rows (σ v) = p x := by
    rw [← agrees_map_iff_pinOfList consistent p (fun v => rows (σ v))]
    show (∀ p' ∈ input.pins.map (fun p₀ => (p₀.1, rows.symm (p p₀.2))), σ p'.1 = p'.2) ↔ _
    rw [List.forall_mem_map]
    exact forall₂_congr fun p₀ _ => Equiv.eq_symm_apply rows
  split_ifs with h₁ h₂ h₂
  · refine Finset.prod_congr rfl fun ε _ => ?_
    have e := G.entry (rows (σ ((codeGraph input.graph input.valid).src ε))).1
      (rows (σ ((codeGraph input.graph input.valid).dst ε))).1
    change P.field.complexEmbedding (P.interaction.table _ _) = _ at e
    refine e.trans ?_
    rw [hc, hp, hw, (rows (σ ((codeGraph input.graph input.valid).src ε))).2,
      (rows (σ ((codeGraph input.graph input.valid).dst ε))).2, wordFactor_self, mul_one]
    rfl
  · exact absurd (hcond.mp h₁) h₂
  · exact absurd (hcond.mpr h₂) h₁
  · rfl

end SymPlGH.Paper.Witnesses
