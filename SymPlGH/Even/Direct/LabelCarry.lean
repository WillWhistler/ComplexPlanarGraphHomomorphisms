module

public import SymPlGH.Even.Direct.RegionStepComponents
public import SymPlGH.Even.Direct.StripLabels

/-!
# Carrying the label invariants along a chain of moves

See Section 14. A move carries the label invariants
(`ReplayTable.CarriesLabels`) when two things hold whenever they hold at its source: the labels of its target are
passage components, and its strips carry equal replays. A step in region form with the items of the per-writer template
carries them (`ReplayTable.CarriesLabels.of_items`). So does a step outside region form with its origins, joins and
starts (`ReplayTable.CarriesLabels.of_moves`). Carrying composes along a chain (`ReplayTable.CarriesLabels.trans`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A move carries the label invariants**: the labels are passage components and the strips carry equal replays
after the move whenever they do before it. -/
def CarriesLabels (s s' : MacroState) : Prop :=
  (LabelComponents T listOne tsrc s → LabelComponents T listOne tsrc s') ∧ (StripLabels T s → StripLabels T s')

variable {T listOne tsrc}

/-- Every state carries its labels to itself. -/
theorem CarriesLabels.refl (s : MacroState) : CarriesLabels T listOne tsrc s s := ⟨id, id⟩

/-- Carrying labels is transitive. -/
theorem CarriesLabels.trans {s₁ s₂ s₃ : MacroState} (h₁ : CarriesLabels T listOne tsrc s₁ s₂)
    (h₂ : CarriesLabels T listOne tsrc s₂ s₃) : CarriesLabels T listOne tsrc s₁ s₃ :=
  ⟨fun h => h₂.1 (h₁.1 h), fun h => h₂.2 (h₁.2 h)⟩

/-- **A step in region form with the items of the per-writer template carries the label invariants.** -/
theorem CarriesLabels.of_items {s s' : MacroState} {E : List WiringEvent} {more : WordProgram}
    {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)}
    (items : RegionStep s s' E more R R' I fresh ∧ LocalJoins T listOne tsrc s s' E R R' fresh ∧
      OriginsInDrawing T s s' E ∧ NewNodeStarts T listOne tsrc s s' ∧ (StripLabels T s → StripLabels T s')) :
    CarriesLabels T listOne tsrc s s' :=
  ⟨fun hlc => items.1.labelComponents T listOne tsrc hlc items.2.1 items.2.2.1 items.2.2.2.1, items.2.2.2.2⟩

/-- **A move outside region form with its origins, joins and starts carries the label invariants.** -/
theorem CarriesLabels.of_moves {s s' : MacroState} {E : List WiringEvent}
    (items : OriginsInDrawing T s s' E ∧ OriginJoins T listOne tsrc s s' E ∧ NewNodeStarts T listOne tsrc s s' ∧
      (StripLabels T s → StripLabels T s')) :
    CarriesLabels T listOne tsrc s s' :=
  ⟨fun hlc => labelComponentsAfterMove T listOne tsrc s s' E hlc items.1 items.2.1 items.2.2.1, items.2.2.2⟩

/-- Carrying passes to an equal target. -/
theorem CarriesLabels.of_eq {s s' s'' : MacroState} (h : CarriesLabels T listOne tsrc s s') (e : s' = s'') :
    CarriesLabels T listOne tsrc s s'' :=
  e ▸ h

end ReplayTable

end SymPlGH.Record.Direct
