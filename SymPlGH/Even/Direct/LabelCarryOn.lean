module

public import SymPlGH.Even.Direct.RetireLabels
public import SymPlGH.Even.Direct.OwnerCarry

/-!
# Carrying the labels on states whose strips carry equal replays

See Section 14. A merge that identifies ribbons of old
letters keeps the label of a node start read at a merged ribbon only when the strip joining the two ribbons gives them
one replay, so it carries the label components only on states whose strips carry equal replays (`CarriesLabelsOn`).
Carrying the labels gives this (`CarriesLabels.on`); it composes (`CarriesLabelsOn.trans`), carries the owner labels
along a chain (`CarriesOwners.trans_on`), and with the owner labels carries the label invariants of a state
(`RouteLabels.of_carriesOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A move carries the label invariants on states whose strips carry equal replays**: when the strips carry equal
replays before the move, the labels are passage components after it whenever they are before it, and the strips carry
equal replays after it. -/
def CarriesLabelsOn (s s' : MacroState) : Prop :=
  StripLabels T s → (LabelComponents T listOne tsrc s → LabelComponents T listOne tsrc s') ∧ StripLabels T s'

variable {T listOne tsrc}

/-- A move that carries the label invariants carries them on states whose strips carry equal replays. -/
theorem CarriesLabels.on {s s' : MacroState} (h : CarriesLabels T listOne tsrc s s') :
    CarriesLabelsOn T listOne tsrc s s' :=
  fun I3 => ⟨h.1, h.2 I3⟩

/-- Carrying labels on states is transitive. -/
theorem CarriesLabelsOn.trans {s₁ s₂ s₃ : MacroState} (h₁ : CarriesLabelsOn T listOne tsrc s₁ s₂)
    (h₂ : CarriesLabelsOn T listOne tsrc s₂ s₃) : CarriesLabelsOn T listOne tsrc s₁ s₃ :=
  fun I3 => ⟨fun I2 => (h₂ (h₁ I3).2).1 ((h₁ I3).1 I2), (h₂ (h₁ I3).2).2⟩

/-- Carrying on states whose strips carry equal replays passes to an equal target. -/
theorem CarriesLabelsOn.of_eq {s s' s'' : MacroState} (h : CarriesLabelsOn T listOne tsrc s s') (e : s' = s'') :
    CarriesLabelsOn T listOne tsrc s s'' :=
  e ▸ h

/-- **Carrying the owner labels composes along a chain that carries the label invariants on states whose strips carry
equal replays**, which keeps the strip labels at the middle state. -/
theorem CarriesOwners.trans_on {s₁ s₂ s₃ : MacroState} (c : CarriesLabelsOn T listOne tsrc s₁ s₂)
    (h₁ : CarriesOwners T listOne tsrc s₁ s₂) (h₂ : CarriesOwners T listOne tsrc s₂ s₃) :
    CarriesOwners T listOne tsrc s₁ s₃ :=
  fun I3 hs => h₂ (c I3).2 (h₁ I3 hs)

/-- **A step carrying the label components on states whose strips carry equal replays, the strip labels and the owner
labels carries the label invariants of a state** (for Lemma 14.13). -/
theorem RouteLabels.of_carriesOn {s s' : MacroState} (cl : CarriesLabelsOn T listOne tsrc s s')
    (co : CarriesOwners T listOne tsrc s s') (hs : T.RouteLabels listOne tsrc s) : T.RouteLabels listOne tsrc s' :=
  ⟨co hs.2.2 hs.1, (cl hs.2.2).1 hs.2.1, (cl hs.2.2).2⟩

end ReplayTable

end SymPlGH.Record.Direct
