module

public import SymPlGH.Even.Direct.Leaf.LeafSteps
public import SymPlGH.Even.Direct.Leaf.LeafHistory
public import SymPlGH.Even.Direct.MoveCreated
public import SymPlGH.Even.Direct.GatherStepLabels

/-!
# Runs of steps that carry the leaf-labelled replay, and the history of the leaves after a move

See Section 14. A run of steps from a
drawing `m` to a drawing `m'` with events `E` carries the leaf-labelled replay (`LeafRun`) when labelled words that
reproduce the leaf-labelled ribbons of old letters of `m`, and carry prescribed labelled words `B` on the names `A`,
reproduce those of `m'` after the events, carrying `B` on the names `A'`; the names are often those of the steps of a
sweep from a step on (`SweepFrom`). Runs compose (`LeafRun.trans`). A move whose
run starts from the drawing of a state with nothing prescribed above its base, and whose program extends that of the
state, keeps the history of the leaves (`MacroState.LeafHistory.afterMove`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A run carries the leaf-labelled replay** from `m` to `m'` with the events `E`: labelled words reproducing the
leaf-labelled ribbons of old letters of `m` and carrying `B` on the names `A` reproduce those of `m'` after `E`, and
carry `B` on the names `A'`. -/
def LeafRun (oldLetters : List ℕ) (A A' : ℕ → Prop) (B : ℕ → LabelledWord) (m m' : Macro) (E : List WiringEvent) :
    Prop :=
  ∀ L : ℕ → LabelledWord, LeafReplaysOn oldLetters m L → (∀ x, A x → L x = B x) →
    LeafReplaysOn oldLetters m' (replayRecord L E) ∧ ∀ x, A' x → replayRecord L E x = B x

/-- **The names of the steps from `k` on** of the sweep with base `b`. -/
abbrev SweepFrom := @SymPlGH.Record.Direct.BornFrom

/-- Being swept from a step is antitone in the step. -/
theorem sweepFrom_mono {b k k' : ℕ} (h : k ≤ k') {x : ℕ} (hx : SweepFrom b k' x) : SweepFrom b k x := by
  obtain ⟨k₁, j, hk, rfl⟩ := hx
  exact ⟨k₁, j, by omega, rfl⟩

namespace LeafRun

variable {oldLetters : List ℕ} {B : ℕ → LabelledWord}

/-- The empty run. -/
theorem refl (A : ℕ → Prop) (B : ℕ → LabelledWord) (m : Macro) : LeafRun oldLetters A A B m m [] :=
  fun _ rep hA => ⟨rep, hA⟩

/-- **Runs compose.** -/
theorem trans {A A' A'' : ℕ → Prop} {m m' m'' : Macro} {E E' : List WiringEvent}
    (h : LeafRun oldLetters A A' B m m' E) (h' : LeafRun oldLetters A' A'' B m' m'' E') :
    LeafRun oldLetters A A'' B m m'' (E ++ E') := fun L rep hA => by
  obtain ⟨r₁, e₁⟩ := h L rep hA
  obtain ⟨r₂, e₂⟩ := h' _ r₁ e₁
  rw [replayRecord_append]
  exact ⟨r₂, e₂⟩

/-- A run with fewer names prescribed before and more after. -/
theorem weaken {A A' C C' : ℕ → Prop} {m m' : Macro} {E : List WiringEvent} (h : LeafRun oldLetters A A' B m m' E)
    (hC : ∀ x, A x → C x) (hC' : ∀ x, C' x → A' x) : LeafRun oldLetters C C' B m m' E := fun L rep hL => by
  obtain ⟨r, e⟩ := h L rep fun x hx => hL x (hC x hx)
  exact ⟨r, fun x hx => e x (hC' x hx)⟩

/-- A run along an equality of the drawing after it. -/
theorem congr {A A' : ℕ → Prop} {m m' m'' : Macro} {E : List WiringEvent} (h : LeafRun oldLetters A A' B m m' E)
    (e : m' = m'') : LeafRun oldLetters A A' B m m'' E := e ▸ h

/-- A run along an equality of its events. -/
theorem congrE {A A' : ℕ → Prop} {m m' : Macro} {E E' : List WiringEvent} (h : LeafRun oldLetters A A' B m m' E)
    (e : E = E') : LeafRun oldLetters A A' B m m' E' := e ▸ h

/-- **A step without events** whose drawing keeps the leaf-labelled replay of any labelled words is a run. -/
theorem of_keep {A : ℕ → Prop} {m m' : Macro}
    (keep : ∀ L : ℕ → LabelledWord, LeafReplaysOn oldLetters m L → LeafReplaysOn oldLetters m' L) :
    LeafRun oldLetters A A B m m' [] := fun L rep hA => ⟨keep L rep, hA⟩

/-- **The extension of the word program** is a run. -/
theorem extendWords {A : ℕ → Prop} {m : Macro} (h : NamesOK m) (more : WordProgram) :
    LeafRun oldLetters A A B m (m.extendWords more) [] :=
  of_keep fun _ rep => rep.extendWords h more

end LeafRun

/-- **A move keeps the history of the leaves** (for Lemma 14.13) when its run starts from the drawing of the state,
with the empty labelled word prescribed on the names above the base, and its program extends that of the state. -/
theorem MacroState.LeafHistory.afterMove {oldLetters : List ℕ} {s : MacroState} (h : s.LeafHistory oldLetters)
    (below : ∀ st ∈ s.strands, st.1 < s.freshBase) {d' : Macro} {E : List WiringEvent} {A' : ℕ → Prop}
    (run : LeafRun oldLetters (fun x => s.freshBase ≤ x) A' (fun _ => []) s.1 d' E)
    (ext : ∃ more, d'.1 = s.1.1 ++ more) :
    (s.afterMove d' E).LeafHistory oldLetters := by
  obtain ⟨L₀, starts, fw, hist, fresh⟩ := h.fresh below
  refine ⟨L₀, starts.of_strands (MacroState.afterMove_strands s d' E), fw.of_prefix ext, ?_⟩
  have r := (run _ hist fresh).1
  show LeafReplaysOn oldLetters d' (replayRecord L₀ (s.wiring ++ E))
  rw [replayRecord_append]
  exact r

end SymPlGH.Record.Direct
