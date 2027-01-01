module

public import SymPlGH.Even.Direct.Strands
public import SymPlGH.Even.Direct.FreshBase
public import SymPlGH.Even.Direct.RecordInterface
public import SymPlGH.Even.Direct.PlaneNesting

/-!
# The replay state after a move that creates ribbons

Lemmas 14.23 and 14.34 (the forward
calculation). A move replaces the drawing and appends its events to the wiring record. Its created ribbons are the
ribbons of the new drawing that are not ribbons of the old drawing with the same word (`createdNames`). The strand
starts stay those of the entrance: a position of a later ribbon reads the start variable of its strand through the
replay of the record (Section 14). The island probes stay, and the nesting record is that of the components of the new
drawing (`MacroState.afterMove`, `Macro.nestingOf`). The record is well formed when the events are well formed and
named above the base (`afterMove_wiring`), and every name of the record stays named (`afterMove_recordNames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The replay state after a move** to the drawing `d'` with the events `events`: the strand starts and the island
probes stay, the nesting record is that of the components of `d'`. -/
def MacroState.afterMove (s : MacroState) (d' : Macro) (events : List WiringEvent) : MacroState :=
  (d',(s.wiring ++ events,(s.strands,(s.probes,d'.nestingOf))))

/-- A move keeps the strand starts (Lemma 14.34). -/
@[simp] theorem MacroState.afterMove_strands (s : MacroState) (d' : Macro) (events : List WiringEvent) :
    (s.afterMove d' events).strands = s.strands := rfl

/-- **The record after a move is well formed** (Section 14) when the events are well formed and every output is a
continuation onto itself or named at or above the base of the state before the move. -/
theorem afterMove_wiring (s : MacroState) (d' : Macro) (events : List WiringEvent) (old : WiringWellFormed s.wiring)
    (new : WiringWellFormed events) (above : ∀ ev ∈ events, ∀ out ∈ ev.outputs, ev.IsIdentity ∨ s.freshBase ≤ out.1) :
    WiringWellFormed (s.afterMove d' events).wiring :=
  wiringWellFormed_append_of_base s events old new above

/-- **The names of the record stay named after a move** (the entrance-name clause of the shape). -/
theorem afterMove_recordNames (s : MacroState) (d' : Macro) (events : List WiringEvent) (e : ℕ)
    (h : e ∈ recordNames s.wiring) : e ∈ recordNames (s.afterMove d' events).wiring := by
  simp only [MacroState.afterMove,MacroState.wiring,recordNames,List.flatMap_append,List.mem_append] at h ⊢
  exact Or.inl h

end SymPlGH.Record.Direct
