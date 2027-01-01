module

public import SymPlGH.Even.Direct.State

/-!
# New ribbon names above everything ever named

Lemma 14.23 (Lemma 14.23, the
history of the wiring). A writer names its new ribbons from a base above every ribbon of the drawing and every
ribbon named by the wiring record, in the residue class `2 (mod 3)` (the leg and host names of darts are `3o`
and `3o + 1`, `LiveMap.legName`, `LiveMap.hostName`). Since every move appends its events to the record, the
base never decreases along the replay, and the new names of a move are fresh against the drawing and against
the record.

* `MacroState.nameBound`, `MacroState.freshBase`: the largest name of the drawing and of the record, and the
  base above it.
* `MacroState.drawingName_lt_freshBase`, `MacroState.recordName_lt_freshBase`, `MacroState.freshBase_mod`.
* `wiringWellFormed_append`, `wiringWellFormed_append_of_base`: appending the events of a writer keeps the
  record well formed when the outputs of the new cuts, joins and subdivisions are fresh.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The ribbon names of the intervals of a wiring record. -/
def recordNames (record : List WiringEvent) : List ℕ := record.flatMap fun ev => ev.2.map (·.1)

/-- The largest ribbon name of the drawing and of the wiring record of a state (`0` if there is none). -/
def MacroState.nameBound (m : MacroState) : ℕ := (m.1.2.1.map Prod.fst ++ recordNames m.wiring).foldr max 0

/-- The first new name of a state: above every name of its drawing and of its record, `2 (mod 3)`. -/
def MacroState.freshBase (m : MacroState) : ℕ := 3 * (m.nameBound + 1) + 2

/-- Every member of a list of naturals is at most its maximum. -/
theorem mem_le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- Every drawing name is below the fresh base. -/
theorem MacroState.drawingName_lt_freshBase (m : MacroState) {e : ℕ} (h : e ∈ m.1.2.1.map Prod.fst) :
    e < m.freshBase := by
  have := mem_le_foldr_max (List.mem_append_left (recordNames m.wiring) h)
  unfold freshBase nameBound
  omega

/-- Every name written in the wiring record is below the fresh base. -/
theorem MacroState.recordName_lt_freshBase (m : MacroState) {ev : WiringEvent} (hev : ev ∈ m.wiring)
    {iv : WiringInterval} (hiv : iv ∈ ev.2) : iv.1 < m.freshBase := by
  have mem : iv.1 ∈ recordNames m.wiring := List.mem_flatMap.mpr ⟨ev,hev,List.mem_map_of_mem hiv⟩
  have := mem_le_foldr_max (List.mem_append_right (m.1.2.1.map Prod.fst) mem)
  unfold freshBase nameBound
  omega

/-- The fresh base is two modulo three. -/
theorem MacroState.freshBase_mod (m : MacroState) : m.freshBase % 3 = 2 := by
  unfold freshBase; omega

/-- **Appending events keeps the record well formed** (Section 14): the events are well formed among
themselves; no output of a new cut, join or subdivision is named by an event of the old record; and a new
event writing a ribbon read by an event of the old record is a continuation onto itself. -/
theorem wiringWellFormed_append (record events : List WiringEvent) (old : WiringWellFormed record)
    (new : WiringWellFormed events)
    (fresh : ∀ ev ∈ events, ev.CreatesRibbons → ∀ out ∈ ev.outputs, ∀ ev' ∈ record, ∀ iv ∈ ev'.2, iv.1 ≠ out.1)
    (kept : ∀ ev ∈ events, ∀ out ∈ ev.outputs, ∀ ev' ∈ record, ∀ iv ∈ ev'.inputs, iv.1 = out.1 → ev.IsIdentity) :
    WiringWellFormed (record ++ events) := by
  refine ⟨fun ev hev => ?_,fun i j hi hj creates out hout iv hiv => ?_,fun i j hi hj out hout iv hiv e => ?_⟩
  · rcases List.mem_append.mp hev with h | h
    · exact old.1 ev h
    · exact new.1 ev h
  · by_cases hir : i < record.length
    · have ej : (record ++ events)[j]'(by omega) = record[j]'(by omega) := List.getElem_append_left (by omega)
      have ei : (record ++ events)[i] = record[i] := List.getElem_append_left hir
      rw [ei] at creates hout
      rw [ej] at hiv
      exact old.2.1 i j hir hj creates out hout iv hiv
    · have ilen : i - record.length < events.length := by simp at hi; omega
      have ei : (record ++ events)[i] = events[i - record.length] := List.getElem_append_right (by omega)
      rw [ei] at creates hout
      by_cases hjr : j < record.length
      · have ej : (record ++ events)[j]'(by omega) = record[j]'hjr := List.getElem_append_left hjr
        rw [ej] at hiv
        exact fresh _ (List.getElem_mem ilen) creates out hout _ (List.getElem_mem hjr) iv hiv
      · have ej : (record ++ events)[j]'(by omega) = events[j - record.length]'(by simp at hi; omega) :=
          List.getElem_append_right (by omega)
        rw [ej] at hiv
        exact new.2.1 (i - record.length) (j - record.length) ilen (by omega) creates out hout iv hiv
  · by_cases hir : i < record.length
    · have ej : (record ++ events)[j]'(by omega) = record[j]'(by omega) := List.getElem_append_left (by omega)
      have ei : (record ++ events)[i] = record[i] := List.getElem_append_left hir
      rw [ei] at hout ⊢
      rw [ej] at hiv
      exact old.2.2 i j hir hj out hout iv hiv e
    · have ilen : i - record.length < events.length := by simp at hi; omega
      have ei : (record ++ events)[i] = events[i - record.length] := List.getElem_append_right (by omega)
      rw [ei] at hout ⊢
      by_cases hjr : j < record.length
      · have ej : (record ++ events)[j]'(by omega) = record[j]'hjr := List.getElem_append_left hjr
        rw [ej] at hiv
        exact kept _ (List.getElem_mem ilen) out hout _ (List.getElem_mem hjr) iv hiv e
      · have ej : (record ++ events)[j]'(by omega) = events[j - record.length]'(by simp at hi; omega) :=
          List.getElem_append_right (by omega)
        rw [ej] at hiv
        exact new.2.2 (i - record.length) (j - record.length) ilen (by omega) out hout iv hiv e

/-- An input interval of an event is an interval of the event. -/
theorem WiringEvent.mem_of_mem_inputs {ev : WiringEvent} {iv : WiringInterval} (h : iv ∈ ev.inputs) : iv ∈ ev.2 :=
  List.mem_of_mem_take h

/-- **New events named above the base keep the record well formed**: the form used by the next-state
theorems of the moves. The events of a writer are well formed among themselves, and every output of a new
event is named at or above the base of the state before the move, unless the event is a continuation of an
interval onto itself. -/
theorem wiringWellFormed_append_of_base (m : MacroState) (events : List WiringEvent)
    (old : WiringWellFormed m.wiring) (new : WiringWellFormed events)
    (above : ∀ ev ∈ events, ∀ out ∈ ev.outputs, ev.IsIdentity ∨ m.freshBase ≤ out.1) :
    WiringWellFormed (m.wiring ++ events) := by
  refine wiringWellFormed_append _ _ old new (fun ev hev creates out hout ev' hev' iv hiv e => ?_)
    (fun ev hev out hout ev' hev' iv hiv e => ?_)
  · have h₁ := m.recordName_lt_freshBase hev' hiv
    rcases above ev hev out hout with ⟨w,rfl⟩ | h₂
    · rcases creates with h | h | h <;> simp [WiringEvent.continuation,WiringEvent.cut,WiringEvent.join,
        WiringEvent.subdivide] at h
    · omega
  · have h₁ := m.recordName_lt_freshBase hev' (WiringEvent.mem_of_mem_inputs hiv)
    rcases above ev hev out hout with h | h₂
    · exact h
    · omega

end SymPlGH.Record.Direct
