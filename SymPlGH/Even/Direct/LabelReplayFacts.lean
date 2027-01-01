module

public import SymPlGH.Even.Direct.BundleStrands
public import SymPlGH.Even.Direct.Replay.ReplayLengths
public import SymPlGH.Even.Direct.StripLabels

/-!
# The replay facts the label lemmas read

Lemmas 14.23 and 14.34. The label lemmas of the writers read
the lengths of the labelled replay of the starts on the ribbons of old letters and at the ports of the owners, and the
empty labelled replay on the names a step writes. Four facts give them (`ReplayTable.LabelReplay`): some labelled
letters `Lw` reproduce the ribbons of old letters of the drawing, the labelled replay of the starts has the lengths of
`Lw`, the owners touch ribbons of old letters only, and the strips read old letters on their `Y` ribbons. Then the
labelled replay of every ribbon of old letters has the length of its word (`ReplayTable.LabelReplay.lens`), so has every
port of an owner (`ReplayTable.LabelReplay.hlen_owners`), and a name on which `Lw` is empty has the empty labelled
replay (`ReplayTable.LabelReplay.nil`); a ribbon of a physical letter is read by no owner and at no `Y` port of a strip.
A step in region form whose new owners touch ribbons of old letters and whose new strips read old letters on their `Y`
ribbons keeps the four facts, with `Lw` replayed along its events (`ReplayTable.LabelReplay.step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The drawing after a move. -/
theorem MacroState.afterMove_fst (s : MacroState) (d : Macro) (E : List WiringEvent) : (s.afterMove d E).1 = d :=
  rfl

/-- The record after a move. -/
theorem MacroState.wiring_afterMove (s : MacroState) (d : Macro) (E : List WiringEvent) :
    (s.afterMove d E).wiring = s.wiring ++ E :=
  rfl

/-- **Two moves in a row are one move** with the events of both. -/
theorem MacroState.afterMove_afterMove (s : MacroState) (d d' : Macro) (E E' : List WiringEvent) :
    (s.afterMove d E).afterMove d' E' = s.afterMove d' (E ++ E') := by
  simp [MacroState.afterMove, MacroState.wiring, MacroState.strands, List.append_assoc]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The replay facts of a state for the label lemmas**: the labelled letters `Lw` reproduce the ribbons of old letters
of the drawing, the labelled replay of the starts has the lengths of `Lw`, the owners touch ribbons of old letters only,
and the strips read old letters on their `Y` ribbons. -/
structure LabelReplay (st : MacroState) (Lw : ℕ → LabelledWord) : Prop where
  replays : ReplaysOn T.oldLetters st.1 Lw
  lengths : ∀ e, (replayRecord (startsLabelled st.strands) st.wiring e).length = (Lw e).length
  owners : ∀ u ∈ st.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2, ∀ a ∈ macroWord st.1 q.1, a.1 ∈ T.oldLetters
  strip_ys : ∀ v ∈ st.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
    v = stripNode (T.strip sh) legIn yIn yOut legOut →
      (∀ a ∈ macroWord st.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord st.1 yOut, a.1 ∈ T.oldLetters

variable {T}

/-- The replay facts pass to an equal state. -/
theorem LabelReplay.of_eq {st st' : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw) (e : st = st') :
    LabelReplay T st' Lw :=
  e ▸ h

/-- **The labelled replay of a ribbon of old letters has the length of its word.** -/
theorem LabelReplay.lens {st : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw) {e : ℕ}
    (he : e ∈ st.1.ribbonNames) (old : ∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) :
    (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length := by
  rw [h.lengths e, ← h.replays e he old, List.length_map]

/-- **A name on which the labelled letters are empty has the empty labelled replay.** -/
theorem LabelReplay.nil {st : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw) {e : ℕ}
    (he : Lw e = []) : replayRecord (startsLabelled st.strands) st.wiring e = [] :=
  List.eq_nil_of_length_eq_zero (by rw [h.lengths e, he, List.length_nil])

/-- **The ports of the owners carry as many labelled segments as places.** -/
theorem LabelReplay.hlen_owners {st : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw)
    (wf : st.1.WellFormed) :
    ∀ u ∈ st.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2, (portPlaces st q).length = (portLabels st q).length :=
  fun u hu recipe hr q hq => by
    rw [length_portPlaces, portLabels_eq_labelsAt, length_labelsAt,
      h.lens (wf.ports u hu q hq) (h.owners u hu recipe hr q hq)]

/-- **A step in region form keeps the replay facts**, with the labelled letters replayed along its events, when they
reproduce the ribbons of old letters of the new drawing, its new owners touch ribbons of old letters only and its new
strips read old letters on their `Y` ribbons. -/
theorem LabelReplay.step {st st' : MacroState} {E : List WiringEvent} {more : WordProgram}
    {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw)
    (hs : RegionStep st st' E more R R' I fresh) (replays : ReplaysOn T.oldLetters st'.1 (replayRecord Lw E))
    (newOwners : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → ∀ q ∈ v.2, ∀ a ∈ macroWord st'.1 q.1,
      a.1 ∈ T.oldLetters)
    (newStripYs : ∀ v ∈ R', ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (∀ a ∈ macroWord st'.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord st'.1 yOut, a.1 ∈ T.oldLetters) :
    LabelReplay T st' (replayRecord Lw E) where
  replays := replays
  lengths := fun e => by
    rw [hs.strands, hs.wiring, replayRecord_append]
    exact replayRecord_length_congr _ _ h.lengths E e
  owners := fun u hu recipe hr q hq a ha => by
    rw [hs.nodes_eq, List.mem_append] at hu
    rcases hu with hu | hu
    · have hus : u ∈ st.1.2.2 := (eraseAll_sublist' _ _).subset hu
      have hu' : u ∈ st'.1.2.2 := by rw [hs.nodes_eq]; exact List.mem_append_left _ hu
      rw [((hs.kept_node hus hu').1 q hq).1] at ha
      exact h.owners u hus recipe hr q hq a ha
    · exact newOwners u hu recipe hr q hq a ha
  strip_ys := fun v hv sh legIn yIn yOut legOut hvs => by
    rw [hs.nodes_eq, List.mem_append] at hv
    rcases hv with hv | hv
    · have hvs' : v ∈ st.1.2.2 := (eraseAll_sublist' _ _).subset hv
      have hv' : v ∈ st'.1.2.2 := by rw [hs.nodes_eq]; exact List.mem_append_left _ hv
      have wIn : macroWord st'.1 yIn = macroWord st.1 yIn :=
        ((hs.kept_node hvs' hv').1 (yIn, false) (by rw [hvs]; simp [stripNode])).1
      have wOut : macroWord st'.1 yOut = macroWord st.1 yOut :=
        ((hs.kept_node hvs' hv').1 (yOut, true) (by rw [hvs]; simp [stripNode])).1
      obtain ⟨o₁, o₂⟩ := h.strip_ys v hvs' sh legIn yIn yOut legOut hvs
      exact ⟨fun a ha => o₁ a (by rw [← wIn]; exact ha), fun a ha => o₂ a (by rw [← wOut]; exact ha)⟩
    · exact newStripYs v hv sh legIn yIn yOut legOut hvs

/-- **New coupon nodes are no owners.** -/
theorem newOwners_of_inl {m : Macro} {R' : List MacroVertex} (h : ∀ v ∈ R', ∃ l, v.1 = .inl l) :
    ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → ∀ q ∈ v.2, ∀ a ∈ macroWord m q.1, a.1 ∈ T.oldLetters :=
  fun v hv recipe hr => by
    obtain ⟨l, hl⟩ := h v hv
    rw [hl] at hr
    exact absurd hr (by simp)

/-- **New nodes without a flagged port are no strips.** -/
theorem newStripYs_of_unflagged {m : Macro} {R' : List MacroVertex} (h : ∀ v ∈ R', ∀ q ∈ v.2, q.2 = false) :
    ∀ v ∈ R', ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
      (∀ a ∈ macroWord m yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord m yOut, a.1 ∈ T.oldLetters :=
  fun v hv _ _ _ _ _ hvs => absurd hvs (ne_stripNode_of_unflagged (h v hv) _ _ _ _ _)

end ReplayTable

end SymPlGH.Record.Direct
