module

public import SymPlGH.Even.Direct.SegmentReplay
public import SymPlGH.Even.Direct.StartsLabels

/-!
# The labelled replay has the lengths of the replay of the letters

Lemma 14.23 (an event writes the letters of its inputs on its outputs, interval
by interval). The events act on the lengths of the ribbons alone, whatever their entries (`replayG_map`, read on the
one-point type), so two replays of one record from words of equal lengths give words of equal lengths
(`replayRecord_length_congr`). The labelled replay of the starts of a state starts from words as long as the entrance
words when the starts are every entrance position (`MacroState.StartsOf`), so it has the lengths of the replay of the
letters (`MacroState.StartsOf.replay_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **Two replays of one record from words of equal lengths give words of equal lengths** (Section 14). -/
theorem replayRecord_length_congr (L L' : ℕ → LabelledWord) (h : ∀ e, (L e).length = (L' e).length)
    (record : List WiringEvent) (e : ℕ) :
    (replayRecord L record e).length = (replayRecord L' record e).length := by
  have hmap : ∀ M : ℕ → LabelledWord, (replayRecord M record e).map (fun _ => ()) =
      replayG (fun _ => ()) (fun _ => ()) (fun e => (M e).map fun _ => ()) record e := fun M => by
    rw [replayRecord_eq_replayG, replayG_map (fun _ => ()) (dualA := dualLabelled) (passA := id)
      (dualB := fun _ => ()) (passB := fun _ => ()) (fun _ => rfl) (fun _ => rfl)]
  have hinit : (fun e => (L e).map fun _ => ()) = fun e => (L' e).map fun _ => () := funext fun e => by
    rw [List.map_const', List.map_const', h e]
  have h₁ := congrArg List.length (hmap L)
  have h₂ := congrArg List.length (hmap L')
  rw [List.length_map] at h₁ h₂
  rw [h₁, h₂, hinit]

/-- **The labelled replay of the starts has the lengths of the replay of the letters** when the starts are every
position of the entrance words, along any record. -/
theorem MacroState.StartsOf.replay_length {p : MacroState} {W : ℕ → Word} (h : p.StartsOf W)
    (record : List WiringEvent) (e : ℕ) :
    (replayRecord (startsLabelled p.strands) record e).length = (replayRecord (entranceLabel W) record e).length :=
  replayRecord_length_congr _ _ (fun e => by simpa only [List.length_map] using congrArg List.length (h e)) record e

end SymPlGH.Record.Direct
