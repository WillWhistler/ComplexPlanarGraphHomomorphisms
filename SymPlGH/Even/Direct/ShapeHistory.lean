module

public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Even.Direct.Replay.ReplayAgree

/-!
# The history of a state that writes the live map

See Section 14. The entrance ribbons and the starts of a state
that writes the live map are named below its base, so the words of the starts of its history may be emptied above the
base (`Shape.entrance_below`, `Shape.history_starts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The ribbons of the entrance of a state that writes the live map are named below its base**: they are names of its
record. -/
theorem Shape.entrance_below {entrance : MacroState} {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) :
    ∀ e ∈ entrance.1.2.1.map Prod.fst, e < s.freshBase := fun e he => by
  obtain ⟨ev,hev,he'⟩ := List.mem_flatMap.mp (shape.entranceNames e he)
  obtain ⟨iv,hiv,rfl⟩ := List.mem_map.mp he'
  exact s.recordName_lt_freshBase hev hiv

/-- **The history of a state that writes the live map, emptied above its base** (Lemmas 14.23 and 14.34): the
words of the starts of its history agree with the entrance words on the ribbons of the entrance, their positions are
its starts, the replay of its record from them reproduces its ribbons of old letters, and they give the empty labelled
word to every name above the base. -/
theorem Shape.history_starts {entrance : MacroState} {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) :
    ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧ s.StartsOf Wh ∧
      s.ReplaysOld T.oldLetters (replayRecord (entranceLabel Wh) s.wiring) ∧
      ∀ e, s.freshBase ≤ e → replayRecord (entranceLabel Wh) s.wiring e = [] :=
  history_fresh_starts T.oldLetters entrance s shape.entrance_below (startsBelow_of_named shape.strands) shape.history

end SymPlGH.Record.Direct
