module

public import SymPlGH.Even.Direct.RecordWordBridge

/-!
# The forward replay as a labelled word program

Lemma 14.34 (in its proof, the forward calculation. The history is replayed
from the entrance with the saved lists: a letter at the entrance carries its start variable, a turn
takes the genuine dual, a join concatenates and a split cuts), Lemmas 14.23 and 14.34 (the wiring record).

`DecoReplay entrance p` is a decorated word program without decorations together with an address for
every ribbon of the state `p`, whose labelled words are the forward replay of the wiring record of `p`
from the labelled words of the entrance (`replayRecord`, RecordHistory.lean). Under the history
invariant at the entrance words its erased words are the words of the ribbons (`DecoReplay.word_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- The entrance words: the words of the ribbons of the entrance state, empty off its ribbons (a ribbon
created later starts from the empty word). -/
def entranceWords (entrance : MacroState) (e : ℕ) : Word :=
  if e ∈ entrance.1.2.1.map Prod.fst then macroWord entrance.1 e else []

/-- **The forward replay of a state as a labelled word program** (Lemma 14.34). -/
structure DecoReplay (entrance p : MacroState) where
  program : DecoProgram
  addr : ℕ → ℕ
  plain : program.Plain
  labels : ∀ e ∈ p.1.2.1.map Prod.fst,
    (program.word (addr e)).map DecoLetter.erase = replayRecord (entranceLabel (entranceWords entrance)) p.wiring e

/-- **The erased words of the replay are the ribbon words** when the replay of the wiring record from the
labelled entrance words reproduces them (the history invariant at the entrance words). -/
theorem DecoReplay.word_eq {entrance p : MacroState} (D : DecoReplay entrance p)
    (replays : p.ReplaysTo (replayRecord (entranceLabel (entranceWords entrance)) p.wiring))
    (e : ℕ) (he : e ∈ p.1.2.1.map Prod.fst) :
    (eraseDecorated D.program).word (D.addr e) = macroWord p.1 e := by
  rw [← word_eraseDecorated, ← replays e he, ← D.labels e he, List.map_map]
  rfl

end SymPlGH.Record.Direct
