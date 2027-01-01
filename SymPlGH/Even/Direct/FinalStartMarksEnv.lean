module

public import SymPlGH.Even.Direct.FinalStartMarks
public import SymPlGH.Even.Direct.Route.RouteEnvTables

/-!
# The reading of the starts and the reading of the start marks

Lemmas 14.34 and 14.37 (every strand has a chosen start, with a variable that is a position of the code of its reader).

With no start at a turn slot, the reading of the starts and the reading of the start marks at their variables (with
the fixed slot `0`) start a label at a letter at the same slot whenever the code at the variable of its first start
is a slot of the reader of the letter (`startsReading_start_marksReading`): both read the first start of the label,
the one by its code reduced modulo the readers, the other by its code when it is a slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The reading of the starts starts a label where the reading of the start marks does** (Lemma 14.34), at
every letter whose readers contain the code at the variable of the first start of the label. -/
theorem startsReading_start_marksReading {d : ℕ} (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R.readerCount a) (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))
    (hslot0 : ∀ a, (slot0 a : ℕ) = 0) {mk : StartMarks} (h2 : mk.2 = []) (c : CExpr R.signature)
    (y : List (Fin d)) (decoVal vals : ℕ → R.Perms) (lab : ℕ × ℕ) (a : Fin R.letters)
    (hlt : ∀ s, mk.1.find? (fun s => s.1 == lab) = some s → ∀ t, y[s.2]? = some t → (t : ℕ) < R.readerCount a) :
    (startsReading X ws letterCup hpos mk c y [] decoVal).start lab a =
      (marksReading X.letterOf slot0 mk.1 y vals).start lab a := by
  apply Fin.ext
  cases hf : mk.1.find? (fun s => s.1 == lab) with
  | none =>
      rw [marksReading_start_of_find?_none X.letterOf slot0 mk.1 y vals hf, hslot0]
      simp [startsReading, startReading, marksSlot, hf, h2]
  | some s =>
      rw [startsReading_start X ws letterCup hpos mk c y [] decoVal lab s hf a]
      cases hy : y[s.2]? with
      | none =>
          simp only [slotVal, hy, Option.map_none, Option.getD_none, Nat.zero_mod]
          simp only [marksReading, lookup_eq_find?_map, hf, Option.map_some, Option.bind_some, hy, EvenProg.startSlot,
            hslot0]
      | some t =>
          have ht := hlt s hf t hy
          simp only [slotVal, hy, Option.map_some, Option.getD_some, Nat.mod_eq_of_lt ht]
          simp only [marksReading, lookup_eq_find?_map, hf, Option.map_some, Option.bind_some, hy, EvenProg.startSlot,
            ht, ↓reduceDIte]

end SymPlGH.Record.Direct
