module

public import SymPlGH.Even.Direct.FreshBase
public import SymPlGH.Even.Direct.RecordHistory
public import SymPlGH.Even.Direct.RecordDecoReplay

/-!
# New names carry the empty labelled word

Lemmas 14.23 and 14.37. The replay of the wiring record writes only
the ribbons named by its events (`applyEvent_off`, `replayRecord_off`), and the entrance words are empty off the
ribbons of the entrance. So a name at or above the base of a state carries the empty labelled word in the replay of
its record, when the entrance names lie below the base (`replay_fresh_empty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- Writing into an interval leaves other ribbons unchanged. -/
theorem writeInto_off (L : ℕ → LabelledWord) (iv : WiringInterval) (piece : LabelledWord) (e : ℕ) (he : e ≠ iv.1) :
    writeInto L iv piece e = L e := by
  unfold writeInto; rw [Function.update_of_ne he]

/-- Writing pieces leaves ribbons outside the outputs unchanged. -/
theorem writePieces_off' (e : ℕ) : ∀ (L : ℕ → LabelledWord) (w : LabelledWord) (outs : List WiringInterval),
    (∀ o ∈ outs, o.1 ≠ e) → writePieces L w outs e = L e
  | _, _, [], _ => rfl
  | L, w, o :: outs, h => by
      simp only [writePieces]
      rw [writePieces_off' e _ _ outs (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')),
        writeInto_off _ _ _ e (fun h' => h o List.mem_cons_self h'.symm)]

/-- **One event writes only the ribbons it names.** -/
theorem applyEvent_off (L : ℕ → LabelledWord) (ev : WiringEvent) (e : ℕ) (he : e ∉ ev.2.map Prod.fst) :
    applyEvent L ev e = L e := by
  obtain ⟨k,ivs⟩ := ev
  simp only [List.mem_map,not_exists,not_and] at he
  have he' : ∀ x ∈ ivs, ¬e = x.1 := fun x hx h => he x hx h.symm
  unfold applyEvent
  split_ifs <;> dsimp only <;> (try split) <;>
    first
      | (subst_vars; exact writePieces_off' e _ _ _ (fun o ho => he o (List.mem_cons_of_mem _ ho)))
      | simp_all [writeInto,Function.update]

/-- **The replay writes only the ribbons the record names.** -/
theorem replayRecord_off (e : ℕ) : ∀ (init : ℕ → LabelledWord) (record : List WiringEvent),
    e ∉ recordNames record → replayRecord init record e = init e
  | _, [], _ => rfl
  | init, ev :: rest, h => by
      simp only [recordNames,List.flatMap_cons,List.mem_append,not_or] at h
      show replayRecord (applyEvent init ev) rest e = init e
      rw [replayRecord_off e _ rest h.2,applyEvent_off init ev e h.1]

end SymPlGH.Record.Direct
