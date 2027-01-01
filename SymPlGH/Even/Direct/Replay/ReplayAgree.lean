module

public import SymPlGH.Even.Direct.FreshReplay
public import SymPlGH.Even.Direct.StartsLabels

/-!
# The replay reads only the ribbons its record names

Lemmas 14.23 and 14.34. Two labellings that agree outside a set
of names that no event of a record touches give replays that agree outside that set (`replayRecord_agree`). So the
labelled words of the entrance may be changed freely on names above the base of a state without changing the replay
of its record below the base (`replayRecord_fresh_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH

variable (P : ℕ → Prop)

/-- A slice depends only on the words where the words agree. -/
theorem sliceOf_agree {L L' : ℕ → LabelledWord} (h : ∀ x, ¬P x → L x = L' x) (iv : WiringInterval)
    (hiv : ¬P iv.1) : sliceOf L iv = sliceOf L' iv := by
  unfold sliceOf; rw [h _ hiv]

/-- Writing into agreeing words gives agreeing words. -/
theorem writeInto_agree {L L' : ℕ → LabelledWord} (h : ∀ x, ¬P x → L x = L' x) (iv : WiringInterval)
    (hiv : ¬P iv.1) (piece : LabelledWord) : ∀ x, ¬P x → writeInto L iv piece x = writeInto L' iv piece x := by
  intro x hx
  unfold writeInto
  by_cases e : x = iv.1
  · subst e; simp [h _ hiv]
  · rw [Function.update_of_ne e,Function.update_of_ne e]; exact h x hx

/-- Writing pieces into agreeing words gives agreeing words. -/
theorem writePieces_agree : ∀ {L L' : ℕ → LabelledWord}, (∀ x, ¬P x → L x = L' x) → ∀ (w : LabelledWord)
    (outs : List WiringInterval), (∀ o ∈ outs, ¬P o.1) → ∀ x, ¬P x → writePieces L w outs x = writePieces L' w outs x
  | _, _, h, _, [], _, x, hx => h x hx
  | L, L', h, w, o :: outs, ho, x, hx => by
      simp only [writePieces]
      exact writePieces_agree (writeInto_agree P h o (ho o List.mem_cons_self) _) _ outs
        (fun o' h' => ho o' (List.mem_cons_of_mem _ h')) x hx

/-- **One event keeps the agreement of two labellings outside a set of names it does not touch.** -/
theorem applyEvent_agree {L L' : ℕ → LabelledWord} (h : ∀ x, ¬P x → L x = L' x) (ev : WiringEvent)
    (hev : ∀ iv ∈ ev.2, ¬P iv.1) : ∀ x, ¬P x → applyEvent L ev x = applyEvent L' ev x := by
  intro x hx
  obtain ⟨k,ivs⟩ := ev
  unfold applyEvent
  split_ifs
  · match ivs, hev with
    | [a,b,c], hev =>
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hev
        simp only
        rw [sliceOf_agree P h a hev.1]
        exact writeInto_agree P (writeInto_agree P h b hev.2.1 _) c hev.2.2 _ x hx
    | [], _ => exact h x hx
    | [_], _ => exact h x hx
    | [_,_], _ => exact h x hx
    | _ :: _ :: _ :: _ :: _, _ => exact h x hx
  · match ivs, hev with
    | [a,b,c], hev =>
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hev
        simp only
        rw [sliceOf_agree P h a hev.1,sliceOf_agree P h b hev.2.1]
        exact writeInto_agree P h c hev.2.2 _ x hx
    | [], _ => exact h x hx
    | [_], _ => exact h x hx
    | [_,_], _ => exact h x hx
    | _ :: _ :: _ :: _ :: _, _ => exact h x hx
  · match ivs, hev with
    | [a,b], hev =>
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hev
        simp only
        rw [sliceOf_agree P h a hev.1]
        exact writeInto_agree P h b hev.2 _ x hx
    | [], _ => exact h x hx
    | [_], _ => exact h x hx
    | _ :: _ :: _ :: _, _ => exact h x hx
  · match ivs, hev with
    | a :: outs, hev =>
        simp only [List.mem_cons,forall_eq_or_imp] at hev
        simp only
        rw [sliceOf_agree P h a hev.1]
        exact writePieces_agree P h _ outs hev.2 x hx
    | [], _ => exact h x hx
  · match ivs, hev with
    | [a,b], hev =>
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hev
        simp only
        rw [sliceOf_agree P h a hev.1]
        exact writeInto_agree P h b hev.2 _ x hx
    | [], _ => exact h x hx
    | [_], _ => exact h x hx
    | _ :: _ :: _ :: _, _ => exact h x hx
  · exact h x hx

/-- **The replay keeps the agreement of two labellings outside a set of names its record does not touch.** -/
theorem replayRecord_agree : ∀ {L L' : ℕ → LabelledWord} (record : List WiringEvent), (∀ x, ¬P x → L x = L' x) →
    (∀ e ∈ recordNames record, ¬P e) → ∀ x, ¬P x → replayRecord L record x = replayRecord L' record x
  | _, _, [], h, _, x, hx => h x hx
  | L, L', ev :: rest, h, hr, x, hx => by
      show replayRecord (applyEvent L ev) rest x = replayRecord (applyEvent L' ev) rest x
      refine replayRecord_agree rest (applyEvent_agree P h ev fun iv hiv => hr _ ?_) (fun e he => hr e ?_) x hx
      · exact List.mem_flatMap.mpr ⟨ev,List.mem_cons_self,List.mem_map_of_mem hiv⟩
      · simp only [recordNames,List.flatMap_cons,List.mem_append]
        exact Or.inr he

/-- **The words of the starts may be emptied above the base of a state** (Lemmas 14.23 and 14.34): if the replay
of the record of a state from labelled words `W` whose positions are its starts reproduces its ribbons of old letters,
`W` agrees with the entrance words on the ribbons of the entrance (below the base), and every start lies below the
base, then the same holds for `W` emptied above the base, which gives the empty labelled word to every name above the
base. -/
theorem history_fresh_starts (oldLetters : List ℕ) (entrance s : MacroState)
    (below : ∀ e ∈ entrance.1.2.1.map Prod.fst, e < s.freshBase) (startsBelow : ∀ st ∈ s.strands, st.1 < s.freshBase)
    (h : ∃ W : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, W e = entranceWords entrance e) ∧ s.StartsOf W ∧
      s.ReplaysOld oldLetters (replayRecord (entranceLabel W) s.wiring)) :
    ∃ W : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, W e = entranceWords entrance e) ∧ s.StartsOf W ∧
      s.ReplaysOld oldLetters (replayRecord (entranceLabel W) s.wiring) ∧
      ∀ e, s.freshBase ≤ e → replayRecord (entranceLabel W) s.wiring e = [] := by
  obtain ⟨W,agree,starts,hist⟩ := h
  refine ⟨fun e => if s.freshBase ≤ e then [] else W e,fun e he => ?_,starts.fresh startsBelow,fun e he ho => ?_,
    fun e he => ?_⟩
  · have := below e he
    simp only [show ¬s.freshBase ≤ e by omega,↓reduceIte]
    exact agree e he
  · have eb := s.drawingName_lt_freshBase he
    have same := replayRecord_agree (fun x => s.freshBase ≤ x) (L := entranceLabel W)
      (L' := entranceLabel fun e => if s.freshBase ≤ e then [] else W e) s.wiring
      (fun x hx => entranceLabel_eq_of (by simp only [hx,↓reduceIte]))
      (fun e he => by
        obtain ⟨ev,hev,he'⟩ := List.mem_flatMap.mp he
        obtain ⟨iv,hiv,rfl⟩ := List.mem_map.mp he'
        have := s.recordName_lt_freshBase hev hiv
        omega) e (by omega)
    rw [← same]
    exact hist e he ho
  · have off : e ∉ recordNames s.wiring := by
      intro hm
      obtain ⟨ev,hev,hm'⟩ := List.mem_flatMap.mp hm
      obtain ⟨iv,hiv,rfl⟩ := List.mem_map.mp hm'
      have := s.recordName_lt_freshBase hev hiv
      omega
    rw [replayRecord_off e _ _ off]
    simp [entranceLabel,he]

/-- **The starts named by the record lie below the base.** -/
theorem startsBelow_of_named {s : MacroState} (h : ∀ st ∈ s.strands, st.1 ∈ recordNames s.wiring) :
    ∀ st ∈ s.strands, st.1 < s.freshBase := by
  intro st hst
  obtain ⟨ev,hev,he'⟩ := List.mem_flatMap.mp (h st hst)
  obtain ⟨iv,hiv,e⟩ := List.mem_map.mp he'
  rw [← e]
  exact s.recordName_lt_freshBase hev hiv

end SymPlGH.Record.Direct
