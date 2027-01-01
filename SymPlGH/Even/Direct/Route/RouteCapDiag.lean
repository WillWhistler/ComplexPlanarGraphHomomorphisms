module

public import SymPlGH.Evaluation.Odd.Record.TypedMemoHandle
public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal

/-!
# The diagonal slots of the read cups and the read caps at their oracle values

For Section 14: the diagonal rule at bends (Lemma 14.34), by which a selection moved through a bend is the dual
selection at the same slot. Distinct slots then kill the result by orthogonality. This rule applies
to the read bends inside an owner, and the slots of a read cup or a read cap are those of the
segments of its word and of their genuine duals, under one member each (Lemma 14.34).

A decorated letter and its genuine dual have one slot when the dual letters keep the sorts and the starts of their
letters (`DualStarts`, `selOf_dual_val`), so a reference read backwards in the dual orientation has the
slots of the reference reversed (`slotVals_den_ref_not`). The slots of the read cup of a list of segments are therefore
a list followed by its reverse, and those of the read cap the reverse of that list followed by it
(`slotVals_den_cupSegs`, `slotVals_den_capSegs`): both are diagonal (`turnDiag_den_cupSegs`, `turnDiag_den_capSegs`).

At the typed datum the oracle value of a read cup or a read cap of the walk is the selection of its segments
(`OracleShapeT`), and the input of a read cap is its oracle value moved back by the label (`InputCT`); so the output
slots of a read cup at its oracle value and the input slots of a read cap at the label `1` are diagonal
(`turnDiag_oracle_cup`, `turnDiag_input_cap`), and so are their untyped selected words at the lifts
(`turnDiag_liftSel_cup`, `turnDiag_liftSel_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Slots read backwards -/

section Mirror

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The slot values of a selected word.** -/
def slotVals (s : SelWord R) : List ℕ := s.map fun x => x.2.val

/-- There is one slot value per entry. -/
theorem length_slotVals (s : SelWord R) : (slotVals s).length = s.length := List.length_map _

/-- The slot values of a concatenation are the concatenated slot values. -/
theorem slotVals_append (s s' : SelWord R) : slotVals (s ++ s') = slotVals s ++ slotVals s' := List.map_append

/-- The position at an index is the slot value there. -/
theorem posOf_eq_slotVals (s : SelWord R) (k : ℕ) : R.posOf s k = ((slotVals s)[k]?).getD 0 := by
  unfold RecordDatum.posOf slotVals
  rw [List.getElem?_map]

/-- **A selected word whose slots are a list followed by its reverse has diagonal slots.** -/
theorem turnDiag_of_slotVals {s : SelWord R} {Ls : List ℕ} (h : slotVals s = Ls ++ Ls.reverse) :
    TurnDiag Ls.length (R.posOf s) := by
  intro k hk
  rw [posOf_eq_slotVals, posOf_eq_slotVals, h, List.getElem?_append_left hk,
    List.getElem?_append_right (by omega), List.getElem?_reverse (by omega)]
  congr 2
  omega

/-- **A slot permutation reads equal slots of letters of one sort alike.** -/
theorem perm_val_congr [R.PrincipalReaders] (p : R.Perms) {a b : Fin R.letters}
    (hs : R.letterSort a = R.letterSort b)
    (i : Fin (R.readerCount a)) (j : Fin (R.readerCount b)) (hij : (i : ℕ) = j) :
    ((R.readerAct p a i : Fin (R.readerCount a)) : ℕ) = (R.readerAct p b j : Fin (R.readerCount b)) := by
  have key : ∀ (s s' : R.sorts) (_ : s = s') (i : Fin (R.slots s)) (j : Fin (R.slots s')), (i : ℕ) = j →
      ((p s i : Fin (R.slots s)) : ℕ) = (p s' j : Fin (R.slots s')) := by
    intro s s' hss i j hij
    subst hss
    rw [Fin.ext hij]
  rw [← R.readerSlot_val a (R.readerAct p a i), ← R.readerSlot_val b (R.readerAct p b j), R.readerSlot_act,
    R.readerSlot_act]
  exact key _ _ hs _ _ (by rw [R.readerSlot_val, R.readerSlot_val, hij])

variable (P : DecoProgram) (D : DecoReading R)

/-- **The dual letters keep the sorts and the starts of their letters** (Lemma 14.34: a selection moved through a bend
is the dual selection at the same slot). -/
def DualStarts : Prop :=
  (∀ y, R.letterSort (D.lo (dualLetter y)) = R.letterSort (D.lo y)) ∧
    ∀ lab y, (D.start lab (D.lo (dualLetter y)) : ℕ) = D.start lab (D.lo y)

/-- **The slots of the segments of a list**, each read in the orientation of its port word. -/
def segSlots (ks : List (ℕ × Bool × R.Perms)) : List ℕ :=
  (ks.map fun k => slotVals (DecoSel.den P D (.ref k.1 k.2.2 (!k.2.1)))).flatten

/-- There is one segment slot per letter of the segment word. -/
theorem length_segSlots (ks : List (ℕ × Bool × R.Perms)) : (segSlots P D ks).length = (segWord P ks).length := by
  rw [length_segWord]
  unfold segSlots
  simp only [List.length_flatten, List.map_map, Function.comp_def, length_slotVals, length_den_ref]

/-- The slots of a concatenation of selections are the concatenation of their slots. -/
theorem slotVals_flatten (xs : List (DecoSel R R.Perms)) :
    slotVals ((xs.map (DecoSel.den P D)).flatten) = (xs.map fun x => slotVals (DecoSel.den P D x)).flatten := by
  unfold slotVals
  rw [List.map_flatten, List.map_map]
  rfl

/-- The slot values of the forward references are the segment slots. -/
theorem segSlots_forward (ks : List (ℕ × Bool × R.Perms)) :
    ((ks.map fun k => DecoSel.ref k.1 k.2.2 (!k.2.1)).map fun x => slotVals (DecoSel.den P D x)).flatten =
      segSlots P D ks := by
  unfold segSlots
  rw [List.map_map]
  rfl

variable {D}

/-- **A decorated letter and its genuine dual have one slot** under every member. -/
theorem selOf_dual_val [R.PrincipalReaders] (hD : DualStarts D) (g : R.Perms) (t : DecoLetter) :
    ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2 := by
  unfold DecoReading.selOf DecoLetter.dual
  exact perm_val_congr _ (hD.1 t.1) _ _ (hD.2 t.2.1 t.1)

/-- **A reference read in the other orientation has the slots of the reference reversed.** -/
theorem slotVals_den_ref_not [R.PrincipalReaders] (hD : DualStarts D) (i : ℕ) (g : R.Perms) (b : Bool) :
    slotVals (DecoSel.den P D (.ref i g (!b))) = (slotVals (DecoSel.den P D (.ref i g b))).reverse := by
  have key : slotVals ((((P.word i).reverse.map DecoLetter.dual).map (D.selOf g))) =
      (slotVals ((P.word i).map (D.selOf g))).reverse := by
    unfold slotVals
    simp only [List.map_map, List.map_reverse, Function.comp_def]
    congr 1
    exact List.map_congr_left fun t _ => selOf_dual_val hD g t
  cases b
  · show slotVals ((decoWordAt P i true).map (D.selOf g)) = (slotVals ((decoWordAt P i false).map (D.selOf g))).reverse
    simp only [decoWordAt, ↓reduceIte, Bool.false_eq_true]
    rw [key, List.reverse_reverse]
  · show slotVals ((decoWordAt P i false).map (D.selOf g)) = (slotVals ((decoWordAt P i true).map (D.selOf g))).reverse
    simp only [decoWordAt, ↓reduceIte, Bool.false_eq_true]
    exact key

/-- The slots of the segments of a list read in the reverse order and orientation are the reverse of their slots. -/
theorem segSlots_reverse [R.PrincipalReaders] (hD : DualStarts D) (ks : List (ℕ × Bool × R.Perms)) :
    ((ks.reverse.map fun k => DecoSel.ref k.1 k.2.2 k.2.1).map fun x => slotVals (DecoSel.den P D x)).flatten =
      (segSlots P D ks).reverse := by
  unfold segSlots
  rw [List.reverse_flatten, List.map_map, List.map_map, List.map_reverse]
  congr 2
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  rw [← slotVals_den_ref_not P hD k.1 k.2.2 (!k.2.1), Bool.not_not]

/-- **The slots of the read cup of a list of segments are its slots followed by their reverse.** -/
theorem slotVals_den_cupSegs [R.PrincipalReaders] (hD : DualStarts D) (ks : List (ℕ × Bool × R.Perms)) :
    slotVals (DecoSel.den P D (cupSegs ks)) = segSlots P D ks ++ (segSlots P D ks).reverse := by
  unfold cupSegs
  rw [DecoSel.den_catAll, slotVals_flatten, List.map_append, List.flatten_append, segSlots_forward,
    segSlots_reverse P hD]

/-- **The slots of the read cap of a list of segments are the reverse of its slots followed by them.** -/
theorem slotVals_den_capSegs [R.PrincipalReaders] (hD : DualStarts D) (ks : List (ℕ × Bool × R.Perms)) :
    slotVals (DecoSel.den P D (capSegs ks)) = (segSlots P D ks).reverse ++ segSlots P D ks := by
  unfold capSegs
  rw [DecoSel.den_catAll, slotVals_flatten, List.map_append, List.flatten_append, segSlots_forward,
    segSlots_reverse P hD]

/-- **The slots of the read cup of a list of segments are diagonal** (the diagonal rule at bends, Lemma 14.34). -/
theorem turnDiag_den_cupSegs [R.PrincipalReaders] (hD : DualStarts D) (ks : List (ℕ × Bool × R.Perms)) :
    TurnDiag (segWord P ks).length (R.posOf (DecoSel.den P D (cupSegs ks))) := by
  rw [← length_segSlots P D ks]
  exact turnDiag_of_slotVals (slotVals_den_cupSegs P hD ks)

/-- **The slots of the read cap of a list of segments are diagonal** (the diagonal rule at bends, Lemma 14.34). -/
theorem turnDiag_den_capSegs [R.PrincipalReaders] (hD : DualStarts D) (ks : List (ℕ × Bool × R.Perms)) :
    TurnDiag (segWord P ks).length (R.posOf (DecoSel.den P D (capSegs ks))) := by
  have h := turnDiag_of_slotVals (s := DecoSel.den P D (capSegs ks)) (Ls := (segSlots P D ks).reverse)
    (by rw [List.reverse_reverse]; exact slotVals_den_capSegs P hD ks)
  rwa [List.length_reverse, length_segSlots] at h

end Mirror

/-! ## The oracle values of the walk -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H]
  (TL : LiftedLetters R R₀.letters H) (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (ws : WordProgram)
  (P' : DecoProgram) {D' : DecoReading R} (trLabel : ℕ) (isStrip : ℕ → Bool) (Or Ir : ℕ → DecoSel R R.Perms)

/-- **The output slots of a read cup at its oracle value are diagonal** (the diagonal rule at bends, Lemma 14.34):
the oracle value is the selection of the segments of its word, whose word is the typed port word at the right lift. -/
theorem turnDiag_oracle_cup [R.PrincipalReaders] (hD : DualStarts D') {q : ℕ × Bool} {ρ : H} {off : ℕ}
    (hshape : OracleShapeT TL lo₀ tl ws P' trLabel isStrip Ir (CExpr.cup (S := R₀.signature) q) ρ off (Or off)) :
    TurnDiag (portWordAt ws q).length (R.posOf (DecoSel.den P' D' (Or off))) := by
  obtain ⟨ks, hks, hw⟩ := hshape
  rw [hks, ← length_typedWordAt TL lo₀ tl (portWordAt ws q) ρ, ← hw]
  exact turnDiag_den_cupSegs P' hD ks

/-- **The input slots of a read cap at the label `1` are diagonal** (the diagonal rule at bends, Lemma 14.34): the
input is the oracle value moved back by the label, and the oracle value is the selection of the segments of its word,
whose word is the typed port word at its left lift. -/
theorem turnDiag_input_cap [R.PrincipalReaders] (hD : DualStarts D') {q : ℕ × Bool} {ρ : H} {off : ℕ}
    {σ : DecoSel R R.Perms}
    (hin : InputCT P' D' trLabel Or Ir (CExpr.cap (S := R₀.signature) q) off 1 σ)
    (hshape : OracleShapeT TL lo₀ tl ws P' trLabel isStrip Ir (CExpr.cap (S := R₀.signature) q) ρ off (Or off)) :
    TurnDiag (portWordAt ws q).length (R.posOf (DecoSel.den P' D' σ)) := by
  have hin' : DecoSel.den P' D' σ = SelWord.move 1⁻¹ (DecoSel.den P' D' (Or off)) := hin
  rw [inv_one, SelWord.move_one] at hin'
  obtain ⟨ks, hks, hw⟩ := hshape
  rw [hin', hks, ← length_typedWordAt TL lo₀ tl (portWordAt ws q) _, ← hw]
  exact turnDiag_den_capSegs P' hD ks

end Oracle

/-! ## The untyped selected words at the lifts -/

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms) (P' : DecoProgram)
  (D' : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P' D' (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P' D' (.ref a m b))).map un) (refLift T un P' D' a b))

/-- The untyped selected word of a selected word of the typed datum has its slots. -/
theorem pos_untypeSel (s : SelWord RT) : TSel.pos (untypeSel readers un hun s) = RT.posOf s := by
  funext k
  unfold TSel.pos untypeSel RecordDatum.posOf
  rw [List.getElem?_map]
  cases s[k]? <;> rfl

local notation "AL" => liftSelTyped T readers hreaders un hun act P' D' hunlo hS hcons

variable (TL : LiftedLetters RT R₀.letters H) (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (ws : WordProgram) (trLabel : ℕ) (isStrip : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)

end Lifts

end SymPlGH.Record.Direct
