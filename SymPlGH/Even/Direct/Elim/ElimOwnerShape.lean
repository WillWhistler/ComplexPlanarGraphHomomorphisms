module

public import SymPlGH.Even.Direct.Elim.ElimOwnerState
public import SymPlGH.Even.Direct.RecipeLettersCut

/-!
# The shape of an owner from the words of its recipe

Lemma 14.37 (the decorated letters of a word, one segment per letter).

A recipe typed by segments over labelled words (`WordsOK`) composes its letters, its atoms reading the letters of their
words (`recipeWordsC_of_wordsOK`), and a word of segments of one letter each spelling it has at every place the letter
of the word (`segLetters_of_spelled`). So the shape of an owner for its typed strands (`OwnerWalkShape`) holds when its
tables read their joined ends together, its other leaves are untwisted, its output is the word of
its row and its ports are spelled by segments of one letter each (`ownerWalkShape_of_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {carries : Fin R₀.signature.coupons → Bool}

/-- **A recipe typed by segments over labelled words has atoms reading the letters of their words** (Lemma 14.34): its
coupons read the letters of their source and target words, its caps with the readers of their cuts those of their
genuine caps. -/
theorem recipeWordsC_of_wordsOK (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) :
    ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r → RecipeWordsC X ws NT ra cutsAt r
  | .coupon l s t, hW => by
      obtain ⟨hi, ho, -⟩ := letters_recipeC_cuts (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs)
        (P := P) (X := X) (carries := carries) hws hrl (.coupon l s t) hW
      refine ⟨?_, ?_⟩
      · rw [show couponExpr NT ws l (ra s) (ra t) = recipeC NT ws ra cutsAt (.coupon l s t) from rfl, hi,
          show (Expr.coupon l s t).segSrc segs ra = segs (ra s) from rfl, hW.1, ← hws, List.map_map]
        rfl
      · rw [show couponExpr NT ws l (ra s) (ra t) = recipeC NT ws ra cutsAt (.coupon l s t) from rfl, ho,
          show (Expr.coupon l s t).segTgt segs ra = segs (ra t) from rfl, hW.2.1, ← hws, List.map_map]
        rfl
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap w, hW => by
      have hts : ∀ t ∈ (cutsAt w).map Prod.snd, ∃ x, ws.word t.2.1 = [x] ∧
          ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word (ra w) ∧
            readLetterAt NT ws (t.2.1, false) = X.letterOf x := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        obtain ⟨x, hx, hw⟩ := cutPieces_of_wordsOK NT ws ra cutsAt segs P X carries hws hW c hc
        exact ⟨x, hx, hw, by simp [readLetterAt, portWordAt, hx, hrl]⟩
      show inLettersC X ws (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)) = _
      rw [(letters_cutCap X ws (readLetterAt NT ws) (ra w) _ hts).1]
      simp [inLettersC, portWordAt]
  | .comp f g, hW => ⟨recipeWordsC_of_wordsOK hws hrl f hW.1, recipeWordsC_of_wordsOK hws hrl g hW.2.1⟩
  | .tensor f g, hW => ⟨recipeWordsC_of_wordsOK hws hrl f hW.1, recipeWordsC_of_wordsOK hws hrl g hW.2⟩

omit [Group H] in
/-- **A segment of a word of segments of one letter each spelling it reads the letter of the word at its place.** -/
theorem segLetters_of_spelled (lo : Letter → Fin R₀.letters) {S : List (ℕ × Bool × Bool × ℕ)}
    (hone : ∀ s ∈ S, P.len s.1 = 1) {w : Word} (hsp : (segDecoWord P S).map Prod.fst = w) {i : ℕ}
    (hi : i < S.length) :
    segLetters lo P ((S.getD i (0, false, false, 0)).1, (S.getD i (0, false, false, 0)).2.1) =
      [lo (w.getD i (0, false))] := by
  have hW : segsLetters lo P (segPairs S) = w.map lo := by
    rw [segsLetters_segPairs, hsp]
  have h1 := segsLetters_take_one lo P S hone (i + 1)
  have hsplit : (segPairs S).take (i + 1) = (segPairs S).take i ++ [(segPairs S)[i]'(by simpa [segPairs] using hi)] :=
    List.take_succ_eq_append_getElem _
  rw [hsplit, segsLetters_append, segsLetters_take_one lo P S hone i, hW] at h1
  have key : ∀ S' : List (ℕ × Bool × Bool × ℕ), (∀ s ∈ S', P.len s.1 = 1) →
      (segsLetters lo P (segPairs S')).length = S'.length := by
    intro S' hS'
    induction S' with
    | nil => rfl
    | cons s S' ih =>
        have h1 : (segLetters lo P (s.1, s.2.1)).length = 1 := by
          simp only [segLetters, List.length_map, length_decoWordAt]
          exact hS' s List.mem_cons_self
        simp only [segPairs, List.map_cons, segsLetters_cons, List.length_append, List.length_cons] at ih ⊢
        rw [h1, ih fun s' h => hS' s' (List.mem_cons_of_mem _ h)]
        omega
  have hlen : (w.map lo).length = S.length := by rw [← hW]; exact key S hone
  have hi' : i < (w.map lo).length := hlen ▸ hi
  rw [List.take_succ_eq_append_getElem hi'] at h1
  have h2 := List.append_cancel_left h1
  have hpair : (segPairs S)[i]'(by simpa [segPairs] using hi) =
      ((S.getD i (0, false, false, 0)).1, (S.getD i (0, false, false, 0)).2.1) := by
    rw [List.getD_eq_getElem _ _ hi]
    simp [segPairs]
  rw [hpair] at h2
  have h3 : segLetters lo P ((S.getD i (0, false, false, 0)).1, (S.getD i (0, false, false, 0)).2.1) =
      [(w.map lo)[i]] := by simpa [segsLetters] using h2
  rw [h3, List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hi')]

variable {addr : ℕ → ℕ} {segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)} {ws0 : WordProgram} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

omit [Group H] in
/-- **A recipe typed by segments over labelled words is typed by segments.** -/
theorem segsTyped_of_wordsOK : ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r → Expr.SegsTyped segs ra r
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => ⟨segsTyped_of_wordsOK f h.1, segsTyped_of_wordsOK g h.2.1, h.2.2⟩
  | .tensor f g, h => ⟨segsTyped_of_wordsOK f h.1, segsTyped_of_wordsOK g h.2⟩

/-- **The shape of an owner for its typed strands from the words of its recipe** (Lemma 14.34): a
recipe reading distinct
addresses with tables continuing every letter once, typed by segments over labelled words of segments of one letter each
spelling them, whose tables read their joined ends off the rails together and whose joins keep the rails, whose other
leaves are untwisted, whose output is the word of its row and whose target segments and port segments are those of the
row: ends joined across a composite have one port (`endPort_join`, `segsTyped_of_wordsOK`). -/
theorem ownerWalkShape_of_words (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) {r : Recipe} {row : List (ℕ × Bool)}
    (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws0 listOne tsrc)
    (hlen : ∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length)
    (hsegL : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hdeco : ∀ a ∈ r.addresses, segDecoWord P (segs (ra a)) = P.word (ra a))
    (hone : ∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), P.len s.1 = 1)
    (htab : ∀ c ∈ recipeTriples r, ∀ e e', Expr.joinPartner ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = some e' →
      rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false → TabJoined T X ws NT ra cutsAt P segs c e e')
    (hrj : ∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      rail ((ws.word (ra e'.1.1)).getD e'.1.2 (0, false)) = rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)))
    (huntw : LeavesUntwisted T X ws (recipeC NT ws ra cutsAt r))
    (hout : outLettersC X ws (recipeC NT ws ra cutsAt r) = rowWordLetters X ws addr row)
    (hkeys : (r.segTgt segs ra).map segKey = (row.flatMap (portSegsAt segsAt addr)).map segKey)
    (hspell : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (hone' : ∀ q ∈ row, ∀ s ∈ portSegsAt segsAt addr q, P.len s.1 = 1) :
    OwnerWalkShape T X ws NT ra cutsAt P segs addr segsAt ws0 listOne tsrc rail r row where
  nodup := hnd
  once := hOnce
  len := hlen
  segLen := hsegL
  words := recipeWordsC_of_wordsOK hws hrl r hW
  tab := htab
  piece := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hx2⟩ := (Expr.mem_posWord ws0).mp hxa
    have hsp : (segDecoWord P (segs (ra x.1))).map Prod.fst = ws.word (ra x.1) := by rw [hdeco _ ha, hws]
    exact segLetters_of_spelled X.letterOf (hone _ ha) hsp (by rw [hsegL _ ha]; exact hx2)
  port := endPort_join ra segs ws0 listOne tsrc r hnd hsegL (segsTyped_of_wordsOK r hW)
  railJoin := hrj
  letTyped := (letters_recipeC_cuts (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) (P := P)
    (X := X) (carries := carries) hws hrl r hW).2.2
  untwisted := huntw
  out := hout
  keys := hkeys
  spell := hspell
  one := hone'
  spellR := fun a ha => by rw [hdeco a ha, hws]
  oneR := hone

end SymPlGH.Record.Direct
