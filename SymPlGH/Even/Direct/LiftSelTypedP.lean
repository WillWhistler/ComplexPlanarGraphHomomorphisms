module

public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Even.Direct.TD.TDOracleTableP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermDescent
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The typed terms at the lifts on annotated tokens

Lemma 14.37, at the typed datum (Lemma 14.34). The walk at the lifts keeps a
typed term (`liftSelTyped`) as its postfix tokens, every token annotated with the permutation of its untyped letters
and the start lift of its word (`annTok`, `encTyped`): for a reference both are read off the table of the permutations
of the words of the untyped program at the node of its address, and the lift of its address (`tokPermA`,
`tokLiftA`). The move of a term needs no context: the lift of the walk before every token is the running product of
the permutations before it (`runLifts`), a reference has its member multiplied by the label carried from that lift to
its start lift, and an explicit word is moved letter by letter (`moveAToks`, `moveAToks_encTyped`). The cuts of a term
are the cuts of its tokens over the typed program (`termTakeProgram`, `termDropProgram`), with the references to empty nodes
dropped and every token annotated again (`cutATok`, `cutATok_take_encTyped`, `cutATok_drop_encTyped`); a
concatenation appends the tokens and one concatenation token (`encTyped_cat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef DecoTok Tok litTok refTok catTok DCtx)
open SymPlGH.Record.Direct.CompileProg (lensOf lensOf_getD)

/-! ## Products of lists of lifts -/

section ListPerm

variable {H : Type} [Group H]

/-- **The product of a list of permutations** in traversal order. -/
def listPerm : List H → H
  | [] => 1
  | π :: πs => listPerm πs * π

/-- The list permutation of a concatenation is the product in reverse order. -/
theorem listPerm_append : ∀ (xs ys : List H), listPerm (xs ++ ys) = listPerm ys * listPerm xs
  | [], ys => by simp [listPerm]
  | π :: xs, ys => by
      simp only [List.cons_append, listPerm, listPerm_append xs ys, mul_assoc]

/-- The running lifts along a concatenation: the lifts of the second part start at the lift after the first. -/
theorem runLifts_append : ∀ (l : H) (xs ys : List H),
    runLifts l (xs ++ ys) = runLifts l xs ++ runLifts (listPerm xs * l) ys
  | l, [], ys => by simp [runLifts, listPerm]
  | l, π :: xs, ys => by
      simp only [List.cons_append, runLifts, listPerm, runLifts_append (π * l) xs ys, mul_assoc]

end ListPerm

/-! ## Annotated tokens -/

section Tokens

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)

variable (H) in
/-- The node of an address of the typed program. -/
def addrNode (a : ℕ) : ℕ := (a - 1) / Fintype.card H

/-- **The permutation of the untyped letters of a token**, read off the table of the permutations of the words of the
untyped program: an explicit word by its letters, a reference by the node of its address in its orientation. -/
def tokPermA (tab : List (H × H)) (t : Tok RT) : H :=
  if t.1 = 0 then selPerm T un t.2.1
  else if t.1 = 1 then
    (if t.2.2.1 = 0 then 1
    else if t.2.2.2.2 then (tab.getD (addrNode H t.2.2.1) (1, 1)).1 else (tab.getD (addrNode H t.2.2.1) (1, 1)).2)
  else 1

/-- **The start lift of a token**: for a reference the lift of its address, before its word for the genuine dual. -/
def tokLiftA (tab : List (H × H)) (t : Tok RT) : H :=
  if t.1 = 1 then (if t.2.2.2.2 then addrLift H t.2.2.1 else (tokPermA T un tab t)⁻¹ * addrLift H t.2.2.1) else 1

/-- **An annotated token**: the token, the permutation of its untyped letters and its start lift. -/
def annTok (tab : List (H × H)) (t : Tok RT) : Tok RT × (H × H) := (t, (tokPermA T un tab t, tokLiftA T un tab t))

/-- **The annotated tokens of a term.** -/
def encTyped (tab : List (H × H)) (σ : DecoSel RT RT.Perms) : List (Tok RT × (H × H)) :=
  σ.tokens.map (annTok T un tab)

/-- **An annotated token moved by a label at the lift of the walk before it**: an explicit word letter by letter, a
reference by the label carried to its start lift. -/
def moveATok (g : RT.Perms) (cur : H) (x : Tok RT × (H × H)) : Tok RT × (H × H) :=
  if x.1.1 = 0 then (litTok (moveLit T readers hreaders un hun g cur x.1.2.1), x.2)
  else if x.1.1 = 1 then ((1, [], x.1.2.2.1, act (x.2.2⁻¹ * cur) g * x.1.2.2.2.1, x.1.2.2.2.2), x.2)
  else x

/-- **The move of annotated tokens at a lift**: every token at the lift of the walk before it. -/
def moveAToks (g : RT.Perms) (l : H) (xs : List (Tok RT × (H × H))) : List (Tok RT × (H × H)) :=
  List.zipWith (moveATok T readers hreaders un hun act g) (runLifts l (xs.map fun x => x.2.1)) xs

omit [Fintype H] in
/-- Moving annotated tokens commutes with concatenation. -/
theorem moveAToks_append (g : RT.Perms) (l : H) (xs ys : List (Tok RT × (H × H))) :
    moveAToks T readers hreaders un hun act g l (xs ++ ys) =
      moveAToks T readers hreaders un hun act g l xs ++
        moveAToks T readers hreaders un hun act g (listPerm (xs.map fun x => x.2.1) * l) ys := by
  unfold moveAToks
  rw [List.map_append, runLifts_append, List.zipWith_append]
  rw [length_runLifts, List.length_map]

/-- The pruned token of a reference to an empty node: the empty explicit word. -/
def pruneTok (lens : List ℕ) (t : Tok RT) : Tok RT := if t.1 = 1 ∧ lens.getD t.2.2.1 0 = 0 then litTok [] else t

variable (PT : DecoProgram) (DT : DecoReading RT)

omit [Group H] [Fintype H] in
/-- **The tokens of a pruned term are the pruned tokens.** -/
theorem tokens_pruneSel : ∀ σ : DecoSel RT RT.Perms,
    (pruneSel PT σ).tokens = σ.tokens.map (pruneTok (lensOf PT))
  | .lit s => by
      simp only [pruneSel, DecoSel.tokens, List.map_cons, List.map_nil, pruneTok]
      rfl
  | .ref a m b => by
      by_cases hz : PT.len a = 0
      · simp only [pruneSel, hz, ↓reduceIte, DecoSel.tokens, List.map_cons, List.map_nil, pruneTok, lensOf_getD,
          and_self]
        rfl
      · simp only [pruneSel, hz, ↓reduceIte, DecoSel.tokens, List.map_cons, List.map_nil, pruneTok, lensOf_getD,
          and_false]
  | .cat x y => by
      simp only [pruneSel, DecoSel.tokens, List.map_append, tokens_pruneSel x, tokens_pruneSel y, List.map_cons,
        List.map_nil, pruneTok]
      rfl
  | .dupRef _ _ _ _ => by
      simp only [pruneSel, DecoSel.tokens, List.map_cons, List.map_nil, pruneTok]
      rfl

/-- **The table of the permutations of the words reads the permutation of the untyped letters of every reference.** -/
def TabReads (tab : List (H × H)) : Prop :=
  ∀ (a : ℕ) (m : RT.Perms) (b : Bool), tokPermA T un tab (refTok a m b) = selPerm T un (DecoSel.den PT DT (.ref a m b))

/-- The lift of a reference token is the reference lift. -/
theorem tokLiftA_ref {tab : List (H × H)} (htab : TabReads T un PT DT tab) (a : ℕ) (m : RT.Perms) (b : Bool) :
    tokLiftA T un tab (refTok a m b) = refLift T un PT DT a b := by
  unfold tokLiftA refLift
  cases b
  · have h := htab a m false
    have hl : selPerm T un (DecoSel.den PT DT (.ref a m false)) =
        selPerm T un (DecoSel.den PT DT (.ref a 1 false)) := by
      unfold selPerm
      rw [letters_den_ref, letters_den_ref]
    simp only [refTok] at h ⊢
    simp only [↓reduceIte, Bool.false_eq_true, h, hl]
  · simp [refTok]

/-- The permutation of a reference token does not depend on its member. -/
theorem tokPermA_ref_member (tab : List (H × H)) (a : ℕ) (m m' : RT.Perms) (b : Bool) :
    tokPermA T un tab (refTok a m' b) = tokPermA T un tab (refTok a m b) := rfl

/-- **The permutations of the annotated tokens of a term multiply to the permutation of its untyped letters.** -/
theorem listPerm_encTyped {tab : List (H × H)} (htab : TabReads T un PT DT tab) :
    ∀ σ : DecoSel RT RT.Perms, NoDupRef σ →
      listPerm ((encTyped T un tab σ).map fun x => x.2.1) = selPerm T un (DecoSel.den PT DT σ)
  | .lit s, _ => by simp [encTyped, annTok, DecoSel.tokens, tokPermA, listPerm, DecoSel.den]
  | .ref a m b, _ => by
      simp only [encTyped, annTok, DecoSel.tokens, List.map_cons, List.map_nil, listPerm, one_mul]
      exact htab a m b
  | .cat x y, h => by
      have hx := listPerm_encTyped htab x h.1
      have hy := listPerm_encTyped htab y h.2
      simp only [encTyped] at hx hy ⊢
      simp only [DecoSel.tokens, List.map_append, listPerm_append, hx, hy, DecoSel.den_cat, selPerm_append]
      simp [annTok, tokPermA, listPerm]
  | .dupRef _ _ _ _, h => h.elim

/-- **The concatenation on annotated tokens.** -/
theorem encTyped_cat (tab : List (H × H)) (σ τ : DecoSel RT RT.Perms) :
    encTyped T un tab (.cat σ τ) = encTyped T un tab σ ++ encTyped T un tab τ ++ [(catTok, (1, 1))] := by
  simp [encTyped, DecoSel.tokens, annTok, tokPermA, tokLiftA, catTok]

omit [Fintype H] in
/-- Moving a concatenation token leaves it unchanged. -/
theorem moveAToks_cat (g : RT.Perms) (l : H) :
    moveAToks T readers hreaders un hun act g l [(catTok, (1, 1))] = [(catTok, (1, 1))] := by
  simp [moveAToks, runLifts, moveATok, catTok]

/-- **The move of the annotated tokens of a term is the annotated tokens of the moved term** (Lemma 14.34). -/
theorem moveAToks_encTyped {tab : List (H × H)} (htab : TabReads T un PT DT tab) (g : RT.Perms) :
    ∀ (σ : DecoSel RT RT.Perms) (l : H), NoDupRef σ →
      moveAToks T readers hreaders un hun act g l (encTyped T un tab σ) =
        encTyped T un tab (moveTyped T readers hreaders un hun act PT DT g l σ)
  | .lit s, l, _ => by
      simp only [encTyped, DecoSel.tokens, List.map_cons, List.map_nil, moveAToks, runLifts, List.zipWith_cons_cons,
        List.zipWith_nil_right, moveTyped]
      simp [moveATok, annTok, tokPermA, tokLiftA, litTok, selPerm_moveLit]
  | .ref a m b, l, _ => by
      have hm : moveATok T readers hreaders un hun act g l (annTok T un tab (refTok a m b)) =
          (refTok a (act ((tokLiftA T un tab (refTok a m b))⁻¹ * l) g * m) b,
            (tokPermA T un tab (refTok a m b), tokLiftA T un tab (refTok a m b))) := by
        simp [moveATok, annTok, refTok]
      change [moveATok T readers hreaders un hun act g l (annTok T un tab (refTok a m b))] =
        [annTok T un tab (refTok a (act ((refLift T un PT DT a b)⁻¹ * l) g * m) b)]
      rw [hm, tokLiftA_ref T un PT DT htab a m b]
      unfold annTok
      rw [tokLiftA_ref T un PT DT htab a _ b]
      rfl
  | .cat x y, l, h => by
      rw [encTyped_cat, moveAToks_append, moveAToks_append, moveAToks_encTyped htab g x l h.1,
        listPerm_encTyped T un PT DT htab x h.1, moveAToks_encTyped htab g y _ h.2, moveAToks_cat]
      simp only [moveTyped]
      rw [encTyped_cat]
  | .dupRef _ _ _ _, _, h => h.elim

/-- **The cut of annotated tokens** at a context: the given cut of the tokens over the program, the references to
empty nodes dropped, every token annotated again. -/
def cutATok (cut : DCtx RT × (List (Tok RT) × ℕ) → List (Tok RT)) (C : DCtx RT) (tab : List (H × H))
    (xs : List (Tok RT × (H × H))) (k : ℕ) : List (Tok RT × (H × H)) :=
  (cut (C, (xs.map Prod.fst, k))).map fun t => annTok T un tab (pruneTok C.2.1 t)

/-- The tokens of the typed encoding are the tokens of the selection. -/
theorem map_fst_encTyped (tab : List (H × H)) (σ : DecoSel RT RT.Perms) :
    (encTyped T un tab σ).map Prod.fst = σ.tokens := by
  simp [encTyped, annTok, Function.comp_def]

/-- **The pruned prefix of a term on its annotated tokens.** -/
theorem cutATok_take_encTyped (vals : List RT.Perms) (hC : DCtx.Fits (PT, lensOf PT, vals) DT) (tab : List (H × H))
    (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ) (k : ℕ) :
    cutATok T un (EvenProg.termTakeProgram RT).run (PT, lensOf PT, vals) tab (encTyped T un tab σ) k =
      encTyped T un tab (pruneSel PT (DecoSel.take PT DT k σ)) := by
  unfold cutATok
  rw [map_fst_encTyped, EvenProg.termTakeProgram_run DT (PT, lensOf PT, vals) hC σ hσ k]
  simp only [encTyped, tokens_pruneSel, List.map_map]
  rfl

/-- **The pruned suffix of a term on its annotated tokens.** -/
theorem cutATok_drop_encTyped (vals : List RT.Perms) (hC : DCtx.Fits (PT, lensOf PT, vals) DT) (tab : List (H × H))
    (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ) (k : ℕ) :
    cutATok T un (EvenProg.termDropProgram RT).run (PT, lensOf PT, vals) tab (encTyped T un tab σ) k =
      encTyped T un tab (pruneSel PT (DecoSel.drop PT DT k σ)) := by
  unfold cutATok
  rw [map_fst_encTyped, EvenProg.termDropProgram_run DT (PT, lensOf PT, vals) hC σ hσ k]
  simp only [encTyped, tokens_pruneSel, List.map_map]
  rfl

end Tokens

/-! ## The table of the typed program -/

section TypedTable

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (un : Fin RT.letters → Fin R₀.letters) (X : CompressedExpansion R₀.signature)
  (tl : Letter → H → Letter) (P : DecoProgram) (DT : DecoReading RT)
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hlo : ∀ x l, DT.lo (tl x l) = T.lo l (X.letterOf x)) (hunlo : ∀ l a, un (T.lo l a) = a)

/-- The node of a typed address is its node component. -/
theorem addrNode_typedAddr (i : ℕ) (μ : H) : addrNode H (typedAddr i μ) = i := by
  unfold addrNode typedAddr
  have hN : 0 < Fintype.card H := Fintype.card_pos
  have he := (Fintype.equivFin H μ).isLt
  rw [show 1 + (i * Fintype.card H + ↑(Fintype.equivFin H μ)) - 1 = ↑(Fintype.equivFin H μ) + i * Fintype.card H by
    omega, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt he, Nat.zero_add]

include hmate hdual hlo hunlo in
/-- **The table of the permutations of the words of the untyped program reads every reference of the typed
program.** -/
theorem tabReads_typed :
    TabReads T un (typedDecoProgram T X.letterOf tl P) DT (wordPermTable T X (eraseDecorated P)) := by
  intro a m b
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [den_ref_typed_zero]
    simp [tokPermA, refTok, selPerm]
  · obtain ⟨i, μ, rfl⟩ : ∃ i μ, a = typedAddr i μ := ⟨_, _, (typedAddr_addrLift (H := H) ha).symm⟩
    rw [selPerm_den_typedAddr T un X.letterOf tl P DT hmate hdual hlo hunlo]
    have h0 : typedAddr i μ ≠ 0 := (typedAddr_pos i μ).ne'
    simp only [tokPermA, refTok, ↓reduceIte, h0, addrNode_typedAddr, wordPermTable_getD, ← word_eraseDecorated,
      one_ne_zero]
    cases b
    · simp [wordPermPair, portLetters, decoWordAt, WordNode.dualWord, List.map_reverse, List.map_map,
        Function.comp_def, DecoLetter.dual]
    · simp [wordPermPair, portLetters, decoWordAt]

end TypedTable

end SymPlGH.Record.Direct
