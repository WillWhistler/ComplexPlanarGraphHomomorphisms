module

public import SymPlGH.Even.Direct.TD.TDOracleMerge

/-!
# The typed oracle on two programs with the same words

Lemmas 14.23 and 14.34 (the compilation reads its
words at addresses of a compressed program carrying the same decorated words), at the typed datum of
Lemmas 14.24 and 14.37.

The typing of a node and the data of its letters read the node only through its word: two nodes of two programs with
one word are typed by the same twists (`typesNode_congr_word`, `typesPort_congr_word`) and give data reading the same
letters (`segData_sameDatum`). So terms reading the same words on two programs (`TermsAlong`) have data reading the same
letters and are typed together (`selDataM_of_termsAlong`, `typedSelM_of_termsAlong`); a stretch of two nodes with one
word, read along one path at lifts running along it, gives data reading the same letters however the two programs
build the node (`selDataM_refSliceM_sameDatum`); and so does the value of a key with its rails put back, its pieces
moved to nodes with the same words (`selDataM_mergeKey_sameDatum`). Two typed values whose data read the same letters
select the same word (`den_typedSelL_eq_of_data`). A typing read off two starts with the same sorts is one typing
(`typesNode_congr_start`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Starts with the same sorts -/

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tw : ℕ → H)

end Starts

/-! ## Nodes with the same words -/

section Words

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **Two nodes with one word are typed by the same twists** (Lemma 14.37): the typing of a node reads its
typed letters with their labels and the twists of their decorations, which are those of its word. -/
theorem typesNode_congr_word (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) {P P' : DecoProgram} {i i' : ℕ}
    (hw : P.word i = P'.word i') (u : H) :
    TypesNode T lo st (fun h => (pv h).right) P i u ↔ TypesNode T lo st (fun h => (pv h).right) P' i' u := by
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have key : ∀ (Q : DecoProgram) (j : ℕ), TypesNode T lo st (fun h => (pv h).right) Q j u ↔
      ∀ p ∈ (typedDecoWord T lo tl Q j 1).map (fun t => (DecoLetter.erase t, decoPair hτ pv Q t)),
        RT.letterSort (T.lo ((st p.1.2).1 * (u * p.2.right)⁻¹) (st p.1.2).2) = RT.letterSort (loT p.1.1) := by
    intro Q j
    rw [typesNode_iff st _ hsortR hlo hsd Q j u, List.forall_mem_map]
    refine forall₂_congr fun t _ => ?_
    rw [decoPair_right]
    exact Iff.rfl
  rw [key P i, key P' i', map_decoPair_typedDecoWord hτ pv hmate hdual P i 1,
    map_decoPair_typedDecoWord hτ pv hmate hdual P' i' 1, hw]

/-- **Two ports of nodes with one word are typed by the same twists.** -/
theorem typesPort_congr_word (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) {P P' : DecoProgram} {i i' : ℕ}
    (hw : P.word i = P'.word i') (b : Bool) (u : H) :
    TypesPort T lo st (fun h => (pv h).right) P (i, b) u ↔ TypesPort T lo st (fun h => (pv h).right) P' (i', b) u := by
  cases b
  · simp only [TypesPort, Bool.false_eq_true, ↓reduceIte]
    rw [hw]
    exact typesNode_congr_word hτ pv st hpos hlo hmate hdual hsd hw _
  · simp only [TypesPort, ↓reduceIte]
    exact typesNode_congr_word hτ pv st hpos hlo hmate hdual hsd hw u

omit [Fintype H] in
/-- A datum reads the same letter as itself. -/
theorem sameDatum_refl : ∀ d : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H), SameDatum hτ (loT := loT) d d
  | .inl _ => ⟨rfl, rfl, rfl⟩
  | .inr _ => rfl

omit [Fintype H] in
/-- Reading the same letter is symmetric. -/
theorem sameDatum_symm : ∀ {d d' : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)},
    SameDatum hτ (loT := loT) d d' → SameDatum hτ (loT := loT) d' d
  | .inl _, .inl _, h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | .inr _, .inr _, h => Eq.symm h
  | .inl _, .inr _, h => h.elim
  | .inr _, .inl _, h => h.elim

/-- **The data of two ports of nodes with one word read the same letters**, under any member from any lift. -/
theorem segData_sameDatum (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {P P' : DecoProgram} {j j' : ℕ}
    (hw : P.word j = P'.word j') (b : Bool) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (l : H) :
    List.Forall₂ (SameDatum hτ (loT := loT)) (segData hτ pv lo tl P j b x l) (segData hτ pv lo tl P' j' b x l) := by
  apply forall₂_sameDatum_of_map_eraseDatum
  rw [map_eraseDatum_segData hτ pv lo tl P hmate hdual, map_eraseDatum_segData hτ pv lo tl P' hmate hdual]
  simp only [decoWordAt, hw]

end Words

/-! ## Terms reading the same words -/

section Along

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **Two terms reading the same words on two programs**: one explicit word, references with one member and one
orientation to nodes with one word, repeated references alike, and concatenations of such terms. -/
inductive TermsAlong (P P' : DecoProgram) {M : Type} : DecoSel R₀ M → DecoSel R₀ M → Prop
  | lit (s : SelWord R₀) : TermsAlong P P' (.lit s) (.lit s)
  | ref {j j' : ℕ} (x : M) (b : Bool) (hw : P.word j = P'.word j') : TermsAlong P P' (.ref j x b) (.ref j' x b)
  | cat {x y x' y' : DecoSel R₀ M} : TermsAlong P P' x x' → TermsAlong P P' y y' →
      TermsAlong P P' (.cat x y) (.cat x' y')
  | dupRef (s : Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) {j j' : ℕ} (x : M) (b : Bool)
      (hw : P.word j = P'.word j') : TermsAlong P P' (.dupRef s j x b) (.dupRef s j' x b)

variable {P P' : DecoProgram}

/-- **Two terms reading the same words read the same letters.** -/
theorem decoSelLetters_of_termsAlong (lo : Letter → Fin R₀.letters) {M : Type} {σ σ' : DecoSel R₀ M}
    (h : TermsAlong P P' σ σ') : decoSelLetters lo P σ = decoSelLetters lo P' σ' := by
  induction h with
  | lit => rfl
  | ref _ _ hw => simp only [decoSelLetters, decoWordAt, hw]
  | cat _ _ ihx ihy => simp only [decoSelLetters, ihx, ihy]
  | dupRef => rfl

/-- **A term placed after two programs with a standalone program after each reads the same words on both.** -/
theorem termsAlong_shiftRefs (P₁ P₂ Q : DecoProgram) {M : Type} :
    ∀ σ : DecoSel R₀ M, TermsAlong (P₁ ++ Q.shiftRefs P₁.length) (P₂ ++ Q.shiftRefs P₂.length)
      (σ.shiftRefs P₁.length) (σ.shiftRefs P₂.length)
  | .lit s => .lit s
  | .ref i x b => .ref x b (by
      rw [Nat.add_comm i P₁.length, Nat.add_comm i P₂.length, DecoProgram.word_append_shiftRefs,
        DecoProgram.word_append_shiftRefs])
  | .cat x y => .cat (termsAlong_shiftRefs P₁ P₂ Q x) (termsAlong_shiftRefs P₁ P₂ Q y)
  | .dupRef s i x b => .dupRef s x b (by
      rw [Nat.add_comm i P₁.length, Nat.add_comm i P₂.length, DecoProgram.word_append_shiftRefs,
        DecoProgram.word_append_shiftRefs])

end Along

section AlongData

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {P P' : DecoProgram}

omit [Fintype H] in
/-- **The lift of a reference is the same on two nodes with one word.** -/
theorem refLiftL_congr_word {j j' : ℕ} (hw : P.word j = P'.word j') (b : Bool) (ls : List H) :
    refLiftL P j b ls = refLiftL P' j' b ls := by
  have hd : decoWordAt P j b = decoWordAt P' j' b := by simp only [decoWordAt, hw]
  unfold refLiftL
  rw [hd]

/-- **Terms reading the same words have data reading the same letters**, at every list of lifts. -/
theorem selDataM_of_termsAlong (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : TermsAlong P P' σ σ') :
    ∀ ls : List H, List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P σ ls)
      (selDataM hτ pv lo tl P' σ' ls) := by
  induction h with
  | lit =>
      intro ls
      simp only [selDataM]
      exact List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d
  | ref x b hw =>
      intro ls
      simp only [selDataM]
      rw [refLiftL_congr_word hw b ls]
      exact segData_sameDatum hτ pv hmate hdual hw b x _
  | cat hx _ ihx ihy =>
      intro ls
      simp only [selDataM]
      rw [decoSelLetters_of_termsAlong lo hx]
      exact List.rel_append (ihx ls) (ihy _)
  | dupRef => exact fun _ => List.Forall₂.nil

/-- **Terms reading the same words are typed together**, at every list of lifts. -/
theorem typedSelM_of_termsAlong (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : TermsAlong P P' σ σ') :
    ∀ ls : List H, TypedSelM hτ pv lo P st σ ls ↔ TypedSelM hτ pv lo P' st σ' ls := by
  induction h with
  | lit => exact fun _ => Iff.rfl
  | @ref j j' _ b hw =>
      intro ls
      have hlen : (decoWordAt P j b).length = (decoWordAt P' j' b).length := by simp only [decoWordAt, hw]
      simp only [TypedSelM]
      rw [hlen, typesPort_congr_word hτ pv st hpos hlo hmate hdual hsd hw b]
  | cat hx _ ihx ihy =>
      intro ls
      simp only [TypedSelM]
      rw [decoSelLetters_of_termsAlong lo hx, ihx ls, ihy]
  | dupRef => exact fun _ => Iff.rfl

end AlongData

/-! ## Stretches of nodes with the same words -/

section Stretches

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

omit [Fintype H] in
/-- **The letters of a stretch read along one path are the letters of the node between its places.** -/
theorem letters_expandM_refSliceM (P : DecoProgram) (w : ℕ) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (b : Bool)
    (s e : ℕ) : (expandM P (refSliceM (R := R₀) P pv w x b s e)).map (fun p => lo p.1.1) =
      (((((decoWordAt P w b).map Prod.fst).map lo).drop s).take (e - s)) := by
  rw [← map_letter_letterValue pv lo, expandM_refSliceM]
  simp only [List.map_take, List.map_drop, List.map_map]
  rfl

omit [Fintype H] in
/-- **The letters of a stretch read along one path**, as letters of a term. -/
theorem decoSelLetters_refSliceM (P : DecoProgram) (w : ℕ) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (b : Bool)
    (s e : ℕ) : decoSelLetters lo P (refSliceM (R := R₀) P pv w x b s e) =
      (((((decoWordAt P w b).map Prod.fst).map lo).drop s).take (e - s)) := by
  rw [decoSelLetters_eq_expandM P lo _ (pathTerm_refSliceM P pv w x b s e), letters_expandM_refSliceM hτ pv]

omit [Fintype H] in
/-- **Stretches of two nodes with one word read along one path read the same letters.** -/
theorem decoSelLetters_refSliceM_congr {P P' : DecoProgram} {w w' : ℕ} (hw : P.word w = P'.word w')
    (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (b : Bool) (s e : ℕ) :
    decoSelLetters lo P (refSliceM (R := R₀) P pv w x b s e) =
      decoSelLetters lo P' (refSliceM (R := R₀) P' pv w' x b s e) := by
  rw [decoSelLetters_refSliceM hτ pv, decoSelLetters_refSliceM hτ pv]
  simp only [decoWordAt, hw]

/-- **A stretch of two nodes with one word, read along one path at lifts running along it, gives data reading the same
letters on both programs** (Lemmas 14.34 and 14.37 at the typed datum), however the two programs build the
node: the data of
both are the typed letters of the stretch at their running lifts, at their values. -/
theorem selDataM_refSliceM_sameDatum (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {P P' : DecoProgram} {w w' : ℕ}
    (hw : P.word w = P'.word w') (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (b : Bool) (s e : ℕ) (ls : List H)
    (hls : RunsAlong T ls (((((decoWordAt P w b).map Prod.fst).map lo).drop s).take (e - s))) :
    List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P (refSliceM P pv w x b s e) ls)
      (selDataM hτ pv lo tl P' (refSliceM P' pv w' x b s e) ls) := by
  have hd : decoWordAt P w b = decoWordAt P' w' b := by simp only [decoWordAt, hw]
  apply forall₂_sameDatum_of_map_eraseDatum
  rw [map_eraseDatum_selDataM_path hτ pv lo tl P hmate hdual _ ls (pathTerm_refSliceM P pv w x b s e)
      (by rw [letters_expandM_refSliceM hτ pv]; exact hls),
    map_eraseDatum_selDataM_path hτ pv lo tl P' hmate hdual _ ls (pathTerm_refSliceM P' pv w' x b s e)
      (by rw [letters_expandM_refSliceM hτ pv, ← hd]; exact hls),
    expandM_refSliceM, expandM_refSliceM, hd]

end Stretches

/-! ## The values of the keys with their pieces moved -/

section WholeStretch

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G]

end WholeStretch

section Pieces

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A piece moved to other nodes**: an explicit word as itself, a stretch at the moved node. -/
def movePiece (ψ : ℕ → ℕ) : KeyPiece R₀ → KeyPiece R₀
  | .inl s => .inl s
  | .inr (w, b, s, e, p) => .inr (ψ w, b, s, e, p)

/-- **The pieces are moved to nodes with the same words.** -/
def PiecesMoved (P P' : DecoProgram) (ψ : ℕ → ℕ) (pieces : List (KeyPiece R₀)) : Prop :=
  ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces → P.word w = P'.word (ψ w)

variable {RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (lo : Letter → Fin R₀.letters)
  (P : DecoProgram)

end Pieces

section Merged

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {P P' : DecoProgram} (ψ : ℕ → ℕ)

/-- A stretch of a node carries a letter off the rails on a node with the same word exactly when it does. -/
theorem offIn_congr_word {w w' : ℕ} (hw : P.word w = P'.word w') (rail : Letter → Bool) (b : Bool) (s e : ℕ) :
    offIn P rail w b s e = offIn P' rail w' b s e := by
  simp only [offIn, decoWordAt, hw]

/-- A stretch of a node carries a rail on a node with the same word exactly when it does. -/
theorem railIn_congr_word {w w' : ℕ} (hw : P.word w = P'.word w') (rail : Letter → Bool) (b : Bool) (s e : ℕ) :
    railIn P rail w b s e = railIn P' rail w' b s e := by
  simp only [railIn, decoWordAt, hw]

/-- **Moved pieces carry the rails they carried.** -/
theorem any_pieceHasRail_movePiece (rail : Letter → Bool) :
    ∀ pieces : List (KeyPiece R₀), PiecesMoved P P' ψ pieces →
      (pieces.map (movePiece ψ)).any (pieceHasRail P' rail) = pieces.any (pieceHasRail P rail)
  | [], _ => rfl
  | .inl _ :: _, _ => by
      simp only [List.map_cons, List.any_cons, movePiece, pieceHasRail, Bool.true_or]
  | .inr (w, b, s, e, p) :: rest, h => by
      have hw := h w b s e p List.mem_cons_self
      have hr := any_pieceHasRail_movePiece rail rest fun w' b' s' e' p' hm =>
        h w' b' s' e' p' (List.mem_cons_of_mem _ hm)
      simp only [List.map_cons, List.any_cons, movePiece, pieceHasRail, hr]
      rw [railIn_congr_word hw]

omit [Fintype H] in
/-- Running along a concatenation runs along its first part. -/
theorem runsAlong_append_left {ls : List H} {u v : List (Fin R₀.letters)} (h : RunsAlong T ls (u ++ v)) :
    RunsAlong T ls u := by
  intro k hk
  have := h k (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length (by omega)] at this

omit [Fintype H] in
/-- Running along a concatenation runs along its second part. -/
theorem runsAlong_append_right {ls : List H} {u v : List (Fin R₀.letters)} (h : RunsAlong T ls (u ++ v)) :
    RunsAlong T (ls.drop u.length) v := by
  intro k hk
  have h1 := h (u.length + k) (by rw [List.length_append]; omega)
  have h0 := h u.length (by rw [List.length_append]; omega)
  rw [List.take_append, wordPerm_append, Nat.add_sub_cancel_left,
    List.take_of_length_le (by omega : u.length ≤ u.length + k)] at h1
  rw [List.take_left' rfl] at h0
  rw [getD_drop_list, headD_eq_getD_zero, getD_drop_list, Nat.add_zero, h1, h0, mul_assoc]

/-- **The references of the parts of two compact values read the same words**: at every part both are references or
neither, with one member and one orientation, on nodes with one word. -/
def RefsAlong (P P' : DecoProgram) (σ σ' : DecoSel R₀ ℕ) : Prop :=
  ∀ i, Option.Rel (fun r r' : ℕ × ℕ × Bool => P.word r.1 = P'.word r'.1 ∧ r.2 = r'.2) (leafRef σ i) (leafRef σ' i)

/-- **A block of a stretch moved to a node with the same word gives data reading the same letters**, at lifts running
along its letters, its part read on nodes with one word. -/
theorem selDataM_blockTerm_moved (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {σ σ' : DecoSel R₀ ℕ}
    (hσ : RefsAlong P P' σ σ') {w : ℕ} (hw : P.word w = P'.word (ψ w)) (b : Bool) (p : Option ℕ)
    (blk : Bool × ℕ × ℕ × ℕ) (ls : List H) (hls : RunsAlong T ls (decoSelLetters lo P (blockTerm P pv σ w b p blk))) :
    List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P (blockTerm P pv σ w b p blk) ls)
        (selDataM hτ pv lo tl P' (blockTerm P' pv σ' (ψ w) b p blk) ls) ∧
      decoSelLetters lo P' (blockTerm P' pv σ' (ψ w) b p blk) = decoSelLetters lo P (blockTerm P pv σ w b p blk) := by
  obtain ⟨f, x, n, k⟩ := blk
  have hr : Option.Rel (fun r r' : ℕ × ℕ × Bool => P.word r.1 = P'.word r'.1 ∧ r.2 = r'.2)
      (p.bind (leafRef σ)) (p.bind (leafRef σ')) := by
    cases p with
    | none => exact Option.Rel.none
    | some i => exact hσ i
  cases f with
  | true =>
      simp only [blockTerm] at hls ⊢
      rw [decoSelLetters_refSliceM hτ pv] at hls
      exact ⟨selDataM_refSliceM_sameDatum hτ pv hmate hdual hw _ b x (x + n) ls hls,
        (decoSelLetters_refSliceM_congr hτ pv hw _ b x (x + n)).symm⟩
  | false =>
      simp only [blockTerm] at hls ⊢
      generalize p.bind (leafRef σ) = A at hr hls ⊢
      generalize p.bind (leafRef σ') = B at hr ⊢
      cases hr with
      | none =>
          rw [decoSelLetters_refSliceM hτ pv] at hls
          exact ⟨selDataM_refSliceM_sameDatum hτ pv hmate hdual hw _ b x (x + n) ls hls,
            (decoSelLetters_refSliceM_congr hτ pv hw _ b x (x + n)).symm⟩
      | some h =>
          rename_i a a'
          obtain ⟨j, m, b'⟩ := a
          obtain ⟨j', m', b''⟩ := a'
          obtain ⟨hwj, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          simp only at hls ⊢
          rw [decoSelLetters_refSliceM hτ pv] at hls
          exact ⟨selDataM_refSliceM_sameDatum hτ pv hmate hdual hwj _ b' k (k + n) ls hls,
            (decoSelLetters_refSliceM_congr hτ pv hwj _ b' k (k + n)).symm⟩

/-- **The blocks of a stretch moved to a node with the same word give data reading the same letters**, at lifts
running along their letters. -/
theorem selDataM_blocks_moved (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {σ σ' : DecoSel R₀ ℕ}
    (hσ : RefsAlong P P' σ σ') {w : ℕ} (hw : P.word w = P'.word (ψ w)) (b : Bool) (p : Option ℕ) :
    ∀ (blks : List (Bool × ℕ × ℕ × ℕ)) (ls : List H),
      RunsAlong T ls (decoSelLetters lo P (catTerms (blks.map (blockTerm P pv σ w b p)))) →
      List.Forall₂ (SameDatum hτ (loT := loT))
          (selDataM hτ pv lo tl P (catTerms (blks.map (blockTerm P pv σ w b p))) ls)
          (selDataM hτ pv lo tl P' (catTerms (blks.map (blockTerm P' pv σ' (ψ w) b p))) ls) ∧
        decoSelLetters lo P' (catTerms (blks.map (blockTerm P' pv σ' (ψ w) b p))) =
          decoSelLetters lo P (catTerms (blks.map (blockTerm P pv σ w b p)))
  | [], _, _ => by
      simp only [List.map_nil, catTerms, selDataM, decoSelLetters]
      exact ⟨List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d, trivial⟩
  | blk :: blks, ls, h => by
      simp only [List.map_cons, catTerms, selDataM, decoSelLetters] at h ⊢
      obtain ⟨h1, h2⟩ := selDataM_blockTerm_moved hτ pv ψ hmate hdual hσ hw b p blk ls (runsAlong_append_left h)
      obtain ⟨h3, h4⟩ := selDataM_blocks_moved hmate hdual hσ hw b p blks _ (runsAlong_append_right h)
      rw [h2]
      exact ⟨List.rel_append h1 h3, by rw [h4]⟩

/-- **The pieces of a key moved to nodes with the same words give data reading the same letters**, at lifts running
along their letters, the parts of the two compact values read on nodes with one word. -/
theorem selDataM_catTerms_movePiece (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (rail : Letter → Bool)
    {σ σ' : DecoSel R₀ ℕ} (hσ : RefsAlong P P' σ σ') :
    ∀ (pieces : List (KeyPiece R₀)) (ls : List H), PiecesMoved P P' ψ pieces →
      RunsAlong T ls (decoSelLetters lo P (catTerms (pieces.map (pieceTerm P pv rail σ)))) →
      List.Forall₂ (SameDatum hτ (loT := loT))
          (selDataM hτ pv lo tl P (catTerms (pieces.map (pieceTerm P pv rail σ))) ls)
          (selDataM hτ pv lo tl P' (catTerms ((pieces.map (movePiece ψ)).map (pieceTerm P' pv rail σ'))) ls) ∧
        decoSelLetters lo P' (catTerms ((pieces.map (movePiece ψ)).map (pieceTerm P' pv rail σ'))) =
          decoSelLetters lo P (catTerms (pieces.map (pieceTerm P pv rail σ)))
  | [], _, _, _ => by
      simp only [List.map_nil, catTerms, selDataM, decoSelLetters]
      exact ⟨List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d, trivial⟩
  | .inl s :: rest, ls, hmv, h => by
      have hmv' : PiecesMoved P P' ψ rest := fun w b s e p h => hmv w b s e p (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, catTerms, selDataM, movePiece, pieceTerm, decoSelLetters] at h ⊢
      obtain ⟨h3, h4⟩ := selDataM_catTerms_movePiece hmate hdual rail hσ rest _ hmv' (runsAlong_append_right h)
      exact ⟨List.rel_append (List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d) h3, by rw [h4]⟩
  | .inr (w, b, s, e, p) :: rest, ls, hmv, h => by
      have hw := hmv w b s e p List.mem_cons_self
      have hmv' : PiecesMoved P P' ψ rest := fun w b s e p h => hmv w b s e p (List.mem_cons_of_mem _ h)
      have hd : decoWordAt P' (ψ w) b = decoWordAt P w b := by simp only [decoWordAt, hw]
      simp only [List.map_cons, catTerms, selDataM, movePiece, pieceTerm, decoSelLetters, hd] at h ⊢
      obtain ⟨h1, h2⟩ := selDataM_blocks_moved hτ pv ψ hmate hdual hσ hw b p _ ls (runsAlong_append_left h)
      obtain ⟨h3, h4⟩ := selDataM_catTerms_movePiece hmate hdual rail hσ rest _ hmv' (runsAlong_append_right h)
      rw [h2]
      exact ⟨List.rel_append h1 h3, by rw [h4]⟩

/-- **The value of a key with its rails put back, its pieces moved to nodes with the same words, gives data reading the
same letters** (Lemmas 14.34, 14.36 and 14.37 at the typed datum): at lifts running along its letters, when the
compact
values read the same words and their parts are read on nodes with one word. -/
theorem selDataM_mergeKey_sameDatum (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (rail : Letter → Bool)
    {σ σ' : DecoSel R₀ ℕ} (hσ : TermsAlong P P' (σ.map pv) (σ'.map pv)) (hr : RefsAlong P P' σ σ')
    (pieces : List (KeyPiece R₀)) (ls : List H) (hmv : PiecesMoved P P' ψ pieces)
    (hrun : RunsAlong T ls (decoSelLetters lo P (mergeKey P pv rail σ pieces))) :
    List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P (mergeKey P pv rail σ pieces) ls)
      (selDataM hτ pv lo tl P' (mergeKey P' pv rail σ' (pieces.map (movePiece ψ))) ls) := by
  unfold mergeKey at hrun ⊢
  rw [any_pieceHasRail_movePiece ψ rail pieces hmv]
  split_ifs at hrun ⊢
  · exact (selDataM_catTerms_movePiece hτ pv ψ hmate hdual rail hr pieces ls hmv hrun).1
  · exact selDataM_of_termsAlong hτ pv hmate hdual hσ ls

end Merged

/-! ## The selected words -/

section Dens

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **Two typed values whose data read the same letters select the same word** (Lemma 14.37 at the typed datum,
Lemmas 14.34 and 14.37), on two programs read with their own lifts of the nodes: each selected letter is the
letter at
its datum. -/
theorem den_typedSelL_eq_of_data (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls : List H} (hσ : TypedSelM hτ pv lo P st σ ls)
    (hσ' : TypedSelM hτ pv lo P' st σ' ls)
    (hd : List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P σ ls) (selDataM hτ pv lo tl P' σ' ls)) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) :=
  eq_of_data hτ st D₀ untyped
    (den_typedSelM_slotAtD hτ pv lo tl P' st hpos hlo hdual hsd D₀ untyped hcount κ' hκ' σ' ls hσ')
    (den_typedSelM_slotAtD hτ pv lo tl P st hpos hlo hdual hsd D₀ untyped hcount κ hκ σ ls hσ)
    (hd.flip.imp fun _ _ h => sameDatum_symm hτ h)

end Dens

/-! ## The compact programs over two programs -/

section Compact

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- The parts of a term with its references moved are its parts moved. -/
theorem partsOf_shiftRefs {M : Type} (n : ℕ) :
    ∀ σ : DecoSel R₀ M, partsOf (σ.shiftRefs n) = (partsOf σ).map (DecoSel.shiftRefs n)
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by
      simp only [DecoSel.shiftRefs, partsOf, partsOf_shiftRefs n x, partsOf_shiftRefs n y, List.map_append]
  | .dupRef _ _ _ _ => rfl

/-- **A compact value placed after two programs reads the same words on both.** -/
theorem termsAlong_compactValue (S : SharedPositions R₀) (P₀ Pc : DecoProgram) {G : Type} (dv : ℕ → G)
    (o : Option (DecoSel R₀ ℕ)) :
    TermsAlong (compactProg S P₀) (compactProg S Pc) (((o.map (DecoSel.shiftRefs P₀.length)).getD (.lit [])).map dv)
      (((o.map (DecoSel.shiftRefs Pc.length)).getD (.lit [])).map dv) := by
  cases o with
  | none => exact .lit []
  | some σ =>
      simp only [Option.map_some, Option.getD_some]
      rw [DecoSel.map_shiftRefs, DecoSel.map_shiftRefs]
      exact termsAlong_shiftRefs P₀ Pc S.extra (σ.map dv)

/-- The references of the parts of a term with its references moved are its references moved. -/
theorem leafRef_shiftRefs (n : ℕ) (σ : DecoSel R₀ ℕ) (i : ℕ) :
    leafRef (σ.shiftRefs n) i = (leafRef σ i).map fun r => (r.1 + n, r.2) := by
  unfold leafRef
  rw [partsOf_shiftRefs, List.getElem?_map]
  cases (partsOf σ)[i]? with
  | none => rfl
  | some τ => cases τ <;> rfl

/-- **The parts of a compact value placed after two programs are read on nodes with one word.** -/
theorem refsAlong_compactValue (S : SharedPositions R₀) (P₀ Pc : DecoProgram) (o : Option (DecoSel R₀ ℕ)) :
    RefsAlong (compactProg S P₀) (compactProg S Pc) ((o.map (DecoSel.shiftRefs P₀.length)).getD (.lit []))
      ((o.map (DecoSel.shiftRefs Pc.length)).getD (.lit [])) := by
  intro i
  cases o with
  | none =>
      have h : leafRef (R₀ := R₀) (.lit []) i = none := by
        unfold leafRef
        cases i <;> rfl
      simp only [Option.map_none, Option.getD_none, h]
      exact Option.Rel.none
  | some σ =>
      simp only [Option.map_some, Option.getD_some, leafRef_shiftRefs]
      cases leafRef σ i with
      | none => exact Option.Rel.none
      | some r =>
          refine Option.Rel.some ⟨?_, rfl⟩
          simp only [compactProg]
          rw [Nat.add_comm r.1 P₀.length, Nat.add_comm r.1 Pc.length, DecoProgram.word_append_shiftRefs,
            DecoProgram.word_append_shiftRefs]

/-- **Pieces at nodes of a program moved to nodes of a second program with the same words** stay so with the same
standalone program placed after both. -/
theorem piecesMoved_compactProg (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (ψ : ℕ → ℕ)
    (pieces : List (KeyPiece R₀))
    (h : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w) :
    PiecesMoved (compactProg S P₀) (compactProg S Pc) ψ pieces := by
  intro w b s e p hm
  obtain ⟨hw, hψ, hword⟩ := h w b s e p hm
  simp only [compactProg]
  rw [DecoProgram.word_append _ _ hw, DecoProgram.word_append _ _ hψ, hword]

end Compact

section CompactMerged

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

end CompactMerged

end SymPlGH.Record.Direct
