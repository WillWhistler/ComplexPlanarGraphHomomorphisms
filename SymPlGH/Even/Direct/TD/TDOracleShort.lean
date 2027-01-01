module

public import SymPlGH.Even.Direct.Route.RouteMergedRailLifts

/-!
# The merged values of keys with short stretches over two programs

Lemmas 14.34, 14.36 and 14.37 at the typed datum (Lemmas 14.24, 14.34 and 14.37).

The value of a key with its rails put back, its pieces moved to nodes with the same words, gives data reading the same
letters at lifts running along its letters (`selDataM_mergeKey_sameDatum`). When every stretch of its pieces has at
most one letter (`PiecesShort`) the lifts need not run along the whole value: every block of a stretch has at most one
letter (`length_decoSelLetters_blockTerm_le`, `length_le_of_mem_railBlocks`), and a word of at most one letter is run
along at any lifts (`runsAlong_of_length_le_one`), so the data agree block by block (`selDataM_mergeKey_sameDatum_or`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Short

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The stretches of the pieces of a key have at most one letter.** -/
def PiecesShort (lo : Letter → Fin R₀.letters) (P : DecoProgram) (pieces : List (KeyPiece R₀)) : Prop :=
  ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces → (pieceLetters lo P (.inr (w, b, s, e, p))).length ≤ 1

/-- Short pieces of a list headed by `q` are short for the rest. -/
theorem piecesShort_tail {lo : Letter → Fin R₀.letters} {P : DecoProgram} {q : KeyPiece R₀}
    {rest : List (KeyPiece R₀)} (h : PiecesShort lo P (q :: rest)) : PiecesShort lo P rest :=
  fun w b s e p hm => h w b s e p (List.mem_cons_of_mem _ hm)

variable {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **A block reads at most as many letters as its length.** -/
theorem length_decoSelLetters_blockTerm_le (lo : Letter → Fin R₀.letters) (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool)
    (p : Option ℕ) (blk : Bool × ℕ × ℕ × ℕ) :
    (decoSelLetters lo P (blockTerm P dv τ w b p blk)).length ≤ blk.2.2.1 := by
  obtain ⟨f, x, n, k⟩ := blk
  cases f with
  | true =>
      simp only [blockTerm]
      rw [decoSelLetters_refSliceM_of P dv lo, List.length_take, Nat.add_sub_cancel_left]
      exact Nat.min_le_left _ _
  | false =>
      simp only [blockTerm]
      cases p.bind (leafRef τ) with
      | none =>
          simp only
          rw [decoSelLetters_refSliceM_of P dv lo, List.length_take, Nat.add_sub_cancel_left]
          exact Nat.min_le_left _ _
      | some t =>
          obtain ⟨j, m, b'⟩ := t
          simp only
          rw [decoSelLetters_refSliceM_of P dv lo, List.length_take, Nat.add_sub_cancel_left]
          exact Nat.min_le_left _ _

/-- **A block of a stretch of at most one letter reads at most one letter.** -/
theorem length_decoSelLetters_blockTerm_le_one (lo : Letter → Fin R₀.letters) (rail : Letter → Bool)
    (τ : DecoSel R₀ ℕ) {w : ℕ} {b : Bool} {s e : ℕ} (p : Option ℕ)
    (hs : (pieceLetters lo P (.inr (w, b, s, e, p) : KeyPiece R₀)).length ≤ 1) {blk : Bool × ℕ × ℕ × ℕ}
    (hb : blk ∈ railBlocks rail (decoWordAt P w b) s e) :
    (decoSelLetters lo P (blockTerm P dv τ w b p blk)).length ≤ 1 := by
  have h1 := length_decoSelLetters_blockTerm_le P dv lo τ w b p blk
  have h2 := length_le_of_mem_railBlocks rail (decoWordAt P w b) s e blk hb
  have h3 : ((((decoWordAt P w b).drop s).take (e - s))).length =
      (pieceLetters lo P (.inr (w, b, s, e, p) : KeyPiece R₀)).length := by
    simp only [pieceLetters, List.length_take, List.length_drop, List.length_map]
  omega

end Short

section Merged

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {P P' : DecoProgram} (ψ : ℕ → ℕ)

/-- **The blocks of a stretch moved to a node with the same word give data reading the same letters** when every block
reads at most one letter, at any lifts. -/
theorem selDataM_blocks_moved_short (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {σ σ' : DecoSel R₀ ℕ}
    (hσ : RefsAlong P P' σ σ') {w : ℕ} (hw : P.word w = P'.word (ψ w)) (b : Bool) (p : Option ℕ) :
    ∀ (blks : List (Bool × ℕ × ℕ × ℕ)) (ls : List H),
      (∀ blk ∈ blks, (decoSelLetters lo P (blockTerm P pv σ w b p blk)).length ≤ 1) →
      List.Forall₂ (SameDatum hτ (loT := loT))
          (selDataM hτ pv lo tl P (catTerms (blks.map (blockTerm P pv σ w b p))) ls)
          (selDataM hτ pv lo tl P' (catTerms (blks.map (blockTerm P' pv σ' (ψ w) b p))) ls) ∧
        decoSelLetters lo P' (catTerms (blks.map (blockTerm P' pv σ' (ψ w) b p))) =
          decoSelLetters lo P (catTerms (blks.map (blockTerm P pv σ w b p)))
  | [], _, _ => by
      simp only [List.map_nil, catTerms, selDataM, decoSelLetters]
      exact ⟨List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d, trivial⟩
  | blk :: blks, ls, h => by
      simp only [List.map_cons, catTerms, selDataM, decoSelLetters]
      obtain ⟨h1, h2⟩ := selDataM_blockTerm_moved hτ pv ψ hmate hdual hσ hw b p blk ls
        (runsAlong_of_length_le_one T ls (h blk List.mem_cons_self))
      obtain ⟨h3, h4⟩ := selDataM_blocks_moved_short hmate hdual hσ hw b p blks _
        fun blk' hb => h blk' (List.mem_cons_of_mem _ hb)
      rw [h2]
      exact ⟨List.rel_append h1 h3, by rw [h4]⟩

/-- **The pieces of a key moved to nodes with the same words give data reading the same letters** when every stretch of
the pieces has at most one letter, at any lifts. -/
theorem selDataM_catTerms_movePiece_short (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (rail : Letter → Bool)
    {σ σ' : DecoSel R₀ ℕ} (hσ : RefsAlong P P' σ σ') :
    ∀ (pieces : List (KeyPiece R₀)) (ls : List H), PiecesMoved P P' ψ pieces → PiecesShort lo P pieces →
      List.Forall₂ (SameDatum hτ (loT := loT))
          (selDataM hτ pv lo tl P (catTerms (pieces.map (pieceTerm P pv rail σ))) ls)
          (selDataM hτ pv lo tl P' (catTerms ((pieces.map (movePiece ψ)).map (pieceTerm P' pv rail σ'))) ls) ∧
        decoSelLetters lo P' (catTerms ((pieces.map (movePiece ψ)).map (pieceTerm P' pv rail σ'))) =
          decoSelLetters lo P (catTerms (pieces.map (pieceTerm P pv rail σ)))
  | [], _, _, _ => by
      simp only [List.map_nil, catTerms, selDataM, decoSelLetters]
      exact ⟨List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d, trivial⟩
  | .inl s :: rest, ls, hmv, hsh => by
      have hmv' : PiecesMoved P P' ψ rest := fun w b s e p h => hmv w b s e p (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, catTerms, selDataM, movePiece, pieceTerm, decoSelLetters]
      obtain ⟨h3, h4⟩ := selDataM_catTerms_movePiece_short hmate hdual rail hσ rest _ hmv' (piecesShort_tail hsh)
      exact ⟨List.rel_append (List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d) h3, by rw [h4]⟩
  | .inr (w, b, s, e, p) :: rest, ls, hmv, hsh => by
      have hw := hmv w b s e p List.mem_cons_self
      have hmv' : PiecesMoved P P' ψ rest := fun w b s e p h => hmv w b s e p (List.mem_cons_of_mem _ h)
      have hd : decoWordAt P' (ψ w) b = decoWordAt P w b := by simp only [decoWordAt, hw]
      have hb : ∀ blk ∈ railBlocks rail (decoWordAt P w b) s e,
          (decoSelLetters lo P (blockTerm P pv σ w b p blk)).length ≤ 1 := fun blk hblk =>
        length_decoSelLetters_blockTerm_le_one P pv lo rail σ p (hsh w b s e p List.mem_cons_self) hblk
      simp only [List.map_cons, catTerms, selDataM, movePiece, pieceTerm, decoSelLetters, hd]
      obtain ⟨h1, h2⟩ := selDataM_blocks_moved_short hτ pv ψ hmate hdual hσ hw b p _ ls hb
      obtain ⟨h3, h4⟩ := selDataM_catTerms_movePiece_short hmate hdual rail hσ rest _ hmv' (piecesShort_tail hsh)
      rw [h2]
      exact ⟨List.rel_append h1 h3, by rw [h4]⟩

/-- **The value of a key with its rails put back, its pieces moved to nodes with the same words, gives data reading the
same letters** (Lemmas 14.34, 14.36 and 14.37 at the typed datum), at lifts running along its letters or when every
stretch of its pieces has at most one letter, the compact values reading the same words and their parts read on nodes
with one word. -/
theorem selDataM_mergeKey_sameDatum_or (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (rail : Letter → Bool)
    {σ σ' : DecoSel R₀ ℕ} (hσ : TermsAlong P P' (σ.map pv) (σ'.map pv)) (hr : RefsAlong P P' σ σ')
    (pieces : List (KeyPiece R₀)) (ls : List H) (hmv : PiecesMoved P P' ψ pieces)
    (hrun : RunsAlong T ls (decoSelLetters lo P (mergeKey P pv rail σ pieces)) ∨ PiecesShort lo P pieces) :
    List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl P (mergeKey P pv rail σ pieces) ls)
      (selDataM hτ pv lo tl P' (mergeKey P' pv rail σ' (pieces.map (movePiece ψ))) ls) := by
  rcases hrun with hrun | hsh
  · exact selDataM_mergeKey_sameDatum hτ pv ψ hmate hdual rail hσ hr pieces ls hmv hrun
  · unfold mergeKey
    rw [any_pieceHasRail_movePiece ψ rail pieces hmv]
    split_ifs
    · exact (selDataM_catTerms_movePiece_short hτ pv ψ hmate hdual rail hr pieces ls hmv hsh).1
    · exact selDataM_of_termsAlong hτ pv hmate hdual hσ ls

/-- **The merged values of a key over the two compact programs give data reading the same letters**, at lifts running
along the merged letters or when every stretch of the pieces of the key has at most one letter. -/
theorem selDataM_mergedOracle_compact_or (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (rail : Letter → Bool)
    (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (cv : List (ℕ × DecoSel R₀ ℕ))
    (origins : ℕ → List (KeyPiece R₀)) (off : ℕ) (ls : List H)
    (hmv : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w)
    (hrun : RunsAlong T ls (decoSelLetters lo (compactProg S P₀)
      (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off)) ∨
      PiecesShort lo (compactProg S P₀) (origins off)) :
    List.Forall₂ (SameDatum hτ (loT := loT))
      (selDataM hτ pv lo tl (compactProg S P₀)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off) ls)
      (selDataM hτ pv lo tl (compactProg S Pc)
        (mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
          (fun k => (origins k).map (movePiece ψ)) off) ls) := by
  unfold mergedOracle at hrun ⊢
  rw [lookup_map_snd (DecoSel.shiftRefs P₀.length) off cv] at hrun
  rw [lookup_map_snd (DecoSel.shiftRefs P₀.length) off cv, lookup_map_snd (DecoSel.shiftRefs Pc.length) off cv]
  exact selDataM_mergeKey_sameDatum_or hτ pv ψ hmate hdual rail (termsAlong_compactValue S P₀ Pc pv _)
    (refsAlong_compactValue S P₀ Pc _) (origins off) ls (piecesMoved_compactProg S ψ _ hmv) hrun

end Merged

end SymPlGH.Record.Direct
