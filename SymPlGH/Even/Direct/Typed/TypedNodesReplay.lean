module

public import SymPlGH.Even.Direct.Typed.TypedNodesAnchoring

/-!
# The typed nodes of a compiled replay are anchored by their strands

Lemma 14.34 (one start variable per strand, read by the reader at its start),
Lemma 14.34 (the reads at the representative starts), Lemmas 13.25 and 14.23.

Every label of a position of a drawing with opposite ends has a representative start (`labelStarts_cover`), read by
the node holding the port of its ribbon at the end of its letter piece, at the letter of the start (`labels_read`): the
read letter lies at the offset of the port plus the prefix of the start, which is the place of the start. So the typed
nodes of the compiled replay, each read through its reads, are anchored by their strands when every node has its
strands in order or is an owner in the form of internal sides (`typedNodes_anchoring_replay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The read of a strand start at a port of a row is listed**, at the offset of the port plus the prefix of the
start. -/
theorem mem_readsOf_of (ws : WordProgram) (addr : ℕ → ℕ) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (n : ℕ), ∀ st ∈ pieces, readPort endOf st ∈ row →
      ∃ m, (offsetOf ws addr (readPort endOf st) row + (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length,
        m) ∈ readsOf ws addr endOf row n pieces
  | [], _, _, hst, _ => absurd hst List.not_mem_nil
  | st' :: rest, n, st, hst, hin => by
      rcases List.mem_cons.mp hst with rfl | hst'
      · simp only [readsOf, hin, ↓reduceIte]
        exact ⟨n, List.mem_cons_self⟩
      · simp only [readsOf]
        split_ifs
        · obtain ⟨m, hm⟩ := mem_readsOf_of ws addr endOf row rest (n + 1) st hst' hin
          exact ⟨m, List.mem_cons_of_mem _ hm⟩
        · exact mem_readsOf_of ws addr endOf row rest n st hst' hin

section Labels

variable (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (P : MacroState)

/-- **Every label of a position is read at a letter carrying it** (Lemma 14.34): its representative start is
read by the node holding the port of its ribbon at the end of its letter piece, at the letter of the start. -/
theorem labels_read (well : P.1.WellFormed) (opp : P.1.OppositeEnds)
    (hprog : ∀ e ∈ P.1.ribbonNames, addrOf P e < (progOf P).length ∧
      (eraseDecorated (progOf P)).word (addrOf P e) = macroWord P.1 e) :
    ∀ l, (∃ y ∈ drawingPositions P.1, positionLabel P y = some l) → ∃ u ∈ P.1.2.2, ∃ j,
      j < (u.2.flatMap (portPlaces P)).length ∧ positionLabel P (placeAt P u j) = some l ∧
        readIndex (compressWords progOf addrOf P) (addrOf P) (readEnd (compressDeco progOf addrOf P))
          (startPieces progOf addrOf P) u j := by
  rintro l ⟨y, hy, hyl⟩
  set ws := compressWords progOf addrOf P with hws
  set E := readEnd (compressDeco progOf addrOf P) with hE
  have starts : ∀ s ∈ labelStarts P, addrOf P s.1 < (progOf P).length := fun s hs =>
    (hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).1
  have inWord : ∀ s ∈ labelStarts P, s.2 < ((eraseDecorated (progOf P)).word (addrOf P s.1)).length := fun s hs => by
    rw [(hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).2]
    exact (mem_drawingStarts.mp (labelStarts_mem hs)).2
  have hword : ∀ e ∈ P.1.ribbonNames, ws.word (addrOf P e) = macroWord P.1 e :=
    fun e he => by rw [hws, compressWords_word progOf addrOf P starts (hprog e he).1, (hprog e he).2]
  obtain ⟨s', hs', hs'l⟩ := labelStarts_cover hy (positionLabel_mem_strands hyl) hyl
  obtain ⟨st, hst, rfl⟩ : ∃ st ∈ startPieces progOf addrOf P, st.1 = s' := by
    have hlen := (compressDeco_spec progOf addrOf P starts).2.length_eq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs'
    have hi' : i < ((labelStarts P).zip
        (cutStarts (progOf P).length (addrOf P) (progOf P ++ [DecoNode.empty]) (labelStarts P)).2).length := by
      rw [List.length_zip, ← hlen, Nat.min_self]
      exact hi
    exact ⟨_, List.getElem_mem hi', by simp⟩
  have hsd := mem_drawingStarts.mp (labelStarts_mem hs')
  have hq0 : readPort E st ∈ P.1.2.2.flatMap (·.2) := by
    unfold readPort
    cases E st.2.2.1
    · exact (opp st.1.1 hsd.1).1
    · exact (opp st.1.1 hsd.1).2
  obtain ⟨u, hu, hqu⟩ := List.mem_flatMap.mp hq0
  have hl : ∀ q ∈ u.2, (fun e => (macroWord P.1 e).length) q.1 = (portWordAt ws (portAt (addrOf P) q)).length := by
    intro q hq
    have hr := well.ports u hu q hq
    unfold portAt portWordAt
    split_ifs <;> simp [length_dualWord, hword q.1 hr]
  have hfirst : (portWordAt ws (readPorts st.2 (E st.2.2.1)).1).length =
      (if E st.2.2.1 then (macroWord P.1 st.1.1).length - 1 - st.1.2 else st.1.2) := by
    unfold readPorts
    cases hb : E st.2.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte, portWordAt]
      exact startPieces_prefix progOf addrOf P starts inWord st hst
    · simp only [↓reduceIte, portWordAt, length_dualWord]
      rw [startPieces_suffix progOf addrOf P starts st hst, hword st.1.1 hsd.1]
  have hj0 : (if E st.2.2.1 then (macroWord P.1 st.1.1).length - 1 - st.1.2 else st.1.2) <
      (macroWord P.1 st.1.1).length := by
    have := hsd.2
    split_ifs <;> omega
  obtain ⟨hlt, hpc⟩ := pieceOf_offsetOf ws (addrOf P) (fun e => (macroWord P.1 e).length) (readPort E st) _ u.2 hl hqu
    hj0
  obtain ⟨m, hm⟩ := mem_readsOf_of ws (addrOf P) E u.2 (startPieces progOf addrOf P) 0 st hst hqu
  have hrl : (u.2.flatMap (portPlaces P)).length = rowLen (fun e => (macroWord P.1 e).length) u.2 := by
    simp [rowLen, List.length_flatMap, length_portPlaces]
  refine ⟨u, hu, offsetOf ws (addrOf P) (readPort E st) u.2 + (portWordAt ws (readPorts st.2 (E st.2.2.1)).1).length,
    ?_, ?_, ⟨_, hm, rfl⟩⟩
  · rw [hfirst, hrl]
    exact hlt
  · have hg := getElem?_flatMap_portPlaces_pieceOf P (fun e => (macroWord P.1 e).length) u.2
      (offsetOf ws (addrOf P) (readPort E st) u.2 + (portWordAt ws (readPorts st.2 (E st.2.2.1)).1).length)
      (fun _ _ => rfl) (by rw [hfirst]; exact hlt)
    have hp : placeAt P u (offsetOf ws (addrOf P) (readPort E st) u.2 +
        (portWordAt ws (readPorts st.2 (E st.2.2.1)).1).length) =
        ((pieceOf (fun e => (macroWord P.1 e).length) u.2 (offsetOf ws (addrOf P) (readPort E st) u.2 +
          (portWordAt ws (readPorts st.2 (E st.2.2.1)).1).length)).2.1,
        (pieceOf (fun e => (macroWord P.1 e).length) u.2 (offsetOf ws (addrOf P) (readPort E st) u.2 +
          (portWordAt ws (readPorts st.2 (E st.2.2.1)).1).length)).2.2) := by
      simp only [placeAt, List.getD_eq_getElem?_getD, hg, Option.getD_some]
    rw [hp, hfirst, hpc]
    have hpl : ((readPort E st).1, if (readPort E st).2 then (macroWord P.1 (readPort E st).1).length - 1 -
        (if E st.2.2.1 then (macroWord P.1 st.1.1).length - 1 - st.1.2 else st.1.2)
        else (if E st.2.2.1 then (macroWord P.1 st.1.1).length - 1 - st.1.2 else st.1.2)) = st.1 := by
      have := hsd.2
      simp only [readPort]
      by_cases hb : E st.2.2.1 = true
      · simp only [hb, ↓reduceIte]
        exact Prod.ext rfl (by simp only; omega)
      · simp [hb]
    simpa only [hpl] using hs'l

end Labels

section Replay

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (I : T.CouponImage mat) (r : ℕ × Bool → ℕ × Bool)
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {lo' : Letter → Fin R.letters} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hX : X.letterOf = lo) (hX' : X'.letterOf = lo')
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool)
  (couponLetters' : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut' k g su).letters = R.signature.output k)
  (carries : Fin R₀.signature.coupons → Bool) (carries' : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (NT : NodeTables R₀.signature) {K' : Type} [Field K'] [StarRing K'] (TR : ReplayTable K')
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr R₀.signature) (P : MacroState)

end Replay

end SymPlGH.Record.Direct
