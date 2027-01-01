module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandNodes
public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.StemBundle

/-!
# The invariant of the elimination at the nodes of a terminal drawing

Lemmas 14.23 and 14.34. A node expression
whose turn slots follow its output positions (`SlotsFollowOutputs`: it carries the letters of its row, and every turn
slot is a bijective function, depending only on the text tuple, of the position at one output letter) and whose
readers read listed output letters (`ReadsAt`) satisfies the invariant of the elimination with the sides of its ports
and the pieces of its readers as starts (`nodeOK_of_slots`). A read layer passes the carried positions and reads the
position at the letter of its strand start (`readPiece_flow`, `readLayer_flow`), so the read layers of a node keep
its turn slots following its output positions and add its readers (`slots_readLayer`, `slots_withReads`). A read cup
carries its slots (`slots_cup`), hence so does a junction (`slots_junction`). At a terminal state the sides of the
ports of distinct nodes are disjoint, since every end of a ribbon is a port of exactly one node
(`ports_nodup_of_opposite`), and every listed start lies at a port of a node; so the invariants of the nodes give the
invariant of the elimination at the drawing (`elimOK_of_nodeOK`, `nodeOK_nodeExprReads`, `elimOK_drawingNodes`),
from the turn-slot clauses on the coupons of the table and on the owners other than the junctions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter readsOn readsPos
  portWordAt idRow)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The pieces of a row of distinct ports are distinct. -/
theorem pieceOf_injective (len : ℕ → ℕ) : ∀ (row : List (ℕ × Bool)), row.Nodup → ∀ {j j' : ℕ},
    j < rowLen len row → j' < rowLen len row → pieceOf len row j = pieceOf len row j' → j = j'
  | [], _, _, _, h, _, _ => absurd h (by simp [rowLen])
  | (e, b) :: row, nd, j, j', hj, hj', h => by
      have nd' := List.nodup_cons.mp nd
      have hr : rowLen len ((e, b) :: row) = len e + rowLen len row := by simp [rowLen]
      rw [hr] at hj hj'
      by_cases a : j < len e <;> by_cases a' : j' < len e
      · simp only [pieceOf, a, a', ↓reduceIte, Prod.mk.injEq] at h
        cases b <;> simp at h <;> omega
      · simp only [pieceOf, a, a', ↓reduceIte] at h
        obtain ⟨q, hq, hs⟩ := sideOf_pieceOf len row (j' - len e) (by omega)
        rw [← h] at hs
        simp only [sideOf, Prod.mk.injEq] at hs
        exact absurd (by rw [hs.1, hs.2] at *; exact hq) nd'.1
      · simp only [pieceOf, a, a', ↓reduceIte] at h
        obtain ⟨q, hq, hs⟩ := sideOf_pieceOf len row (j - len e) (by omega)
        rw [h] at hs
        simp only [sideOf, Prod.mk.injEq] at hs
        exact absurd (by rw [hs.1, hs.2] at *; exact hq) nd'.1
      · simp only [pieceOf, a, a', ↓reduceIte] at h
        have := pieceOf_injective len row nd'.2 (j := j - len e) (j' := j' - len e) (by omega) (by omega) h
        omega

section Slots

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ)

variable (laws) in
/-- **The turn slots of a node expression follow its output positions** (Lemma 14.34): the expression reads no input; at
every compatible tuple whose reader variables are slots of their letters its carried output carries the letters of
`outWord`, and every turn slot is a bijective function, depending only on the text tuple, of the position at one output
letter. -/
def SlotsFollowOutputs (c : CExpr R.signature) (outWord : Word) : Prop :=
  inLen ws c = 0 ∧ ∃ (src : ℕ → ℕ) (sm : List (Fin d) → ℕ → ℕ ≃ ℕ),
    (∀ k < nTurns X ws letterCup c, src k < outWord.length) ∧
    ∀ y t : List (Fin d), t.length = nTurns X ws letterCup c → ReadsRange c y →
      StrandCompatibleC laws code X ws letterCup couponOut carries isStrip c y t [] →
      (flowC (laws := laws) code X ws letterCup couponOut c y t []).letters = outWord.map X.letterOf ∧
      ∀ k < t.length,
          slotVal t k = sm y k (R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) (src k))

variable (laws) in
/-- **The readers of a node expression**: at every compatible tuple the position carried at the output letter `r.1`
is the text variable `r.2`, for every listed pair `r`. -/
def ReadsAt (c : CExpr R.signature) (reads : List (ℕ × ℕ)) : Prop :=
  ∀ y t : List (Fin d), t.length = nTurns X ws letterCup c → ReadsRange c y →
    StrandCompatibleC laws code X ws letterCup couponOut carries isStrip c y t [] →
    ∀ r ∈ reads, R.posOf (flowC (laws := laws) code X ws letterCup couponOut c y t []) r.1 = slotVal y r.2

end Slots

section ReadLayers

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

/-- A read piece has no turns. -/
theorem nTurns_readPiece (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    nTurns X ws letterCup (SymPlGH.Record.Direct.readPiece (S := R.signature) a u) = 0 := by
  simp [nTurns, SymPlGH.Record.Direct.readPiece, wordCoords, turnCoords]

/-- A read layer has no turns. -/
theorem nTurns_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (a : Fin R.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    ∀ row : List (ℕ × Bool), nTurns X ws letterCup (SymPlGH.Record.Direct.readLayer e0 addr q0
      (SymPlGH.Record.Direct.readPiece (S := R.signature) a u) row) = 0
  | [] => rfl
  | q :: row => by
      have ih := nTurns_readLayer e0 addr q0 a u row
      have hp := nTurns_readPiece X ws letterCup a u
      simp only [nTurns] at ih hp ⊢
      by_cases hq : q = q0
      · simp [SymPlGH.Record.Direct.readLayer, hq, wordCoords, ih, hp]
      · simp [SymPlGH.Record.Direct.readLayer, hq, wordCoords, turnCoords, ih]

/-- The offset in a row of the letters of the port `q0`. -/
def offsetOf (ws : WordProgram) (addr : ℕ → ℕ) (q0 : ℕ × Bool) : List (ℕ × Bool) → ℕ
  | [] => 0
  | q :: row => if q = q0 then 0
      else (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length + offsetOf ws addr q0 row

/-- The readers added by the read layers of a node, each with the index of its text variable from `n` on. -/
def readsOf (ws : WordProgram) (addr : ℕ → ℕ) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    ℕ → List (SymPlGH.Record.Direct.StrandStart × (ℕ × ℕ × ℕ)) → List (ℕ × ℕ)
  | _, [] => []
  | n, st :: rest => if SymPlGH.Record.Direct.readPort endOf st ∈ row then
      (offsetOf ws addr (SymPlGH.Record.Direct.readPort endOf st) row +
        (portWordAt ws (SymPlGH.Record.Direct.readPorts st.2 (endOf st.2.2.1)).1).length, n) ::
          readsOf ws addr endOf row (n + 1) rest
    else readsOf ws addr endOf row n rest

/-- The letter `j` of the port `q0` of a row, read from that port, is its piece at the offset of the port. -/
theorem pieceOf_offsetOf (ws : WordProgram) (addr : ℕ → ℕ) (len : ℕ → ℕ) (q0 : ℕ × Bool) (j : ℕ) :
    ∀ row : List (ℕ × Bool), (∀ q ∈ row, len q.1 = (portWordAt ws (SymPlGH.Record.Direct.portAt addr q)).length) →
      q0 ∈ row → j < len q0.1 →
      offsetOf ws addr q0 row + j < rowLen len row ∧
        pieceOf len row (offsetOf ws addr q0 row + j) = (q0.2, q0.1, if q0.2 then len q0.1 - 1 - j else j)
  | [], _, h, _ => absurd h List.not_mem_nil
  | (e, b) :: row, hl, hm, hj => by
      have hr : rowLen len ((e, b) :: row) = len e + rowLen len row := by simp [rowLen]
      rw [hr]
      by_cases hq : (e, b) = q0
      · subst hq
        simp only at hj ⊢
        simp only [offsetOf, ↓reduceIte, zero_add]
        exact ⟨by omega, by simp [pieceOf, hj]⟩
      · have hm' : q0 ∈ row := (List.mem_cons.mp hm).resolve_left (Ne.symm hq)
        obtain ⟨IH₁, IH₂⟩ :=
          pieceOf_offsetOf ws addr len q0 j row (fun q hq' => hl q (List.mem_cons_of_mem _ hq')) hm' hj
        have he : (portWordAt ws (SymPlGH.Record.Direct.portAt addr (e, b))).length = len e :=
          (hl (e, b) List.mem_cons_self).symm
        simp only [offsetOf, hq, ↓reduceIte, he]
        refine ⟨by omega, ?_⟩
        simp only [pieceOf, show ¬ (len e + offsetOf ws addr q0 row + j < len e) by omega, ↓reduceIte]
        rw [show len e + offsetOf ws addr q0 row + j - len e = offsetOf ws addr q0 row + j by omega]
        exact IH₂

/-- The side of the reader of a strand start: the end of its ribbon where its letter enters, at its position. -/
def readSide (endOf : ℕ → Bool) (st : SymPlGH.Record.Direct.StrandStart × (ℕ × ℕ × ℕ)) : Bool × ℕ × ℕ :=
  (endOf st.2.2.1, st.1.1, st.1.2)
/-- **The turn slots of a read cup are the positions of its output**: the cup carries its slots. -/
theorem slots_cup (q : ℕ × Bool) :
    SlotsFollowOutputs laws code X ws letterCup couponOut carries isStrip (.cup q)
      (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)) := by
  refine ⟨rfl, fun k => k, fun _ _ => Equiv.refl ℕ, fun k hk => ?_, fun y τ ht _ hc => ?_⟩
  · rw [nTurns_cup] at hk
    simpa [SymPlGH.Record.Direct.length_dualWord] using hk
  · simp only [StrandCompatibleC] at hc
    split at hc
    · rename_i ℓ hℓ
      have hf : flowC (laws := laws) code X ws letterCup couponOut (.cup q) y τ [] =
          outSel couponOut
            (readsOn ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)) ℓ [] := by
        simp only [flowC, hℓ]
      rw [hf]
      refine ⟨?_, fun k hk => ?_⟩
      · apply List.ext_getElem
        · simp [SelWord.letters, length_outSel_readsOn_nil]
        · intro k h₁ h₂
          simp only [SelWord.letters, List.getElem_map]
          rw [fst_outSel_readsOn_nil couponOut _ ℓ k (by simpa [SelWord.letters] using h₁)]
          exact List.getElem_map _
      · rw [posOf_outSel_readsOn_nil]
        have hlen : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length = τ.length := by
          rw [ht, nTurns_cup]; simp [SymPlGH.Record.Direct.length_dualWord]
        exact (readsPos_eq_slotVal hℓ (by rw [hlen]; exact hk)).symm
    · exact absurd hc id


end ReadLayers


end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Every port of a well-formed drawing with opposite ends occurs once.** -/
theorem ports_nodup_of_opposite (m : Macro) (wf : m.WellFormed) (opp : m.OppositeEnds) :
    (m.2.2.flatMap Prod.snd).Nodup := by
  rw [List.nodup_iff_count_le_one]
  rintro ⟨e, b⟩
  by_cases hx : (e, b) ∈ m.2.2.flatMap Prod.snd
  · obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hx
    have he := wf.ports v hv _ hp
    have tw := wf.twice e he
    have eq : (m.2.2.flatMap fun v => v.2.map Prod.fst) = (m.2.2.flatMap Prod.snd).map Prod.fst := by
      rw [List.map_flatMap]
    rw [eq, count_map_fst] at tw
    obtain ⟨o₁, o₂⟩ := opp e he
    have c₁ := List.count_pos_iff.mpr o₁
    have c₂ := List.count_pos_iff.mpr o₂
    cases b <;> omega
  · rw [List.count_eq_zero_of_not_mem hx]; omega

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  {d : ℕ} (code : R.Perms ↪ Fin d)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (isStrip : ℕ → Bool)

/-- The prefix of a strand start in its ribbon word has the length of the position of the start. -/
theorem startPieces_prefix (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (progOf p)).word (addrOf p s.1)).length) :
    ∀ st ∈ startPieces progOf addrOf p, ((compressWords progOf addrOf p).word st.2.1).length = st.1.2 := by
  intro st hst
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨-, -, -, w1, -, -⟩ := forall₂_zip_mem (compressDeco_spec progOf addrOf p starts).2 st hst
  have hA := starts st.1 hs
  have base : DecoProgram.word (progOf p ++ [DecoNode.empty]) (addrOf p st.1.1) =
      DecoProgram.word (progOf p) (addrOf p st.1.1) := DecoProgram.word_append _ _ hA
  have hk := inWord st.1 hs
  rw [← word_eraseDecorated, List.length_map] at hk
  unfold compressWords
  rw [← word_eraseDecorated, List.length_map, w1, base, List.length_take]
  omega

/-- The suffix of a strand start in its ribbon word has the length of the letters after the start. -/
theorem startPieces_suffix (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length) :
    ∀ st ∈ startPieces progOf addrOf p, ((compressWords progOf addrOf p).word st.2.2.2).length =
      ((compressWords progOf addrOf p).word (addrOf p st.1.1)).length - 1 - st.1.2 := by
  intro st hst
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨-, -, -, -, -, w3⟩ := forall₂_zip_mem (compressDeco_spec progOf addrOf p starts).2 st hst
  have hA := starts st.1 hs
  have base : DecoProgram.word (progOf p ++ [DecoNode.empty]) (addrOf p st.1.1) =
      DecoProgram.word (progOf p) (addrOf p st.1.1) := DecoProgram.word_append _ _ hA
  rw [compressWords_word progOf addrOf p starts hA]
  unfold compressWords
  rw [← word_eraseDecorated, List.length_map, w3, base, List.length_drop, ← word_eraseDecorated, List.length_map]
  omega

end SymPlGH.Record.Direct
