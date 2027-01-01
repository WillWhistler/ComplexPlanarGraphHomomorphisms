module

public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor
public import SymPlGH.Even.Direct.Replay.ReplayOracleRot

/-!
# The rotation keeps the invariant at the lifts

Lemma 14.23 (the snake), Lemma 14.34, read at the lifts. A state
rotated by its first port `p` is read at a right lift `ρ`; the state itself sits in the snake at the left lift of the
rotated port (`snakeLift`). The read cup of the snake is read at `ρ` and the read cap at the right lift of the port
`p` in the row of the state. Through the readers of the cups and caps at the lifts (`WordLiftsL`: the flipped end of a
port read as a port ending at the left lift of the port) and the lifts of the two ends of a ribbon (`PortLiftsL`),
the second half of the cup reads the moved port at its lift in the rotated row, the second half of the cap the port at
its lift in the row of the state (`nodeOL_rot_zero`, `nodeOL_rot_cap`). Both are diagonal (the dual law and the dual
step law of the reading); the first half of the cap reads the first half of the cup moved by the top label of the
state at the typed letters of the dual port at the left lift of its identity in the snake (`RotMoveL`, the twisted
members of the state). So the rotation keeps the invariant at the lifts (`stateOK_rotNodeWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Selected words at the typed letters of an untyped word -/

section Untype

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)

/-- **A selected word at the typed letters of an untyped word from a lift has an untyped copy** with the letters of
the untyped word and the same slots. -/
theorem exists_untyped (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) :
    ∀ (u : List (Fin R₀.letters)) (l : H) (S : SelWord RT), SelWord.letters S = T.word u l →
    ∃ tw : TSel R₀.readerCount, tw.letters = u ∧ tw.map (fun x => x.2.val) = S.map (fun x => x.2.val)
  | [], _, [], _ => ⟨[], rfl, rfl⟩
  | [], _, _ :: _, h => by simp [SelWord.letters, LiftedLetters.word] at h
  | _ :: _, _, [], h => by simp [SelWord.letters, LiftedLetters.word] at h
  | a :: u, l, s :: S, h => by
      simp only [SelWord.letters, LiftedLetters.word, List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨tw, e1, e2⟩ := exists_untyped hreaders u (T.σ a * l) S h2
      have hlt : (s.2 : ℕ) < R₀.readerCount a := by
        have h3 : RT.readerCount s.1 = R₀.readerCount a := by rw [h1, hreaders]
        exact lt_of_lt_of_eq s.2.isLt h3
      exact ⟨⟨a, ⟨s.2, hlt⟩⟩ :: tw, by simp [TSel.letters, ← e1], by simp [e2]⟩

/-- Equal values give equal positions. -/
theorem pos_eq_posOf_of_vals {tw : TSel R₀.readerCount} {S : SelWord RT}
    (h : tw.map (fun x => x.2.val) = S.map (fun x => x.2.val)) : tw.pos = RT.posOf S := by
  funext k
  have e := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_map] at e
  simp only [TSel.pos, RecordDatum.posOf]
  rw [show (tw[k]?.map fun s => s.2.val) = (S[k]?.map fun s => s.2.val) from e]

end Untype

/-! ## The readers of the cups and caps and the lifts of the ports -/

section ReadersL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram) (mr : MemberReading R₀ RT)
  (outP : CExpr R₀.signature → H) (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)

/-- **The letters of the runs of a port read from its lift** are the typed letters of its word from its left lift. -/
def RunLettersL : Prop :=
  ∀ (lam : H) (q : ℕ × Bool) (ms : List mr.M), ms.length = (segs q.1).length →
    SelWord.letters (mr.den P (pl lam q) (runSel segs q ms)) =
      T.word ((portWordAt ws (portAt addr q)).map X.letterOf) (permLift (portPermL outP addr q) lam)

/-- **The lifts of the two ends of a ribbon at the lifts**: after the runs of a port ending at `lam` comes the lift
of the other end read as a port starting at `lam`. -/
def PortLiftsL : Prop :=
  ∀ (lam : H) (q : ℕ × Bool) (ms : List mr.M), ms.length = (segs q.1).length →
    mr.after (pl lam q) (mr.termLetters P (runSel segs q ms)) =
      pl (portPermL outP addr (q.1, !q.2) * lam) (q.1, !q.2)

/-- **The readers of the read cups and read caps at the lifts**: the read cup at the flipped end of a port and the
read cap at the port, read at a right lift `lam`, read the flipped end as a port ending at the left lift of the port. -/
def WordLiftsL : Prop :=
  ∀ (lam : H) (q : ℕ × Bool),
    wv lam (.cup ((portAt addr q).1, !(portAt addr q).2)) =
        mr.den P (pl (permLift (portPermL outP addr q) lam) (q.1, !q.2)) ∧
      wv lam (.cap (portAt addr q)) = mr.den P (pl (permLift (portPermL outP addr q) lam) (q.1, !q.2))

variable {T X ws P mr outP wv pl segs addr}

/-- The denotation of a run selection has the length of the port word. -/
theorem length_den_runSelL (HL : RunLettersL T X ws P mr outP pl segs addr) (lam : H) (q : ℕ × Bool)
    (ms : List AccTerm) (ev : AccTerm → mr.M) (h : ms.length = (segs q.1).length) :
    (mr.den P (pl lam q) ((runSel segs q ms).map ev)).length = (portWordAt ws (portAt addr q)).length := by
  have e := HL lam q (ms.map ev) (by simpa using h)
  rw [← runSel_map_any] at e
  have := congrArg List.length e
  simpa [SelWord.letters, LiftedLetters.length_word] using this

/-- The letters of the denotation of a run selection are the letters of the port word. -/
theorem letters_den_runSelL (HL : RunLettersL T X ws P mr outP pl segs addr) (lam : H) (q : ℕ × Bool)
    (ms : List AccTerm) (ev : AccTerm → mr.M) (h : ms.length = (segs q.1).length) :
    SelWord.letters (mr.den P (pl lam q) ((runSel segs q ms).map ev)) =
      T.word ((portWordAt ws (portAt addr q)).map X.letterOf) (permLift (portPermL outP addr q) lam) := by
  rw [runSel_map_any]
  exact HL lam q _ (by simpa using h)

/-- The row denotation has the length of the row word. -/
theorem length_rowDenL (HL : RunLettersL T X ws P mr outP pl segs addr) (ev : AccTerm → mr.M) (ρ : H) :
    ∀ {row : List (ℕ × Bool)} {ms : List (List AccTerm)},
      List.Forall₂ (fun q m => m.length = (segs q.1).length) row ms →
      (rowDenL mr P outP addr pl segs ρ row ms ev).length =
        (row.map fun q => (portWordAt ws (portAt addr q)).length).sum
  | _, _, .nil => rfl
  | q :: row, m :: ms, .cons h t => by
      rw [rowDenL, List.length_append, length_den_runSelL HL _ q m ev h, length_rowDenL HL ev ρ t,
        List.map_cons, List.sum_cons]

/-- **A read cup or read cap at the lifts** reads the runs of the flipped end of a port from its lift as a port
ending at the left lift of the port, then the runs of the port from its lift. -/
theorem den_cupRunsL (hPL : PortLiftsL P mr outP pl segs addr) (lam : H) (q : ℕ × Bool) (m0 m1 : List AccTerm)
    (ev : AccTerm → mr.M) (h0 : m0.length = (segs q.1).length) :
    mr.den P (pl (permLift (portPermL outP addr q) lam) (q.1, !q.2))
        ((DecoSel.cat (runSel segs (q.1, !q.2) m0) (runSel segs q m1)).map ev) =
      mr.den P (pl (permLift (portPermL outP addr q) lam) (q.1, !q.2)) ((runSel segs (q.1, !q.2) m0).map ev) ++
        mr.den P (pl lam q) ((runSel segs q m1).map ev) := by
  show mr.den P _ (DecoSel.cat _ _) = _
  rw [MemberReading.den_cat, runSel_map_any,
    hPL _ (q.1, !q.2) (m0.map ev) (by simpa using h0)]
  simp only [Bool.not_not, permLift, mul_inv_cancel_left]

/-- The read cup and the read cap of a rotation at the lifts are diagonal (the dual law and the dual step law). -/
theorem turnDiag_runPairL (hD : mr.DualLaw) (hS : mr.StepDual) (hPL : PortLiftsL P mr outP pl segs addr)
    (lam : H) (q : ℕ × Bool) (ms : List AccTerm) (ev : AccTerm → mr.M) (hl : ms.length = (segs q.1).length)
    (Ln : ℕ)
    (hL : (mr.den P (pl (permLift (portPermL outP addr q) lam) (q.1, !q.2))
      ((runSel segs (q.1, !q.2) ms.reverse).map ev)).length = Ln) :
    TurnDiag Ln (RT.posOf (mr.den P (pl (permLift (portPermL outP addr q) lam) (q.1, !q.2))
      ((runSel segs (q.1, !q.2) ms.reverse).map ev) ++ mr.den P (pl lam q) ((runSel segs q ms).map ev))) := by
  have e1 : (DecoSel.cat (runSel segs (q.1, !q.2) ms.reverse) (runSel segs q ms)).map ev =
      DecoSel.cat (runSel (R := R₀) segs (q.1, !q.2) (ms.map ev).reverse) (runSel segs (q.1, q.2) (ms.map ev)) := by
    show DecoSel.cat ((runSel segs (q.1, !q.2) ms.reverse).map ev) ((runSel segs q ms).map ev) = _
    rw [runSel_map_any, runSel_map_any, List.map_reverse]
  have e2 : (runSel (R := R₀) segs (q.1, !q.2) ms.reverse).map ev = runSel segs (q.1, !q.2) (ms.map ev).reverse := by
    rw [runSel_map_any, List.map_reverse]
  rw [← den_cupRunsL hPL lam q ms.reverse ms ev (by simpa using hl), e1]
  exact mr.turnDiag_runPair_reading P hD hS segs q.1 q.2 (ms.map ev) (by simp [hl]) _ Ln (by rw [← e2]; exact hL)

end ReadersL

/-! ## The word nodes of a rotation at the lifts -/

section RotKeys

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {Λ : Type} (outP : CExpr R₀.signature → H)
  (wl : H → CExpr R₀.signature → Λ) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The read cup of a rotation is its first word node, at the right lift of the rotation. -/
theorem wordLiftAtL_rot_zero (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) :
    wordLiftAtL outP wl ρ (rotNode e0 addr p row c) 0 = wl ρ (.cup ((portAt addr p).1, !(portAt addr p).2)) := by
  simp only [rotNode, rotateExpr]
  rw [wordLiftAtL_comp_lt outP wl ρ _ _ (by simp only [wordCount]; omega),
    wordLiftAtL_comp_lt outP wl ρ _ _ (by simp only [wordCount]; omega)]
  rfl

/-- The word nodes of a rotated node after its read cup and the identity of the flipped port are its own, read at
the left lift of the rotated port. -/
theorem wordLiftAtL_rot_add (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) {j : ℕ}
    (hj : j < wordCount c) :
    wordLiftAtL outP wl ρ (rotNode e0 addr p row c) (j + 2) =
      wordLiftAtL outP wl (permLift (portPermL outP addr p) ρ) c j := by
  simp only [rotNode, rotateExpr]
  rw [wordLiftAtL_comp_lt outP wl ρ _ _ (by simp only [wordCount]; omega),
    wordLiftAtL_comp_ge outP wl ρ _ _ (by simp only [wordCount]; omega),
    wordLiftAtL_tensor_lt outP wl ρ _ _ (by simp only [wordCount]; omega),
    wordLiftAtL_tensor_ge outP wl _ _ _ (by simp only [wordCount]; omega)]
  congr 1

/-- The read cap of a rotation is read at the left lift of the identity of the rest of the row in the snake. -/
theorem wordLiftAtL_rot_cap (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) :
    wordLiftAtL outP wl ρ (rotNode e0 addr p row c) (wordCount c + 3) =
      wl (permLift (outP (idRow e0 addr row)) (permLift (portPermL outP addr p) ρ)) (.cap (portAt addr p)) := by
  simp only [rotNode, rotateExpr]
  rw [wordLiftAtL_comp_ge outP wl ρ _ _ (by simp only [wordCount]; omega)]
  have e : wordCount c + 3 - wordCount (CExpr.comp (.cup ((portAt addr p).1, !(portAt addr p).2))
      (.tensor (.tensor (.identity ((portAt addr p).1, !(portAt addr p).2)) c) (.identity (portAt addr p)))) = 0 := by
    simp only [wordCount]; omega
  rw [e, wordLiftAtL_tensor_lt outP wl ρ _ _ (by simp only [wordCount]; omega),
    wordLiftAtL_tensor_lt outP wl _ _ _ (by simp only [wordCount]; omega)]
  rfl

end RotKeys

section RotOracle

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (outP : CExpr R₀.signature → H)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (pl : H → ℕ × Bool → mr.Lift)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The oracle of a rotated node at a shifted word is that of the node with the lift of the port. -/
theorem nodeOL_rot_add (ρ : H) (leaf fr : ℕ → mr.M) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG R₀.signature R₀) {j : ℕ} (hj : j < wordCount x.1) :
    nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) (j + 2) =
      nodeOL mr outP wv (permLift (portPermL outP addr p) ρ) leaf fr x j := by
  simp only [nodeOL, rotNodeW_fst]
  rw [nodeO_rot_add segs e0 addr leaf fr p row x (by omega), wordLiftAtL_rot_add outP wv e0 addr ρ p row x.1 hj]

/-- The oracle at an empty value is empty. -/
theorem nodeOL_empty (hw0 : ∀ lam J, wv lam J (.lit []) = []) (ρ : H) (leaf fr : ℕ → mr.M)
    (y : NodeWG R₀.signature R₀) {k : ℕ} (hk : nodeO leaf fr y k = .lit []) :
    nodeOL mr outP wv ρ leaf fr y k = [] := by
  simp only [nodeOL, hk]
  exact wordLiftAtL_forall outP wv (Q := fun r => r (.lit []) = []) hw0 _ _ _

variable {mr P outP wv pl segs e0 addr}

/-- **The word read at the read cup of a rotation at the lifts**: the moved runs of the port at its two ends, the
flipped end as a port ending at the left lift of the port, the port from its lift in the rotated row. -/
theorem nodeOL_rot_zero (hWL : WordLiftsL P mr outP wv pl addr) (hPL : PortLiftsL P mr outP pl segs addr) (ρ : H)
    (leaf fr : ℕ → mr.M) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀)
    {ms Ws : List AccTerm} (hms : x.2.1.headD [] = ms)
    (hWs : Ws = ms.map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a)
    (hWl : Ws.length = (segs p.1).length) :
    nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) 0 =
      mr.den P (pl (permLift (portPermL outP addr p) ρ) (p.1, !p.2))
          ((runSel segs (p.1, !p.2) Ws.reverse).map (AccTerm.eval leaf fr)) ++
        mr.den P (pl ρ p) ((runSel segs p Ws).map (AccTerm.eval leaf fr)) := by
  simp only [nodeOL, rotNodeW_fst]
  rw [wordLiftAtL_rot_zero outP wv e0 addr ρ p row x.1, (hWL ρ p).1, nodeO_rot_zero segs e0 addr leaf fr p row x, hms,
    ← hWs]
  exact den_cupRunsL hPL ρ p Ws.reverse Ws _ (by simp [hWl])

/-- **The word read at the read cap of a rotation at the lifts**: the runs of the port at its two ends, the port from
its lift in the row of the state. -/
theorem nodeOL_rot_cap (hWL : WordLiftsL P mr outP wv pl addr) (hPL : PortLiftsL P mr outP pl segs addr) (ρ : H)
    (leaf fr : ℕ → mr.M) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) (hx : KeysOK x)
    {ms : List AccTerm} (hms : x.2.1.headD [] = ms) (hml : ms.length = (segs p.1).length) :
    nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) (wordCount x.1 + 3) =
      mr.den P (pl (permLift (portPermL outP addr p) (permLift (outP (idRow e0 addr row))
          (permLift (portPermL outP addr p) ρ))) (p.1, !p.2))
          ((runSel segs (p.1, !p.2) ms.reverse).map (AccTerm.eval leaf fr)) ++
        mr.den P (pl (permLift (outP (idRow e0 addr row)) (permLift (portPermL outP addr p) ρ)) p)
          ((runSel segs p ms).map (AccTerm.eval leaf fr)) := by
  simp only [nodeOL, rotNodeW_fst]
  rw [wordLiftAtL_rot_cap outP wv e0 addr ρ p row x.1, (hWL _ p).2, nodeO_rot_cap segs e0 addr leaf fr p row x hx, hms]
  exact den_cupRunsL hPL _ p ms.reverse ms _ (by simp [hml])

variable (e0 addr)

/-- An identity row has no oracle turns. -/
theorem oracleTurns_idRow {A : SelAlg RT} (O : ℕ → A.Sel) :
    ∀ (row : List (ℕ × Bool)) (off : ℕ), (∀ k, off ≤ k → A.den (O k) = []) →
      oracleTurns hr A O (idRow (S := R₀.signature) e0 addr row) off = []
  | [], off, h => by simp only [idRow, oracleTurns, h off le_rfl]; rfl
  | _ :: row, off, h => by
      simp only [idRow, oracleTurns, h off le_rfl]
      rw [oracleTurns_idRow O row _ fun k hk => h k (by omega)]
      rfl

/-- An identity row fits the oracle. -/
theorem oracleFitsL_idRow {wp : CExpr R₀.signature → List ℕ} {A : SelAlg RT}
    {Q : H → CExpr R₀.signature → A.Sel → Prop} (O : ℕ → A.Sel) (hw : ∀ q, wp (.identity q) = [])
    (hQ : ∀ ρ q σ, Q ρ (.identity q) σ) :
    ∀ (ρ : H) (row : List (ℕ × Bool)) (off : ℕ), (∀ k, off ≤ k → A.den (O k) = []) →
      OracleFitsL outP wp A O Q ρ (idRow (S := R₀.signature) e0 addr row) off
  | _, [], off, h => ⟨by rw [h off le_rfl, hw]; rfl, hQ _ _ _⟩
  | _, _ :: row, off, h => ⟨⟨by rw [h off le_rfl, hw]; rfl, hQ _ _ _⟩,
      oracleFitsL_idRow O hw hQ _ row _ fun k hk => h k (by omega)⟩

variable {e0 addr}

/-- **The turn tuple of a rotated state at the lifts**: the slots of its read cup, those of the state at the left
lift of the rotated port, and those of its read cap. -/
theorem oracleTurns_rotL (hw0 : ∀ lam J, wv lam J (.lit []) = []) (ρ : H) (leaf fr : ℕ → mr.M) (p : ℕ × Bool)
    (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) (hx : KeysOK x) :
    oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x))
        (rotNode e0 addr p row x.1) 0 =
      selTurns hr (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) 0) ++
        oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv (permLift (portPermL outP addr p) ρ) leaf fr x) x.1 0 ++
        selTurns hr (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) (wordCount x.1 + 3)) := by
  have hhigh : ∀ k, wordCount x.1 + 2 ≤ k → k ≠ wordCount x.1 + 3 →
      (SelAlg.explicit RT).den (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) k) = [] := fun k h1 h2 =>
    nodeOL_empty mr outP wv hw0 ρ leaf fr _ (nodeO_rot_high segs e0 addr leaf fr p row x hx h1 h2)
  have hc : oracleTurns hr (SelAlg.explicit RT)
      (fun j => nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) (j + 2)) x.1 0 =
      oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv (permLift (portPermL outP addr p) ρ) leaf fr x) x.1 0 :=
    oracleTurns_congr x.1 0 fun k _ hk => nodeOL_rot_add mr outP wv segs e0 addr ρ leaf fr p row x
      (by rw [← nWord_eq_wordCount]; omega)
  have h1 : (SelAlg.explicit RT).den (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) 1) = [] :=
    nodeOL_empty mr outP wv hw0 ρ leaf fr _ (nodeO_rot_one segs e0 addr leaf fr p row x)
  simp only [rotNode, rotateExpr, oracleTurns, nWord, zero_add]
  rw [h1, show (1 + 1 : ℕ) = 0 + 2 from rfl,
    oracleTurns_add hr (A := SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x)) x.1 0 2,
    hc, nWord_eq_wordCount, hhigh (1 + (1 + wordCount x.1)) (by omega) (by omega),
    show 1 + (1 + wordCount x.1 + 1) = wordCount x.1 + 3 by omega,
    oracleTurns_idRow hr e0 addr _ row _ fun k hk => hhigh k (by omega) (by omega),
    hhigh (wordCount x.1 + 3 + (1 + nWord (idRow (S := R₀.signature) e0 addr row))) (by omega) (by omega)]
  have s0 : selTurns hr ([] : SelWord RT) = [] := rfl
  simp only [s0, List.append_nil, List.nil_append, List.append_assoc]
  rfl

end RotOracle

end SymPlGH.Record.Direct
