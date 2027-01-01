module

public import SymPlGH.Even.Direct.Lifted.LiftedElimRot
public import SymPlGH.Even.Direct.Lifted.LiftedPermsSpec

/-!
# The rotation step at the lifts

Lemma 14.23 (the snake), Lemma 14.34, read at the lifts. When the
input and output permutations of the nodes are those of their words (`outP`, `inProgram` through `outLettersC`,
`inLettersC`), the output of the identity of a row is the word of the row, a rotated node outputs the rest of the row
followed by the rotated port, and the read cup and the read cap of a port are read from the left lift of the word of
the port and of its flipped end (`outProgram_idRow`, `outProgram_rotNode`, `outProgram_cup_port`, `inProgram_cap_port`). The rotation keeps
the fit at the lifts (`fitOK_rotNodeWL`) and, when the top label of a state at its lift moves the first half of the
cup into the first half of the cap at the typed letters of the dual port (`RotMoveL`), the invariant at the lifts
(`stateOK_rotNodeWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section OutP

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (inProgram outP : CExpr R₀.signature → H)
  (e0 : ℕ) (addr : ℕ → ℕ)

variable {T X ws inProgram outP}

/-- The port permutation is the permutation of the letters of the port word. -/
theorem portPermL_eq (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (q : ℕ × Bool) :
    portPermL outP addr q = wordPerm T.σ ((portWordAt ws (portAt addr q)).map X.letterOf) := by
  rw [portPermL, hout]; rfl

/-- The permutation of a flipped port is that of the dual word. -/
theorem portPermL_flip (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (q : ℕ × Bool) :
    portPermL outP addr (q.1, !q.2) =
      wordPerm T.σ ((WordNode.dualWord (portWordAt ws (portAt addr q))).map X.letterOf) := by
  rw [portPermL_eq addr hout]
  show wordPerm T.σ ((portWordAt ws (addr q.1, !q.2)).map X.letterOf) = _
  rw [portWordAt_flip]; rfl

/-- The output permutation of an identity row is its row permutation. -/
theorem outProgram_idRow (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (he0 : portWordAt ws (e0, false) = []) :
    ∀ row : List (ℕ × Bool), outP (idRow e0 addr row) = rowPermL outP addr row
  | [] => by rw [hout]; simp [idRow, outLettersC, he0, rowPermL]
  | q :: row => by
      rw [rowPermL, ← outProgram_idRow hout he0 row, hout, hout, portPermL_eq addr hout]
      simp only [idRow, outLettersC, wordPerm_append]

/-- The output permutation of a rotated node is the port permutation times that of the node. -/
theorem outProgram_rotNode (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (he0 : portWordAt ws (e0, false) = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) :
    outP (rotNode e0 addr p row c) = portPermL outP addr p * rowPermL outP addr row := by
  rw [← outProgram_idRow e0 addr hout he0, hout, hout, portPermL_eq addr hout]
  simp only [rotNode, rotateExpr, outLettersC, wordPerm_append, List.nil_append]

/-- The output permutation of a cup on the flipped port of `q` is the port permutation of `q` times
    that of the flipped port. -/
theorem outProgram_cup_port (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (q : ℕ × Bool) :
    outP (.cup ((portAt addr q).1, !(portAt addr q).2)) = portPermL outP addr q * portPermL outP addr (q.1, !q.2) := by
  rw [hout, portPermL_eq addr hout, portPermL_flip addr hout]
  simp only [outLettersC, List.map_append, wordPerm_append]
  show wordPerm T.σ ((WordNode.dualWord (portWordAt ws (addr q.1, !q.2))).map X.letterOf) *
      wordPerm T.σ ((portWordAt ws (addr q.1, !q.2)).map X.letterOf) = _
  rw [portWordAt_flip, dualWord_dualWord]
  rfl

/-- The input permutation of a cap on the port of `q` is the port permutation of `q` times that of
    the flipped port. -/
theorem inProgram_cap_port (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (q : ℕ × Bool) :
    inProgram (.cap (portAt addr q)) = portPermL outP addr q * portPermL outP addr (q.1, !q.2) := by
  rw [hin, portPermL_eq addr hout, portPermL_flip addr hout]
  simp only [inLettersC, List.map_append, wordPerm_append]

end OutP

section RotationL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The top label of a state moves the cup into the cap at the lifts** (Lemma 14.23, the snake, with the twisted
members of Lemma 14.34): for a state with no input whose output is the word of its row `p:: row`, read at the left
lift of its first port `p` in the snake, whose permutations of words compose (`PermsL`), at every admissible value
and every reading of its variables, the first half of the read cap (the flipped end of `p` under the members of `p`,
reversed, read as a port ending at the left lift of `p` in the row of the state) has at its letters the slots of the
first half of the read cup (the flipped end under the members multiplied by the inverse of the root of the state, read
as a port ending at the left lift of `p` in the rotated row) moved by the top label of the state at its lift, at the
typed letters of the flipped end at the left lift of its identity in the snake. -/
def RotMoveL : Prop :=
  ∀ (ρ : H) (leaf fr : ℕ → mr.M) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (y : List (Fin d))
    (ms : List AccTerm), outP c = rowPermL outP addr (p :: row) → inLen ws c = 0 → PermsL inProgram outP c →
    Adm (permLift (portPermL outP addr p) ρ) c leaf fr →
    Rd (permLift (portPermL outP addr p) ρ) leaf c y → ms.length = (segs p.1).length →
    ∀ k < (portWordAt ws (portAt addr p)).length,
      RT.posOf (mr.den P (pl (permLift (portPermL outP addr p) (permLift (rowPermL outP addr row)
          (permLift (portPermL outP addr p) ρ))) (p.1, !p.2))
          ((runSel segs (p.1, !p.2) ms.reverse).map (AccTerm.eval leaf fr))) k =
        moveAtOpt (topCL code act inProgram outP c y (permLift (portPermL outP addr p) ρ))
          (T.word ((portWordAt ws ((portAt addr p).1, !(portAt addr p).2)).map X.letterOf)
            (LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) c ρ))[k]?
          (RT.posOf (mr.den P (pl (permLift (portPermL outP addr p) ρ) (p.1, !p.2))
            ((runSel segs (p.1, !p.2) (ms.map fun a => AccTerm.mul (.inv (rootTerm c 0)) a).reverse).map
              (AccTerm.eval leaf fr))) k)

variable {T X ws letterCup mr Adm wv pl segs Rd Cr inProgram outP}

/-- The typed letters of the read cup of a port at the lifts. -/
theorem letters_cupL (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P mr outP pl segs addr) (ρ : H) (p : ℕ × Bool) (m0 m1 : List AccTerm)
    (ev : AccTerm → mr.M) (h0 : m0.length = (segs p.1).length) (h1 : m1.length = (segs p.1).length) :
    TurnLettersL T inProgram outP X ws letterCup ρ (.cup ((portAt addr p).1, !(portAt addr p).2))
      (mr.den P (pl (permLift (portPermL outP addr p) ρ) (p.1, !p.2)) ((runSel segs (p.1, !p.2) m0).map ev) ++
        mr.den P (pl ρ p) ((runSel segs p m1).map ev)) := by
  show SelWord.letters _ = _
  rw [letters_append, letters_den_runSelL HL _ (p.1, !p.2) m0 ev h0, letters_den_runSelL HL ρ p m1 ev h1,
    outProgram_cup_port addr hout, List.map_append, LiftedLetters.word_append]
  have hw : (portWordAt ws (portAt addr (p.1, !p.2))) = portWordAt ws ((portAt addr p).1, !(portAt addr p).2) := rfl
  have hd : WordNode.dualWord (portWordAt ws ((portAt addr p).1, !(portAt addr p).2)) =
      portWordAt ws (portAt addr p) := by
    show WordNode.dualWord (portWordAt ws (addr p.1, !p.2)) = portWordAt ws (addr p.1, p.2)
    rw [portWordAt_flip, dualWord_dualWord]
  rw [hw, hd]
  congr 2
  · simp only [permLift, mul_inv_rev, mul_assoc]
  · rw [← hw, ← portPermL_eq addr hout]
    simp only [permLift, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- The typed letters of the read cap of a port at the lifts. -/
theorem letters_capL (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P mr outP pl segs addr) (lam : H) (p : ℕ × Bool) (m0 m1 : List AccTerm)
    (ev : AccTerm → mr.M) (h0 : m0.length = (segs p.1).length) (h1 : m1.length = (segs p.1).length) :
    TurnLettersL T inProgram outP X ws letterCup lam (.cap (portAt addr p))
      (mr.den P (pl (permLift (portPermL outP addr p) lam) (p.1, !p.2)) ((runSel segs (p.1, !p.2) m0).map ev) ++
        mr.den P (pl lam p) ((runSel segs p m1).map ev)) := by
  intro _
  rw [letters_append, letters_den_runSelL HL _ (p.1, !p.2) m0 ev h0, letters_den_runSelL HL lam p m1 ev h1,
    inProgram_cap_port addr hin hout, List.map_append, LiftedLetters.word_append]
  have hw : portWordAt ws (portAt addr (p.1, !p.2)) = WordNode.dualWord (portWordAt ws (portAt addr p)) := by
    show portWordAt ws (addr p.1, !p.2) = _
    rw [portWordAt_flip]; rfl
  rw [hw]
  congr 2
  · simp only [permLift, mul_inv_rev, mul_assoc]
  · rw [← hw, ← portPermL_eq addr hout]
    simp only [permLift, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- **The oracle of a rotated state fits at the lifts** when the oracle of the state fits at the left lift of the
rotated port and the values of the new read cup and read cap fit them at their lifts. -/
theorem oracleFitsL_rotL (hw0 : ∀ lam J, wv lam J (.lit []) = []) (ρ : H) (leaf fr : ℕ → mr.M) (p : ℕ × Bool)
    (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) (hx : KeysOK x)
    (hfx : OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
      (nodeOL mr outP wv (permLift (portPermL outP addr p) ρ) leaf fr x) (TurnLettersL T inProgram outP X ws letterCup)
      (permLift (portPermL outP addr p) ρ) x.1 0)
    (hcup : OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
      (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x)) (TurnLettersL T inProgram outP X ws letterCup) ρ
      (.cup ((portAt addr p).1, !(portAt addr p).2)) 0)
    (hcap : OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
      (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x)) (TurnLettersL T inProgram outP X ws letterCup)
      (permLift (outP (idRow e0 addr row)) (permLift (portPermL outP addr p) ρ)) (.cap (portAt addr p))
      (wordCount x.1 + 3)) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
      (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x)) (TurnLettersL T inProgram outP X ws letterCup) ρ
      (rotNode e0 addr p row x.1) 0 := by
  have hhigh : ∀ k, wordCount x.1 + 2 ≤ k → k ≠ wordCount x.1 + 3 →
      (SelAlg.explicit RT).den (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) k) = [] := fun k h1 h2 =>
    nodeOL_empty mr outP wv hw0 ρ leaf fr _ (nodeO_rot_high segs e0 addr leaf fr p row x hx h1 h2)
  have hid : ∀ (lam : H) (k : ℕ) (q : ℕ × Bool),
      (SelAlg.explicit RT).den (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) k) = [] →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
        (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x)) (TurnLettersL T inProgram outP X ws letterCup) lam
        (.identity q) k := fun _ k q h => ⟨by rw [h]; rfl, trivial⟩
  have hc : OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
      (fun j => nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) (j + 2))
      (TurnLettersL T inProgram outP X ws letterCup) (permLift (portPermL outP addr p) ρ) x.1 0 :=
    (oracleFitsL_congr outP _ x.1 0 fun k _ hk => nodeOL_rot_add mr outP wv segs e0 addr ρ leaf fr p row x
      (by rw [← nWord_eq_wordCount]; omega)).mpr hfx
  have hc' := (oracleFitsL_add outP (A := SelAlg.explicit RT)
    (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x)) _ x.1 0 2).mpr hc
  have hir := oracleFitsL_idRow e0 addr (outP := outP) (wp := turnCoords X letterCup ws) (A := SelAlg.explicit RT)
    (Q := TurnLettersL T inProgram outP X ws letterCup) (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x))
    (fun _ => rfl) (fun _ _ _ => trivial) (permLift (portPermL outP addr p) ρ) row (wordCount x.1 + 4)
    fun k hk => hhigh k (by omega) (by omega)
  simp only [rotNode, rotateExpr, OracleFitsL, nWord, zero_add]
  refine ⟨⟨hcup, ⟨hid _ 1 _ (nodeOL_empty mr outP wv hw0 ρ leaf fr _ (nodeO_rot_one segs e0 addr leaf fr p row x)),
      ?_⟩, hid _ _ _ (hhigh _ (by rw [nWord_eq_wordCount]; omega) (by rw [nWord_eq_wordCount]; omega))⟩,
    ⟨⟨?_, ?_⟩, hid _ _ _ (hhigh _ (by rw [nWord_eq_wordCount]; omega) (by rw [nWord_eq_wordCount]; omega))⟩⟩
  · exact hc'
  · rw [nWord_eq_wordCount, show 1 + (1 + wordCount x.1 + 1) = wordCount x.1 + 3 by omega]; exact hcap
  · rw [nWord_eq_wordCount, show 1 + (1 + wordCount x.1 + 1) + 1 = wordCount x.1 + 4 by omega]; exact hir

/-- **The rotation keeps the fit at the lifts**, from the fit of the state, the letters of the runs, the lifts of the
ports and the readers of the cups and caps, the state read at the left lift of the rotated port. -/
theorem fitOK_rotNodeWL (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P mr outP pl segs addr) (hPL : PortLiftsL P mr outP pl segs addr)
    (hWL : WordLiftsL P mr outP wv pl addr) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hAdmRot : ∀ ρ p row c leaf fr, Adm ρ (rotNode e0 addr p row c) leaf fr →
      Adm (permLift (portPermL outP addr p) ρ) c leaf fr)
    {ρ : H} {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀}
    (hcap : nTurns X ws letterCup (.cap (portAt addr p)) =
      (portWordAt ws (portAt addr p)).length + (portWordAt ws (portAt addr p)).length)
    (hx : ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs (permLift (portPermL outP addr p) ρ) (p :: row) x) :
    ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs ρ (row ++ [p]) (rotNodeW segs e0 addr p row x) := by
  obtain ⟨lx, kx, Fx⟩ := hx
  obtain ⟨ms, rest, hms, hrest, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  have hms : ms.length = (segs p.1).length := hms
  have hhead : x.2.1.headD [] = ms := by rw [hxm]; rfl
  have htail : x.2.1.tail = rest := by rw [hxm]; rfl
  set Ws := ms.map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a with hWs
  have hWl : Ws.length = (segs p.1).length := by simp [hWs, hms]
  refine ⟨?_, keysOK_rotNodeW segs e0 addr p row x kx, fun leaf fr hA => ?_⟩
  · show List.Forall₂ _ (row ++ [p]) (x.2.1.tail ++ [(x.2.1.headD []).map _])
    rw [hhead, htail]
    exact forall₂_append' hrest (.cons hWl .nil)
  have hA' := hAdmRot ρ p row x.1 leaf fr hA
  have hScup := nodeOL_rot_zero (e0 := e0) hWL hPL ρ leaf fr p row x hhead hWs hWl
  have hScap := nodeOL_rot_cap (e0 := e0) hWL hPL ρ leaf fr p row x kx hhead hms
  refine oracleFitsL_rotL (e0 := e0) (addr := addr) hw0 ρ leaf fr p row x kx (Fx leaf fr hA')
    ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · show (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) 0).length = _
    rw [hScup, List.length_append, length_den_runSelL HL _ _ _ _ (by simp [hWl]), length_den_runSelL HL _ _ _ _ hWl,
      length_turnCoords_cup]
    show (portWordAt ws (addr p.1, !p.2)).length + (portWordAt ws (addr p.1, p.2)).length =
      (portWordAt ws (addr p.1, !p.2)).length + (portWordAt ws (addr p.1, !p.2)).length
    rw [portWordAt_flip, length_dualWord]
  · rw [hScup]
    exact letters_cupL (P := P) (addr := addr) hout HL ρ p _ _ _ (by simp [hWl]) hWl
  · show (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row x) (wordCount x.1 + 3)).length = _
    rw [hScap, List.length_append, length_den_runSelL HL _ _ _ _ (by simp [hms]), length_den_runSelL HL _ _ _ _ hms,
      length_turnCoords_cap (hcap := hcap)]
    show (portWordAt ws (addr p.1, !p.2)).length + _ = _
    rw [portWordAt_flip, length_dualWord]; rfl
  · rw [hScap]
    exact letters_capL (P := P) (addr := addr) hin hout HL _ p _ _ _ (by simp [hms]) hms

end RotationL

end SymPlGH.Record.Direct
