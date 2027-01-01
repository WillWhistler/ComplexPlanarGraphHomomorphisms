module

public import SymPlGH.Even.Direct.Lifted.LiftedElimRotStep

/-!
# The rotation keeps the invariant at the lifts

Lemma 14.23 (the snake), Lemma 14.34, read at the lifts. The rotated
state is read at a right lift `ρ`, the state at the left lift of the rotated port. The read cup and the read cap read
the flipped end and the port; their slots, as selected words at the untyped letters (`exists_untyped`), are diagonal by
the dual law and the dual step law; the first half of the cap is the first half of the cup moved by the top label of
the state (`RotMoveL`), the second half of the cap the output of the state at the port. So the snake is compatible at
`ρ` (`snake_compat_ofL`) and carries the rest of the row followed by the second half of the cup, the moved port read at
its lift in the rotated row (`snake_flowL`): the rotation keeps the invariant at the lifts (`stateOK_rotNodeWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section RotationState

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  {P : DecoProgram} {mr : MemberReading R₀ RT}
  {Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} (e0 : ℕ) {addr : ℕ → ℕ}
  {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

/-- **The rotation keeps the invariant at the lifts** (Lemma 14.23, the snake, Lemma 14.34), the state read at the left
lift of the rotated port. -/
theorem stateOK_rotNodeWL (hD : mr.DualLaw) (hS : mr.StepDual)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P mr outP pl segs addr) (hPL : PortLiftsL P mr outP pl segs addr)
    (hWL : WordLiftsL P mr outP wv pl addr) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hact1 : ∀ t, act t 1 = 1)
    (hmove : RotMoveL T code act inProgram outP X ws P mr Adm pl segs addr Rd)
    (hRdRot : ∀ ρ leaf p row c y, Rd ρ leaf (rotNode e0 addr p row c) y →
      Rd (permLift (portPermL outP addr p) ρ) leaf c (y.take (nVars c)))
    (hCrRot : ∀ ρ p row c y j i h, Cr ρ (rotNode e0 addr p row c) y j i h →
      Cr (permLift (portPermL outP addr p) ρ) c (y.take (nVars c)) j i h)
    (hAdmRot : ∀ ρ p row c leaf fr, Adm ρ (rotNode e0 addr p row c) leaf fr →
      Adm (permLift (portPermL outP addr p) ρ) c leaf fr)
    (he0 : portWordAt ws (e0, false) = [])
    {ρ : H} {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀} (hin0 : inLen ws x.1 = 0)
    (hperm : PermsL inProgram outP x.1)
    (hcap : nTurns X ws letterCup (.cap (portAt addr p)) =
      (portWordAt ws (portAt addr p)).length + (portWordAt ws (portAt addr p)).length)
    (hx : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr (permLift (portPermL outP addr p) ρ) (p :: row) x) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ (row ++ [p]) (rotNodeW segs e0 addr p row x) := by
  obtain ⟨hl, hk, hfit⟩ := fitOK_rotNodeWL (P := P) (e0 := e0) (addr := addr) hin hout HL hPL hWL hw0 hAdmRot
    hcap
    (elimFitOKL_of_stateOKL hreaders code hr act couponOutL carries tabC tabF P pl addr Rd Cr hx)
  obtain ⟨lx, kx, bx, ox, Fx, Hx⟩ := hx
  obtain ⟨ms, rest, hms, hrest, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  have hms : ms.length = (segs p.1).length := hms
  have hhead : x.2.1.headD [] = ms := by rw [hxm]; rfl
  have htail : x.2.1.tail = rest := by rw [hxm]; rfl
  set Ws := ms.map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a with hWs
  have hWl : Ws.length = (segs p.1).length := by simp [hWs, hms]
  set Lw := (portWordAt ws (portAt addr p)).length with hLw
  have hidRow := outProgram_idRow (T := T) (X := X) (ws := ws) e0 addr hout he0 row
  refine ⟨hl, hk, ?_, ?_, hfit, fun leaf fr y hA hR hC => ?_⟩
  · intro e he
    rw [rotNodeW_fst, nVars_rotNode]
    exact bx e he
  · rw [rotNodeW_fst, outProgram_rotNode e0 addr hout he0, rowPermL_append]
    simp only [rowPermL, one_mul]
  rw [rotNodeW_fst] at hR hA
  set n := nVars x.1 with hn
  set ρx := permLift (portPermL outP addr p) ρ with hρx
  have hR' := hRdRot ρ leaf p row x.1 y hR
  have hC' : ∀ e ∈ x.2.2.2, Cr ρx x.1 (y.take n) e.2.1 e.2.2 (e.1.eval leaf fr) := fun e he =>
    hCrRot ρ p row x.1 y _ _ _ (hC e he)
  have hA' := hAdmRot ρ p row x.1 leaf fr hA
  obtain ⟨cx, lfx, px⟩ := Hx leaf fr _ hA' hR' hC'
  have tt := oracleTurns_rotL hr (mr := mr) (outP := outP) (wv := wv) (segs := segs) (e0 := e0) (addr := addr) hw0
    ρ leaf fr p row x kx
  rw [nodeOL_rot_zero (e0 := e0) hWL hPL ρ leaf fr p row x hhead hWs hWl,
    nodeOL_rot_cap (e0 := e0) hWL hPL ρ leaf fr p row x kx hhead hms, hidRow] at tt
  set ev := AccTerm.eval leaf fr with hev
  set tx := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρx leaf fr x) x.1 0 with htx
  set lamk := permLift (rowPermL outP addr row) ρx with hlamk
  set A1 := mr.den P (pl (permLift (portPermL outP addr p) ρ) (p.1, !p.2))
    ((runSel segs (p.1, !p.2) Ws.reverse).map ev) with hA1
  set A2 := mr.den P (pl ρ p) ((runSel segs p Ws).map ev) with hA2
  set B1 := mr.den P (pl (permLift (portPermL outP addr p) lamk) (p.1, !p.2))
    ((runSel segs (p.1, !p.2) ms.reverse).map ev) with hB1
  set B2 := mr.den P (pl lamk p) ((runSel segs p ms).map ev) with hB2
  set Rr := rowDenL mr P outP addr pl segs ρx row rest ev with hRr
  have hLf : (portWordAt ws (portAt addr (p.1, !p.2))).length = Lw := by
    show (portWordAt ws (addr p.1, !p.2)).length = _
    rw [portWordAt_flip, length_dualWord]
    exact hLw.symm
  have lA1 : A1.length = Lw := (length_den_runSelL HL _ (p.1, !p.2) Ws.reverse ev (by simp [hWl])).trans hLf
  have lA2 : A2.length = Lw := length_den_runSelL HL _ p Ws ev hWl
  have lB1 : B1.length = Lw := (length_den_runSelL HL _ (p.1, !p.2) ms.reverse ev (by simp [hms])).trans hLf
  have lB2 : B2.length = Lw := length_den_runSelL HL _ p ms ev hms
  set r := inLen ws (idRow (S := R₀.signature) e0 addr row) with hr'
  have lR : Rr.length = r := by
    rw [hRr, length_rowDenL HL ev ρx hrest, hr', inLen_idRow_ports, he0]; simp
  have dx : rowDenL mr P outP addr pl segs ρx (p :: row) x.2.1 ev = B2 ++ Rr := by
    rw [hxm]; rfl
  have hm : nTurns X ws letterCup x.1 = tx.length := by
    rw [htx, length_oracleTurns_of_fitsL outP ρx x.1 0 (Fx leaf fr hA'), nTurns, length_wordCoords]
  -- the selected words of the cup and of the cap at the untyped letters
  have hcupL := letters_cupL (P := P) (letterCup := letterCup) (inProgram := inProgram) (addr := addr) hout HL ρ p Ws.reverse Ws
    ev (by simp [hWl]) hWl
  have hcupL' : SelWord.letters (A1 ++ A2) = T.word ((portWordAt ws (addr p.1, !p.2) ++
      WordNode.dualWord (portWordAt ws (addr p.1, !p.2))).map X.letterOf)
      (permLift (outP (.cup ((portAt addr p).1, !(portAt addr p).2))) ρ) := hcupL
  obtain ⟨wcup, hwcl, hwcv⟩ := exists_untyped T hreaders _ _ (A1 ++ A2) hcupL'
  have hcapL' : SelWord.letters (B1 ++ B2) = T.word ((WordNode.dualWord (portWordAt ws (addr p.1, p.2)) ++
      portWordAt ws (addr p.1, p.2)).map X.letterOf) (permLift (inProgram (.cap (portAt addr p))) lamk) := by
    by_cases h0 : turnCoords X letterCup ws (.cap (portAt addr p)) = []
    · have hL0 : Lw = 0 := by
        have h1 : nTurns X ws letterCup (.cap (portAt addr p)) = 0 := by
          simp only [nTurns, wordCoords, h0, List.length_nil]
        omega
      have e1 : SelWord.letters (B1 ++ B2) = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp [SelWord.letters, lB1, lB2, hL0]
      rw [e1]
      symm
      apply List.eq_nil_of_length_eq_zero
      have hz : (portWordAt ws (addr p.1, p.2)).length = 0 := hL0
      simp only [LiftedLetters.length_word, List.length_map, List.length_append, length_dualWord, hz]
    · exact letters_capL (P := P) (letterCup := letterCup) (addr := addr) hin hout HL lamk p ms.reverse ms ev
        (by simp [hms]) hms h0
  obtain ⟨wcap, hwkl, hwkv⟩ := exists_untyped T hreaders _ _ (B1 ++ B2) hcapL'
  have pcup : wcup.pos = RT.posOf (A1 ++ A2) := pos_eq_posOf_of_vals hwcv
  have pcap : wcap.pos = RT.posOf (B1 ++ B2) := pos_eq_posOf_of_vals hwkv
  set t := selTurns hr (A1 ++ A2) ++ tx ++ selTurns hr (B1 ++ B2) with ht
  have lS : (selTurns hr (A1 ++ A2)).length = Lw + Lw := by simp [lA1, lA2]
  have ht1 : t.take (Lw + Lw) = selTurns hr (A1 ++ A2) := by
    rw [ht, List.append_assoc, List.take_left' lS]
  have ht2 : (t.drop (Lw + Lw)).take tx.length = tx := by
    rw [ht, List.append_assoc, List.drop_left' lS, List.take_left' rfl]
  have ht3 : (t.drop (Lw + Lw + tx.length)).take (Lw + Lw) = selTurns hr (B1 ++ B2) := by
    rw [ht, List.drop_left' (by simp [lS]), List.take_of_length_le (by simp [lB1, lB2])]
  have hC1 : readsSel (readers := R₀.readerCount) ((portWordAt ws (addr p.1, !p.2) ++
      WordNode.dualWord (portWordAt ws (addr p.1, !p.2))).map X.letterOf) (t.take (Lw + Lw)) = some wcup := by
    rw [ht1, ← hwcl]; exact readsSel_selTurns hr _ _ hwcv.symm
  have hK1 : readsSel (readers := R₀.readerCount) ((WordNode.dualWord (portWordAt ws (addr p.1, p.2)) ++
      portWordAt ws (addr p.1, p.2)).map X.letterOf) ((t.drop (Lw + Lw + tx.length)).take (Lw + Lw)) =
      some wcap := by
    rw [ht3, ← hwkl]; exact readsSel_selTurns hr _ _ hwkv.symm
  have hcd : TurnDiag Lw wcup.pos := by
    rw [pcup]; exact turnDiag_runPairL hD hS hPL ρ p Ws ev hWl Lw lA1
  have hkd : TurnDiag Lw wcap.pos := by
    rw [pcap]; exact turnDiag_runPairL hD hS hPL lamk p ms ev hms Lw lB1
  have hlen : (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρx x.1 (y.take n)
      ((t.drop (Lw + Lw)).take tx.length) []).length = Lw + r := by
    rw [ht2, lfx, dx, List.length_append, lB2, lR]
  have hwl1 : TSel.letters (wcup.take Lw) = (portWordAt ws (addr p.1, !p.2)).map X.letterOf := by
    simp only [TSel.letters, List.map_take]
    rw [show wcup.map Sigma.fst = _ from hwcl, List.map_append,
      List.take_left' (by rw [List.length_map, portWordAt_flip, length_dualWord]; exact hLw.symm)]
  have hk1 : ∀ k < Lw, wcap.pos k = TSel.pos (T.moveSel R₀.readerCount hreaders
      (topCL code act inProgram outP x.1 (y.take n) (LiftedLetters.snakeLift outP (portAt addr p) ρ))
      (LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) x.1 ρ) (wcup.take Lw)) k := by
    intro k hk
    have hwl : (T.word ((portWordAt ws (addr p.1, !p.2)).map X.letterOf)
        (LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) x.1 ρ)).length = Lw := by
      rw [LiftedLetters.length_word, List.length_map, portWordAt_flip, length_dualWord]
      exact hLw.symm
    rw [T.pos_moveSel R₀.readerCount hreaders _ _ _ hwl1,
      movePos_getElem (R := RT) _ _ _ k (lt_of_lt_of_eq hk hwl.symm),
      TSel.pos_take' _ hk, pcup, pcap, posOf_append_left _ _ (by rw [lB1]; exact hk),
      posOf_append_left _ _ (by rw [lA1]; exact hk)]
    have e : RT.posOf B1 k = moveAtOpt (topCL code act inProgram outP x.1 (y.take n) ρx)
        (T.word ((portWordAt ws (addr p.1, !p.2)).map X.letterOf)
          (LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) x.1 ρ))[k]? (RT.posOf A1 k) :=
      hmove ρ leaf fr p row x.1 (y.take n) ms ox hin0 hperm hA' hR' hms k hk
    rw [List.getElem?_eq_getElem (lt_of_lt_of_eq hk hwl.symm), moveAtOpt_some] at e
    exact e
  have hk2 : ∀ j < Lw, wcap.pos (Lw + j) = TSel.pos (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL
      tabF (LiftedLetters.snakeLift outP (portAt addr p) ρ) x.1 (y.take n) ((t.drop (Lw + Lw)).take tx.length) [])
      j := by
    intro j hj
    rw [pcap, ht2]
    change _ = R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρx x.1 (y.take n) tx []) j
    rw [px, dx]
    have e := posOf_append_right B1 B2 j
    rw [lB1] at e
    rw [e, posOf_append_left _ _ (by rw [lB2]; exact hj)]
  have hcompat := snake_compat_ofL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0 addr
    hact1 (addr p.1) p.2 x.1 row ρ y t (n₁ := Lw) rfl hcap hm rfl rfl hin0 hC1 hcd (by rw [ht2]; exact cx) hlen hK1
    hkd hk1 hk2
  obtain ⟨flen, fpos1, fpos2⟩ : (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (rotNode e0 addr p row x.1) y t []).length = r + Lw ∧
    (∀ j < r, R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (rotNode e0 addr p row x.1) y t []) j =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρx x.1
          (y.take n) ((t.drop (Lw + Lw)).take tx.length) []) (Lw + j)) ∧
    (∀ j < Lw, R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (rotNode e0 addr p row x.1) y t []) (r + j) = slotVal t (Lw + j)) :=
    LiftedLetters.snake_flowL T hreaders code act inProgram outP X ws letterCup couponOutL
    carries tabC tabF e0 addr hact1 (addr p.1) p.2 x.1 row ρ y t (n₁ := Lw) rfl hcap hm rfl rfl hin0 hcompat hlen
  have hmem : (rotNodeW segs e0 addr p row x).2.1 = rest ++ [Ws] := by
    show x.2.1.tail ++ [_] = _
    rw [htail, hhead]
  have hden : rowDenL mr P outP addr pl segs ρ (row ++ [p]) (rest ++ [Ws]) ev = Rr ++ A2 := by
    rw [rowDenL_append mr P outP addr pl segs ρ [p] [Ws] ev hrest.length_eq]
    simp only [rowDenL, rowPermL, one_mul, List.append_nil]
    rw [show permLift (1 : H) ρ = ρ by simp [permLift]]
  rw [rotNodeW_fst, tt, hmem, hden]
  refine ⟨hcompat, ?_, ?_⟩
  · rw [List.length_append, lR, lA2]
    exact flen
  · funext k
    by_cases hk : k < r
    · rw [fpos1 k hk, ht2, px, dx]
      have e := posOf_append_right B2 Rr k
      rw [lB2] at e
      rw [e, posOf_append_left Rr A2 (by rw [lR]; exact hk)]
    · obtain ⟨j, rfl⟩ : ∃ j, k = r + j := ⟨k - r, by omega⟩
      have e := posOf_append_right Rr A2 j
      rw [lR] at e
      rw [e]
      by_cases hj : j < Lw
      · rw [fpos2 j hj, ht, List.append_assoc, slotVal_selTurns hr _ _ (by simp [lA1, lA2]; omega)]
        have e' := posOf_append_right A1 A2 j
        rw [lA1] at e'
        exact e'
      · rw [posOf_of_le _ (by rw [flen]; omega), posOf_of_le _ (by rw [lA2]; omega)]

end RotationState

end SymPlGH.Record.Direct
