module

public import SymPlGH.Even.Direct.Lifted.LiftedElimCapStep

/-!
# The cap keeps the invariant at the lifts

Lemmas 14.23 and 14.34, read at the lifts. A state
read at a right lift `ρ` is capped at its first two ports: the capped state reads the state at `ρ`, then the read cap
at the left lift of the identity of the rest of the row. The paired runs give the letters of the first port one slot
(`CapReadsG`, `readPair_slotsL`), so the read cap is diagonal (the dual law and the dual step law) and reads the
positions of the state at the two ports (`compatCL_cap_of`); the rest of the row carries the remaining positions
(`stateOK_capNodeWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section CapStateL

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
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} (e0 : ℕ) {addr : ℕ → ℕ} (ent : ℕ × Bool → List Bool)
  {cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift}
  {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

/-- **The cap keeps the invariant at the lifts** (Lemmas 14.23 and 14.34) once the paired
runs of the two ends agree after the substitution or carry a read entry (`CapReadsG`), the read entries reading one
slot at their carried lifts (`CarriedPairsL`) and their four reads cancelling (`CapCancelL`), the state read at the
lift of the capped state. -/
theorem stateOK_capNodeWL (hD : mr.DualLaw) (hS : mr.StepDual)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (he0 : portWordAt ws (e0, false) = [])
    (HL : RunLettersL T X ws P mr outP pl segs addr) (hPL : PortLiftsL P mr outP pl segs addr)
    (hWL : WordLiftsL P mr outP wv pl addr) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hact1 : ∀ t, act t 1 = 1)
    (hRdCap : ∀ ρ leaf p' row c y, Rd ρ leaf (capNode e0 addr p' row c) y → Rd ρ leaf c (y.take (nVars c)))
    (hCrCap : ∀ ρ p' row c y j i h, Cr ρ (capNode e0 addr p' row c) y j i h → Cr ρ c (y.take (nVars c)) j i h)
    (hCrSlot : CarriedPairsL P mr cl Cr)
    {ρ : H} {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀}
    (hAdmCap : ∀ (leaf fr fr' : ℕ → mr.M), Adm ρ (capNode e0 addr p' row x.1) leaf fr →
      (∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') → Adm ρ x.1 leaf fr')
    (hcap : nTurns X ws letterCup (.cap (portAt addr p')) =
      (portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length)
    (hx : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr ρ ((p'.1, !p'.2) :: p' :: row) x)
    (hpairs : CapReadsG mr.M P segs ent p' x) (hcancel : CapCancelL P mr outP Adm pl segs addr ent cl ρ row p' x) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ row (capNodeW segs e0 addr ent p' row x) := by
  obtain ⟨hl, hk, hfit⟩ := fitOK_capNodeWL (P := P) e0 ent hin hout HL hPL hWL hw0 hAdmCap hcap
    (elimFitOKL_of_stateOKL hreaders code hr act couponOutL carries tabC tabF P pl addr Rd Cr hx)
  obtain ⟨lx, kx, bx, ox, Fx, Hx⟩ := hx
  obtain ⟨ms0, t, hm0, ht, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  obtain ⟨ms1, rest, hm1, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp ht
  have hm0 : ms0.length = (segs p'.1).length := hm0
  have hm1 : ms1.length = (segs p'.1).length := hm1
  have h0 : x.2.1.headD [] = ms0 := by rw [hxm]; rfl
  have h1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hxm]; rfl
  set Lw := (portWordAt ws (portAt addr p')).length with hLw
  have hidRow := outProgram_idRow (T := T) (X := X) (ws := ws) e0 addr hout he0 row
  refine ⟨hl, hk, ?_, ?_, hfit, fun leaf fr y hA hR hC => ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    show e'.2.2 < nVars (capNode e0 addr p' row x.1)
    rw [nVars_capNode]
    rcases List.mem_append.mp he' with he' | he'
    · exact bx e' he'
    · obtain ⟨t, ht, hv⟩ := readEntries_var segs ent he'
      rw [hv]
      exact bx t ht
  · show outP (.comp x.1 (.tensor (.cap (portAt addr p')) (idRow e0 addr row))) = _
    rw [hout, ← hidRow, hout]
    simp only [outLettersC, List.nil_append]
  set n := nVars x.1 with hn
  obtain ⟨fr', hfr⟩ := capSubst_eval leaf _ (capPairs ent p' x) le_rfl fr
  have hfr2 : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr' := hfr
  have hA' := hAdmCap leaf fr fr' hA hfr2
  have hR' := hRdCap ρ leaf p' row x.1 y hR
  have hCcap : ∀ e ∈ x.2.2.2 ++ readEntries segs ent p' x,
      Cr ρ (capNode e0 addr p' row x.1) y e.2.1 e.2.2 (e.1.eval leaf fr') := by
    intro e he
    have := hC (capF ent p' x e.1, e.2) (by
      show _ ∈ (x.2.2.2 ++ readEntries segs ent p' x).map _
      exact List.mem_map.mpr ⟨e, he, rfl⟩)
    rwa [hfr2] at this
  have hC' : ∀ e ∈ x.2.2.2, Cr ρ x.1 (y.take n) e.2.1 e.2.2 (e.1.eval leaf fr') := fun e he =>
    hCrCap ρ p' row x.1 y _ _ _ (hCcap e (List.mem_append_left _ he))
  have fx := Fx leaf fr' hA'
  obtain ⟨cx, lfx, px⟩ := Hx leaf fr' _ hA' hR' hC'
  set ev := AccTerm.eval leaf fr' with hev
  set tx := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0 with htx
  set lamk := permLift (rowPermL outP addr row) ρ with hlamk
  have hLf : (portWordAt ws (portAt addr (p'.1, !p'.2))).length = Lw := by
    show (portWordAt ws (addr p'.1, !p'.2)).length = _
    rw [portWordAt_flip, length_dualWord]
    exact hLw.symm
  set B0 := mr.den P (pl (permLift (portPermL outP addr p') lamk) (p'.1, !p'.2))
    ((runSel segs (p'.1, !p'.2) ms0).map ev) with hB0
  set B1 := mr.den P (pl lamk p') ((runSel segs p' ms1).map ev) with hB1
  set Rr := rowDenL mr P outP addr pl segs ρ row rest ev with hRr
  have lB0 : B0.length = Lw := (length_den_runSelL HL _ (p'.1, !p'.2) ms0 ev hm0).trans hLf
  have lB1 : B1.length = Lw := length_den_runSelL HL _ p' ms1 ev hm1
  have dx : rowDenL mr P outP addr pl segs ρ ((p'.1, !p'.2) :: p' :: row) x.2.1 ev = B0 ++ (B1 ++ Rr) := by
    rw [hxm]
    simp only [rowDenL, rowPermL, permLift_mul]
    rfl
  -- every pair of runs gives the letters of the first port the same slot under its two members
  have hlenS : (portSegsW segs (p'.1, !p'.2)).length = (segs p'.1).length := by
    unfold portSegsW; split_ifs <;> simp
  set l0 := pl (permLift (portPermL outP addr p') lamk) (p'.1, !p'.2) with hl0
  have hslots : ∀ i < (portSegsW segs (p'.1, !p'.2)).length,
      (mr.readWord (mr.afterSegs P l0 ((portSegsW segs (p'.1, !p'.2)).take i))
        ((ms0.map ev).getD i 1) (decoWordAt P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1
          ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).2)).map (fun s => (s.2 : ℕ)) =
      (mr.readWord (mr.afterSegs P l0 ((portSegsW segs (p'.1, !p'.2)).take i))
        ((ms1.reverse.map ev).getD i 1) (decoWordAt P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1
          ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).2)).map (fun s => (s.2 : ℕ)) := by
    intro i hi
    have hi0 : i < ms0.length := by rw [hm0, ← hlenS]; exact hi
    have g0 : (ms0.map ev).getD i 1 = ev (ms0.getD i .one) := List.getD_map ms0 AccTerm.one ev
    have g1 : (ms1.reverse.map ev).getD i 1 = ev (ms1.reverse.getD i .one) :=
      List.getD_map ms1.reverse AccTerm.one ev
    rw [g0, g1]
    obtain ⟨hone, hor⟩ := hpairs i (by rw [h0]; exact hi0)
    rcases hor with hag | hsome
    · have := hag leaf fr
      rw [hfr2, hfr2, h0, h1] at this
      rw [this]
    · have key := readPair_slotsL ent hD hS hPL hCrSlot ρ row hcancel (capNode e0 addr p' row x.1) y leaf fr' hA'
        hCcap (by rw [h0]; exact hi0) (by rw [h1]; exact hm1) (by rw [← hlenS]; exact hi) hsome (hone hsome)
      rw [h0, h1] at key
      obtain ⟨w, hw⟩ : ∃ w, decoWordAt P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1
          ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).2 = [w] :=
        List.length_eq_one_iff.mp (by rw [length_decoWordAt]; exact hone hsome)
      rw [hw] at key ⊢
      simp only [MemberReading.readWord, List.map_cons, List.map_nil]
      exact congrArg (fun v => [v]) (key w List.mem_cons_self)
  set B0' := mr.den P l0 ((runSel segs (p'.1, !p'.2) ms1.reverse).map ev) with hB0'
  have lB0' : B0'.length = Lw := (length_den_runSelL HL _ (p'.1, !p'.2) ms1.reverse ev (by simp [hm1])).trans hLf
  have hvals : B0.map (fun s => (s.2 : ℕ)) = B0'.map (fun s => (s.2 : ℕ)) := by
    rw [hB0, hB0', runSel_map_any, runSel_map_any]
    exact mr.slots_catSels_congr P _ _ _ _ (by simp [hm0, hlenS]) (by simp [hm1, hlenS]) hslots
  have tt := oracleTurns_capL hr (mr := mr) (outP := outP) (wv := wv) (segs := segs) e0 addr ent hw0 ρ leaf fr fr'
    p' row x hfr2 kx
  rw [nodeOL_cap_wc (e0 := e0) ent hWL hPL ρ leaf fr fr' p' row x hfr2 kx h0 h1 hm0, hidRow] at tt
  have hm : nTurns X ws letterCup x.1 = tx.length := by
    rw [htx, length_oracleTurns_of_fitsL outP ρ x.1 0 fx, nTurns, length_wordCoords]
  -- the selected word of the cap at the untyped letters
  have hcapL' : SelWord.letters (B0 ++ B1) = T.word ((WordNode.dualWord (portWordAt ws (addr p'.1, p'.2)) ++
      portWordAt ws (addr p'.1, p'.2)).map X.letterOf) (permLift (inProgram (.cap (portAt addr p'))) lamk) := by
    by_cases h0' : turnCoords X letterCup ws (.cap (portAt addr p')) = []
    · have hL0 : Lw = 0 := by
        have h1' : nTurns X ws letterCup (.cap (portAt addr p')) = 0 := by
          simp only [nTurns, wordCoords, h0', List.length_nil]
        omega
      have e1 : SelWord.letters (B0 ++ B1) = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp [SelWord.letters, lB0, lB1, hL0]
      rw [e1]
      symm
      apply List.eq_nil_of_length_eq_zero
      have hz : (portWordAt ws (addr p'.1, p'.2)).length = 0 := hL0
      simp only [LiftedLetters.length_word, List.length_map, List.length_append, length_dualWord, hz]
    · exact letters_capL (P := P) (letterCup := letterCup) (addr := addr) hin hout HL lamk p' ms0 ms1 ev hm0 hm1 h0'
  obtain ⟨wcap, hwkl, hwkv⟩ := exists_untyped T hreaders _ _ (B0 ++ B1) hcapL'
  have pcap : wcap.pos = RT.posOf (B0 ++ B1) := pos_eq_posOf_of_vals hwkv
  have hd : TurnDiag Lw wcap.pos := by
    have e : RT.posOf (B0 ++ B1) = RT.posOf (B0' ++ B1) :=
      posOf_eq_of_vals (by rw [List.map_append, List.map_append, hvals])
    rw [pcap, e]
    exact turnDiag_runPairL hD hS hPL lamk p' ms1 ev hm1 Lw lB0'
  have lS : (selTurns hr (B0 ++ B1)).length = Lw + Lw := by simp [lB0, lB1]
  set t := tx ++ selTurns hr (B0 ++ B1) with ht
  have ht1 : t.take (nTurns X ws letterCup x.1) = tx := by rw [ht, hm, List.take_left' rfl]
  have ht2 : t.drop (nTurns X ws letterCup x.1) = selTurns hr (B0 ++ B1) := by rw [ht, hm, List.drop_left' rfl]
  have hinc : inLen ws (CExpr.cap (S := R₀.signature) (portAt addr p')) = Lw + Lw := rfl
  have hntc : nTurns X ws letterCup (CExpr.cap (portAt addr p')) = Lw + Lw := hcap
  set F := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 (y.take n) tx [] with hF
  have hK : readsSel (readers := R₀.readerCount) ((WordNode.dualWord (portWordAt ws (addr p'.1, p'.2)) ++
      portWordAt ws (addr p'.1, p'.2)).map X.letterOf) (selTurns hr (B0 ++ B1)) = some wcap := by
    rw [← hwkl]; exact readsSel_selTurns hr _ _ hwkv.symm
  have hag : RecordDatum.Agree ((WordNode.dualWord (portWordAt ws (addr p'.1, p'.2)) ++
      portWordAt ws (addr p'.1, p'.2)).map X.letterOf) (TSel.pos (F.take (Lw + Lw))) wcap.pos := by
    intro k hk
    simp only [List.length_map, List.length_append, length_dualWord] at hk
    have hk' : k < Lw + Lw := hk
    rw [TSel.pos_take' _ hk', pcap]
    show R₀.posOf F k = _
    rw [px, dx, ← List.append_assoc, posOf_append_left _ _ (by simp [lB0, lB1]; exact hk)]
  have hcompat : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (capNode e0 addr p' row x.1) y t [] := by
    refine compatCL_comp_of T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1 _ y t []
      (by rw [ht1]; exact cx) ?_
    rw [ht2, ht1]
    refine ⟨?_, LiftedLetters.compatCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF e0
      addr
      _ _ _ _ _⟩
    rw [LiftedLetters.topCL_idRow code act inProgram outP e0 addr hact1, T.moveSel_one, hntc,
      List.take_of_length_le (l := selTurns hr (B0 ++ B1)) (by rw [lS]), hinc]
    exact compatCL_cap_of T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF _ (portAt addr p')
      _ _ _ hK hag hd
  have hflow : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (capNode e0 addr p' row x.1) y t
      [] = F.drop (Lw + Lw) := by
    show T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (.tensor (.cap (portAt addr p')) (idRow e0 addr row)) (y.drop (nVars x.1))
      (t.drop (nTurns X ws letterCup x.1))
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 (y.take (nVars x.1))
        (t.take (nTurns X ws letterCup x.1)) []) = _
    rw [ht1]
    show [] ++ T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (idRow e0 addr row) _ _
      (F.drop (inLen ws (CExpr.cap (S := R₀.signature) (portAt addr p')))) = _
    rw [LiftedLetters.flowCL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL tabF e0 addr hact1,
      List.nil_append, hinc]
  have hmem : (capNodeW segs e0 addr ent p' row x).2.1 = rest.map (List.map (capF ent p' x)) := by
    show (x.2.1.drop 2).map (List.map (capF ent p' x)) = _
    rw [hxm]
    rfl
  have hden : rowDenL mr P outP addr pl segs ρ row (rest.map (List.map (capF ent p' x))) (AccTerm.eval leaf fr) =
      Rr := rowDenL_map mr P outP addr pl segs ρ _ _ _ hfr2 row rest
  rw [show (capNodeW segs e0 addr ent p' row x).1 = capNode e0 addr p' row x.1 from rfl, tt, hmem, hden]
  refine ⟨hcompat, ?_, ?_⟩
  · rw [hflow, List.length_drop, lfx, dx, List.length_append, List.length_append, lB0, lB1]
    omega
  · funext k
    rw [hflow, posOf_drop']
    show R₀.posOf F _ = _
    rw [px, dx, ← List.append_assoc]
    have e := posOf_append_right (B0 ++ B1) Rr k
    rw [List.length_append, lB0, lB1] at e
    rwa [Nat.add_comm (Lw + Lw) k] at e

end CapStateL

end SymPlGH.Record.Direct
