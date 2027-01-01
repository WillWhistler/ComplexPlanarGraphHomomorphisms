module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveCapRuns
public import SymPlGH.Even.Direct.Lifted.LiftedElimCapStep

/-!
# The cap of a live state at the lifts

Lemmas 14.23 and 14.34, read in the labelled frame. At the cap of the two ends of a ribbon read at a
right lift, a compatible turn tuple reads the two ports
diagonally (`capNode_live_splitL`). The decorated words of the paired runs read from the lifts of the two ports are
diagonal too, once the frames of the entering runs take the members of their partners (`turnDiag_runPairL`). The two
letters of a pair carry opposite flags and one rank, so by induction on the rank all entering letters agree
(`enterLt_of_capD`), and the cap keeps the live invariant at the lifts (`liveOK_capNodeWL`). Then all letters of the
two capped ports agree, the two ends read the same slots, and the read entries hold (`CapLiveL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section CapL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {P : DecoProgram} {D₀ : DecoReading R₀} {mr : MemberReading R₀ RT}
  {Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} (e0 : ℕ) {addr : ℕ → ℕ}
  {ent rd : ℕ × Bool → List Bool} {rr : ℕ × Bool → ℕ → ℕ}
  {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

set_option maxHeartbeats 400000 in
/-- **The cap keeps the live invariant at the lifts** (as `liveOK_capNodeW`), the state read at the right lift of the
cap, once the paired runs agree after the substitution in the group of the members or start a strand at its read, the
two capped ports carry mirrored tags, the two ends of every segment opposite flags, and the read entries hold when the
two ends read the same slots (`CapLiveL`). -/
theorem liveOK_capNodeWL (hD : mr.DualLaw) (hS : mr.StepDual)
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (he0 : portWordAt ws (e0, false) = [])
    (HL : RunLettersL T X ws P mr outP pl segs addr) (hPL : PortLiftsL P mr outP pl segs addr)
    (hact1 : ∀ t, act t 1 = 1)
    (hRdCap : ∀ ρ leaf p' row c y, Rd ρ leaf (capNode e0 addr p' row c) y → Rd ρ leaf c (y.take (nVars c)))
    (hCrCap : ∀ ρ p' row c y j i h, Cr ρ c (y.take (nVars c)) j i h → Cr ρ (capNode e0 addr p' row c) y j i h)
    {ρ : H} {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀} {mk : StartMarks}
    (hAdmCap : ∀ (leaf fr fr' : ℕ → mr.M), Adm ρ (capNode e0 addr p' row x.1) leaf fr →
      (∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') → Adm ρ x.1 leaf fr')
    (hcap : nTurns X ws letterCup (.cap (portAt addr p')) =
      (portWordAt ws (portAt addr p')).length + (portWordAt ws (portAt addr p')).length)
    (hmir : ∀ k < (portTags P segs ent rr p').length,
      (portTags P segs ent rr (p'.1, !p'.2)).getD k (false, 0) =
        (!((portTags P segs ent rr p').getD ((portTags P segs ent rr p').length - 1 - k) (false, 0)).1,
          ((portTags P segs ent rr p').getD ((portTags P segs ent rr p').length - 1 - k) (false, 0)).2))
    (mE : ∀ i < (segs p'.1).length,
      (ent p').getD ((segs p'.1).length - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (hx : LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs
      addr ent rd rr Rd Cr ρ ((p'.1, !p'.2) :: p' :: row) x mk)
    (hagree : CapAgreeRG ent rd mr.M p' x) (hlive : CapLiveL P mr outP Adm pl segs addr ent Cr ρ row p' x) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr
      ent rd rr Rd Cr ρ row (capNodeW segs e0 addr ent p' row x) mk := by
  obtain ⟨lx, bx, kx, ox, Hx⟩ := hx
  obtain ⟨ms0, t0, hm0, ht0, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  obtain ⟨ms1, rest, hm1, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp ht0
  have hm0 : ms0.length = (segs p'.1).length := hm0
  have hm1 : ms1.length = (segs p'.1).length := hm1
  have h0 : x.2.1.headD [] = ms0 := by rw [hxm]; rfl
  have h1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hxm]; rfl
  have hmem : (capNodeW segs e0 addr ent p' row x).2.1 = rest.map (List.map (capF ent p' x)) := by
    show (x.2.1.drop 2).map (List.map (capF ent p' x)) = _
    rw [hxm]
    rfl
  have hidRow := outProgram_idRow (T := T) (X := X) (ws := ws) e0 addr hout he0 row
  refine ⟨?_, ?_, marksOK_cap e0 addr kx, ?_, fun leaf fr y t hA hR hSt ht hc => ?_⟩
  · rw [hmem]
    exact forall₂_map_runs segs _ hrest
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    show e'.2.2 < nVars (capNode e0 addr p' row x.1)
    rw [nVars_capNode]
    rcases List.mem_append.mp he' with he' | he'
    · exact bx e' he'
    · obtain ⟨t₀, ht₀, hv⟩ := readEntries_var segs ent he'
      rw [hv]
      exact bx t₀ ht₀
  · show outP (.comp x.1 (.tensor (.cap (portAt addr p')) (idRow e0 addr row))) = _
    rw [hout, ← hidRow, hout]
    simp only [outLettersC, List.nil_append]
  change Adm ρ (capNode e0 addr p' row x.1) leaf fr at hA
  change Rd ρ leaf (capNode e0 addr p' row x.1) y at hR
  change StartPrem X ws letterCup D₀ mk (capNode e0 addr p' row x.1) y t at hSt
  change t.length = nTurns X ws letterCup (capNode e0 addr p' row x.1) at ht
  change T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
    (capNode e0 addr p' row x.1) y t [] at hc
  set n := nVars x.1 with hn
  set m := nTurns X ws letterCup x.1 with hm
  set Lw := (portWordAt ws (portAt addr p')).length with hLw
  obtain ⟨fr', hfr⟩ := capSubst_eval leaf _ (capPairs ent p' x) le_rfl fr
  have hfr2 : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr' := hfr
  have hA' := hAdmCap leaf fr fr' hA hfr2
  obtain ⟨cx, hTD, hflow⟩ := capNode_live_splitL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC
    tabF e0 addr hact1 p' row x.1 ρ y t hcap hc
  have hR' := hRdCap ρ leaf p' row x.1 y hR
  have ht' : (t.take m).length = m := by
    have : t.length = m + (Lw + Lw) := by
      rw [ht]
      simp only [capNode, nTurns_comp, nTurns_tensor, hcap, nTurns_idRow]
      omega
    simp only [List.length_take]; omega
  obtain ⟨lenx, Ax, Ex, Rx⟩ := Hx leaf fr' (y.take n) (t.take m) hA' hR' (startPrem_cap e0 addr kx hSt) ht' cx
  set ev := AccTerm.eval leaf fr' with hev
  set F := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 (y.take n) (t.take m) [] with hF
  set lamk := permLift (rowPermL outP addr row) ρ with hlamk
  set B0 := mr.den P (pl (permLift (portPermL outP addr p') lamk) (p'.1, !p'.2))
    ((runSel segs (p'.1, !p'.2) ms0).map ev) with hB0
  set B1 := mr.den P (pl lamk p') ((runSel segs p' ms1).map ev) with hB1
  set Rr := rowDenL mr P outP addr pl segs ρ row rest ev with hRr
  have hLf : (portWordAt ws (portAt addr (p'.1, !p'.2))).length = Lw := by
    show (portWordAt ws (addr p'.1, !p'.2)).length = _
    rw [portWordAt_flip, length_dualWord]
    rfl
  have lB0 : B0.length = Lw := (length_den_runSelL HL _ (p'.1, !p'.2) ms0 ev hm0).trans hLf
  have lB1 : B1.length = Lw := length_den_runSelL HL _ p' ms1 ev hm1
  have dx : rowDenL mr P outP addr pl segs ρ ((p'.1, !p'.2) :: p' :: row) x.2.1 ev = B0 ++ (B1 ++ Rr) := by
    rw [hxm]
    simp only [rowDenL, rowPermL, permLift_mul]
    rfl
  rw [dx] at lenx Ax Ex Rx
  -- the paired runs that agree as members
  obtain ⟨-, hagree'⟩ := hagree
  rw [h0, h1] at hagree'
  have hpair : ∀ i < ms0.length, (if (ent (p'.1, !p'.2)).getD i false then (rd (p'.1, !p'.2)).getD i false
      else (rd p').getD (ms1.length - 1 - i) false) = false →
      ev (ms0.getD i .one) = ev (ms1.reverse.getD i .one) := by
    intro i hi hnr
    rcases (hagree' i hi).1 with h | h
    · have := h leaf fr
      rw [hfr2, hfr2] at this
      exact this
    · rw [h] at hnr
      cases hnr
  have hden : rowDenL mr P outP addr pl segs ρ row (rest.map (List.map (capF ent p' x))) (AccTerm.eval leaf fr) =
      Rr :=
    rowDenL_map mr P outP addr pl segs ρ _ _ _ hfr2 row rest
  -- the tags
  set T0 := portTags P segs ent rr (p'.1, !p'.2) with hT0
  set T1 := portTags P segs ent rr p' with hT1
  set Tr := rowTags P segs ent rr row with hTr
  have lT0 : T0.length = Lw := by
    rw [← lB0]; exact (length_den_runSel_tagsL mr P segs ent rr _ (p'.1, !p'.2) ms0 ev hm0).symm
  have lT1 : T1.length = Lw := by
    rw [← lB1]; exact (length_den_runSel_tagsL mr P segs ent rr _ p' ms1 ev hm1).symm
  have lTr : Tr.length = Rr.length := (length_rowDenL_tags mr P outP addr pl segs ent rr ρ ev hrest).symm
  have hT : rowTags P segs ent rr ((p'.1, !p'.2) :: p' :: row) = T0 ++ (T1 ++ Tr) := by
    rw [rowTags_cons, rowTags_cons]
  set TT := T0 ++ (T1 ++ Tr) with hTdef
  have AxT : ∀ m', AgreeOnD F (B0 ++ (B1 ++ Rr)) TT (EnterLt m') → AgreeOnD F (B0 ++ (B1 ++ Rr)) TT (LeaveLe m') := by
    rw [← hT]; exact Ax
  have lT : TT.length = Lw + Lw + Tr.length := by simp [hTdef, lT0, lT1]; omega
  have hmirT : ∀ k (hk : k < Lw + Lw), TT[Lw + Lw - 1 - k]'(by omega) =
      (!(TT[k]'(by omega)).1, (TT[k]'(by omega)).2) :=
    tags_mirror_append T0 T1 Tr lT0 lT1 (fun k hk => by have := hmir k (by omega); rwa [lT1] at this)
  have lF : F.length = Lw + Lw + Rr.length := by rw [lenx]; simp [lB0, lB1]; omega
  have hdropG : B0 ++ (B1 ++ Rr) = (B0 ++ B1) ++ Rr := by rw [List.append_assoc]
  have posRest : ∀ j, RT.posOf (B0 ++ (B1 ++ Rr)) (Lw + Lw + j) = RT.posOf Rr j := by
    intro j
    rw [hdropG]
    have e := posOf_append_right (B0 ++ B1) Rr j
    rw [List.length_append, lB0, lB1] at e
    exact e
  have hTrest : ∀ j (hj : j < Tr.length), TT[Lw + Lw + j]'(by omega) = Tr[j] := by
    intro j hj
    simp only [hTdef]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    congr 1; omega
  have hflowC : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (capNode e0 addr p' row x.1) y t
      [] = F.drop (Lw + Lw) := hflow
  have restIff : ∀ (TL : List (Bool × ℕ)) (π : Bool × ℕ → Prop), AgreeOnD (T.flowCL hreaders code act inProgram outP X ws
      letterCup couponOutL tabF ρ (capNode e0 addr p' row x.1) y t []) Rr TL π ↔
      ∀ j (hj : j < TL.length), π TL[j] → R₀.posOf F (Lw + Lw + j) = RT.posOf (B0 ++ (B1 ++ Rr)) (Lw + Lw + j) := by
    intro TL π
    rw [hflowC]
    have pd : ∀ j, R₀.posOf (F.drop (Lw + Lw)) j = R₀.posOf F (Lw + Lw + j) := fun j => by
      simp [RecordDatum.posOf, List.getElem?_drop]
    constructor
    · intro h j hj hp
      rw [posRest, ← pd j]
      exact h j hj hp
    · intro h j hj hp
      rw [pd j, ← posRest]
      exact h j hj hp
  -- the read tags
  set Q0 := portTags P segs (entRd ent rd) (fun _ _ => 0) (p'.1, !p'.2) with hQ0
  set Q1 := portTags P segs (entRd ent rd) (fun _ _ => 0) p' with hQ1
  set Qr := rowTags P segs (entRd ent rd) (fun _ _ => 0) row with hQr
  have lQ0 : Q0.length = Lw := by
    rw [← lB0]
    exact (length_den_runSel_tagsL mr P segs (entRd ent rd) (fun _ _ => 0) _ (p'.1, !p'.2) ms0 ev hm0).symm
  have lQ1 : Q1.length = Lw := by
    rw [← lB1]; exact (length_den_runSel_tagsL mr P segs (entRd ent rd) (fun _ _ => 0) _ p' ms1 ev hm1).symm
  have hQ : rowTags P segs (entRd ent rd) (fun _ _ => 0) ((p'.1, !p'.2) :: p' :: row) = Q0 ++ (Q1 ++ Qr) := by
    rw [rowTags_cons, rowTags_cons]
  rw [hQ] at Rx
  set rdL : ℕ → Bool := fun k => (((Q0 ++ (Q1 ++ Qr))[k]?).map Prod.fst).getD false with hrdL
  have hread : ∀ k < Lw + Lw, rdL k = true → R₀.posOf F k = RT.posOf (B0 ++ (B1 ++ Rr)) k := by
    intro k hk hr
    have hk' : k < (Q0 ++ (Q1 ++ Qr)).length := by simp [lQ0, lQ1]; omega
    refine Rx k hk' ?_
    simp only [hrdL, List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some] at hr
    exact hr
  -- the decorated words with the members of the partners
  set B0' := mr.den P (pl (permLift (portPermL outP addr p') lamk) (p'.1, !p'.2))
    ((runSel segs (p'.1, !p'.2) ms1.reverse).map ev) with hB0'
  set B1' := mr.den P (pl lamk p') ((runSel segs p' ms0.reverse).map ev) with hB1'
  have lB0' : B0'.length = Lw := (length_den_runSelL HL _ (p'.1, !p'.2) ms1.reverse ev (by simp [hm1])).trans hLf
  have hd0 : TurnDiag Lw (RT.posOf (B0' ++ B1)) := turnDiag_runPairL hD hS hPL lamk p' ms1 ev hm1 Lw lB0'
  have hd1 : TurnDiag Lw (RT.posOf (B0 ++ B1')) := by
    have := turnDiag_runPairL hD hS hPL lamk p' ms0.reverse ev (by simp [hm0]) Lw
      (by rw [List.reverse_reverse]; exact lB0)
    rwa [List.reverse_reverse] at this
  have hrev : ∀ (l : List AccTerm) (j : ℕ), j < l.length → l.reverse.getD j .one = l.getD (l.length - 1 - j) .one := by
    intro l j hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  have eG : ∀ i < Lw + Lw, RT.posOf (B0 ++ (B1 ++ Rr)) i = RT.posOf (B0 ++ B1) i := fun i hi => by
    rw [← List.append_assoc, posOf_append_left _ _ (by simp [lB0, lB1]; omega)]
  have hG : ∀ k (hk : k < Lw + Lw), (TT[k]'(by omega)).1 = true → rdL k = false →
      RT.posOf (B0 ++ (B1 ++ Rr)) k = RT.posOf (B0 ++ (B1 ++ Rr)) (Lw + Lw - 1 - k) := by
    intro k hk he hr
    rw [eG k hk, eG _ (by omega)]
    by_cases hk1 : k < Lw
    · obtain ⟨i, hi, htag, hcong⟩ := runSel_letterL mr P segs (p'.1, !p'.2) (ms := ms0) (ms' := ms1.reverse) hm0
        (by simp [hm1]) ev ev _ (by rw [← hB0, lB0]; exact hk1)
      have hTk : (TT[k]'(by omega)) = ((ent (p'.1, !p'.2)).getD i false, rr (p'.1, !p'.2) i) := by
        have h' : TT[k]? = some ((ent (p'.1, !p'.2)).getD i false, rr (p'.1, !p'.2) i) := by
          rw [hTdef, List.getElem?_append_left (by omega), hT0]
          exact htag ent rr
        rw [List.getElem?_eq_getElem (by omega)] at h'
        exact Option.some.inj h'
      have hQk : rdL k = (entRd ent rd (p'.1, !p'.2)).getD i false := by
        have h' : (Q0 ++ (Q1 ++ Qr))[k]? = some ((entRd ent rd (p'.1, !p'.2)).getD i false, 0) := by
          rw [List.getElem?_append_left (by omega), hQ0]
          exact htag (entRd ent rd) (fun _ _ => 0)
        simp only [hrdL, h', Option.map_some, Option.getD_some]
      rw [hTk] at he
      simp only at he
      rw [hQk, entRd_getD, he, Bool.true_and] at hr
      have hi0 : i < ms0.length := by rw [hm0]; exact hi
      have hagr := hpair i hi0 (by simp only [he, ↓reduceIte, hr])
      have e1 : RT.posOf (B0 ++ B1) k = RT.posOf B0 k := posOf_append_left _ _ (by omega)
      have e2 : RT.posOf (B0' ++ B1) k = RT.posOf B0' k := posOf_append_left _ _ (by omega)
      have e3 : RT.posOf (B0 ++ B1) (Lw + Lw - 1 - k) = RT.posOf (B0' ++ B1) (Lw + Lw - 1 - k) := by
        have a := posOf_append_right B0 B1 (Lw - 1 - k)
        have b := posOf_append_right B0' B1 (Lw - 1 - k)
        rw [lB0, show Lw + (Lw - 1 - k) = Lw + Lw - 1 - k by omega] at a
        rw [lB0', show Lw + (Lw - 1 - k) = Lw + Lw - 1 - k by omega] at b
        rw [a, b]
      have c1 : RT.posOf B0 k = RT.posOf B0' k := hcong hagr
      rw [e1, c1, ← e2, hd0 k hk1, ← e3]
    · have hkL : Lw ≤ k := Nat.le_of_not_lt hk1
      have hk' : k - Lw < Lw := by omega
      have hm1' : Lw + Lw - 1 - k < Lw := by omega
      have hkk : Lw + (k - Lw) = k := by omega
      have hmm : Lw + Lw - 1 - (Lw + Lw - 1 - k) = k := by omega
      have hT0k : T0.length ≤ k := by rw [lT0]; exact hkL
      have hT1k : k - T0.length < T1.length := by rw [lT0, lT1]; exact hk'
      have hTk' : k < TT.length := by rw [lT]; omega
      have hQ0k : Q0.length ≤ k := by rw [lQ0]; exact hkL
      have hQ1k : k - Q0.length < Q1.length := by rw [lQ0, lQ1]; exact hk'
      have hlt : Lw + Lw - 1 - k < B0.length := by rw [lB0]; exact hm1'
      obtain ⟨i1, hi1, htag, hcong⟩ := runSel_letterL mr P segs p' (ms := ms1) (ms' := ms0.reverse) hm1
        (by simp [hm0]) ev ev _ (k := k - Lw) (by rw [← hB1, lB1]; exact hk')
      have hi1' : i1 < (segs p'.1).length := hi1
      have hn1 : (segs p'.1).length - 1 - ((segs p'.1).length - 1 - i1) = i1 := by omega
      have hin : (segs p'.1).length - 1 - i1 < (segs p'.1).length := by omega
      have hTk : (TT[k]'hTk') = ((ent p').getD i1 false, rr p' i1) := by
        have h' : TT[k]? = some ((ent p').getD i1 false, rr p' i1) := by
          rw [hTdef, List.getElem?_append_right hT0k, List.getElem?_append_left hT1k, lT0, hT1]
          exact htag ent rr
        rw [List.getElem?_eq_getElem hTk'] at h'
        exact Option.some.inj h'
      have hQk : rdL k = (entRd ent rd p').getD i1 false := by
        have h' : (Q0 ++ (Q1 ++ Qr))[k]? = some ((entRd ent rd p').getD i1 false, 0) := by
          rw [List.getElem?_append_right hQ0k, List.getElem?_append_left hQ1k, lQ0, hQ1]
          exact htag (entRd ent rd) (fun _ _ => 0)
        simp only [hrdL, h', Option.map_some, Option.getD_some]
      rw [hTk] at he
      simp only at he
      rw [hQk, entRd_getD, he, Bool.true_and] at hr
      have he0' : (ent (p'.1, !p'.2)).getD ((segs p'.1).length - 1 - i1) false = false := by
        have := mE ((segs p'.1).length - 1 - i1) hin
        rw [hn1, he] at this
        simpa using this.symm
      have hagr := hpair ((segs p'.1).length - 1 - i1) (by rw [hm0]; exact hin) (by
        simp only [he0', Bool.false_eq_true, ↓reduceIte]
        rw [hm1, hn1]
        exact hr)
      have hagr' : ev (ms1.getD i1 .one) = ev (ms0.reverse.getD i1 .one) := by
        rw [hrev ms0 i1 (by rw [hm0]; exact hi1'), hm0, hagr, hrev ms1 _ (by rw [hm1]; exact hin), hm1, hn1]
      have e1 : RT.posOf (B0 ++ B1) k = RT.posOf B1 (k - Lw) := by
        have := posOf_append_right B0 B1 (k - Lw)
        rwa [lB0, hkk] at this
      have e2 : RT.posOf (B0 ++ B1') k = RT.posOf B1' (k - Lw) := by
        have := posOf_append_right B0 B1' (k - Lw)
        rwa [lB0, hkk] at this
      have e3 := hd1 (Lw + Lw - 1 - k) hm1'
      rw [hmm] at e3
      have c1 : RT.posOf B1 (k - Lw) = RT.posOf B1' (k - Lw) := hcong hagr'
      have e4 : RT.posOf (B0 ++ B1') (Lw + Lw - 1 - k) = RT.posOf B0 (Lw + Lw - 1 - k) :=
        posOf_append_left B0 B1' hlt
      have e5 : RT.posOf (B0 ++ B1) (Lw + Lw - 1 - k) = RT.posOf B0 (Lw + Lw - 1 - k) :=
        posOf_append_left B0 B1 hlt
      rw [e1, c1, ← e2, ← e3, e4, e5]
  have hrestOf : ∀ N, AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (capNode e0 addr p' row x.1) y t []) Rr Tr (EnterLt N) → ∀ k (hk : k < TT.length), Lw + Lw ≤ k →
        EnterLt N TT[k] → R₀.posOf F k = RT.posOf (B0 ++ (B1 ++ Rr)) k := by
    intro N h k hk hk2 hp
    obtain ⟨j, hkj⟩ : ∃ j, k = Lw + Lw + j := ⟨k - (Lw + Lw), (Nat.add_sub_cancel' hk2).symm⟩
    have hj : j < Tr.length := by
      have hk' := hk
      rw [lT, hkj] at hk'
      exact Nat.lt_of_add_lt_add_left hk'
    have e2 : TT[k] = Tr[j] := by
      subst hkj
      exact hTrest j hj
    rw [e2] at hp
    rw [hkj]
    exact (restIff Tr _).mp h j hj hp
  have hAll : ∀ N, AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (capNode e0 addr p' row x.1) y t []) Rr Tr (EnterLt N) → ∀ m' ≤ N,
        AgreeOnD F (B0 ++ (B1 ++ Rr)) TT (EnterLt m') := fun N h =>
    enterLt_of_capD (by omega) hmirT (fun k hk => hTD k hk) hG hread AxT (hrestOf N h)
  have toRest : ∀ π : Bool × ℕ → Prop, AgreeOnD F (B0 ++ (B1 ++ Rr)) TT π →
      AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (capNode e0 addr p' row x.1) y t
        []) Rr Tr π := by
    intro π h
    refine (restIff Tr π).mpr fun j hj hp => h (Lw + Lw + j) (by omega) ?_
    rw [hTrest j hj]; exact hp
  have readRest : AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (capNode e0 addr p' row x.1) y t []) Rr Qr Entering := by
    refine (restIff Qr Entering).mpr fun j hj hp => Rx (Lw + Lw + j) (by simp [lQ0, lQ1]; omega) ?_
    have hq : (Q0 ++ (Q1 ++ Qr))[Lw + Lw + j]'(by simp [lQ0, lQ1]; omega) = Qr[j] := by
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      congr 1
      omega
    rw [hq]
    exact hp
  rw [show (capNodeW segs e0 addr ent p' row x).1 = capNode e0 addr p' row x.1 from rfl, hmem, hden]
  refine ⟨?_, fun N h => toRest _ (AxT N (hAll N h N le_rfl)), fun h e he => ?_,
    readRest⟩
  · rw [hflowC, List.length_drop, lF]; omega
  · have hE : AgreeOnD F (B0 ++ (B1 ++ Rr)) TT Entering :=
      agreeOnD_entering.mpr fun N => hAll N (agreeOnD_entering.mp h N) N le_rfl
    have hEx := Ex (by rw [hT]; exact hE)
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    show Cr ρ (capNode e0 addr p' row x.1) y e'.2.1 e'.2.2 ((capF ent p' x e'.1).eval leaf fr)
    rw [hfr2]
    refine hCrCap ρ p' row x.1 y _ _ _ ?_
    rcases List.mem_append.mp he' with he' | he'
    · exact hEx e' he'
    -- all letters of the two capped ports agree, so the two ends read the same slots
    have hall : ∀ k < Lw + Lw, R₀.posOf F k = RT.posOf (B0 ++ (B1 ++ Rr)) k := by
      intro k hk
      have hkT : k < TT.length := by omega
      by_cases hek : (TT[k]'hkT).1 = true
      · exact hE k hkT hek
      · exact AxT (TT[k]'hkT).2 (fun j hj hp => hE j hj hp.1) k hkT
          ⟨by simpa using hek, le_rfl⟩
    have hv : B0.map (fun s => (s.2 : ℕ)) = B0'.map (fun s => (s.2 : ℕ)) := by
      refine List.ext_getElem (by simp [lB0, lB0']) fun k h₁ h₂ => ?_
      rw [List.length_map, lB0] at h₁
      have e3 : RT.posOf (B0 ++ B1) (Lw + Lw - 1 - k) = RT.posOf (B0' ++ B1) (Lw + Lw - 1 - k) := by
        have a := posOf_append_right B0 B1 (Lw - 1 - k)
        have b := posOf_append_right B0' B1 (Lw - 1 - k)
        rw [lB0, show Lw + (Lw - 1 - k) = Lw + Lw - 1 - k by omega] at a
        rw [lB0', show Lw + (Lw - 1 - k) = Lw + Lw - 1 - k by omega] at b
        rw [a, b]
      have p1 : RT.posOf B0 k = RT.posOf B0' k := by
        rw [← posOf_append_left B0 B1 (by omega), ← eG k (by omega), ← hall k (by omega), hTD k (by omega),
          hall (Lw + Lw - 1 - k) (by omega), eG (Lw + Lw - 1 - k) (by omega), e3, ← hd0 k h₁,
          posOf_append_left B0' B1 (by omega)]
      have q : ∀ (A : SelWord RT) (hk : k < A.length), RT.posOf A k = (A[k].2 : ℕ) := fun A hk => by
        simp [RecordDatum.posOf, List.getElem?_eq_getElem hk]
      simp only [List.getElem_map]
      rw [← q B0 (by omega), ← q B0' (by omega), p1]
    refine hlive leaf fr' hA' ?_ x.1 (y.take n) hEx e' he'
    rw [h0, h1]
    exact hv

end CapL

end SymPlGH.Record.Direct
