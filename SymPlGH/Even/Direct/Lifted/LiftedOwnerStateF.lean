module

public import SymPlGH.Even.Direct.Lifted.LiftedFlowAtF
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerClauses

/-!
# The owners of the elimination in order at the lifts off the cut pairs

Lemmas 14.34 and 14.37, read at the lifts.

At an owner whose circles are cut, the returns of the circles are not among the carried positions assumed, and the
oracle turn tuple is compatible only off the cut pairs (`ElimStateOKFL`). The read layers of the cuts and the reads of
the owner are trees of readers, compatible at every lift; the cap carries its source off the pairs
(`flowAtFL_cutCap`, `recipeFlowsFL_cutCap`), a node with its reads carries its input to its row off the pairs
(`flowAtFL_withReads`), an owner its empty source to its row (`flowAtFL_owner`), and an owner is in order off the
pairs at the carried positions given (`elimStateOKFL_of_flowAt`, `stateOK_ownerFL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section CutCapF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)

/-- **A compiled cap with the read layers of its cuts carries its input at the lifts off the pairs** (as
`flowAtL_cutCap`): the read layers read their letters at the positions of the input, and the cap carries the input to
the empty word off the pairs. -/
theorem flowAtFL_cutCap (hact1 : ∀ t, act t 1 = 1) (letter : ℕ × Bool → Fin R₀.letters) (A : ℕ) (ρ : H) (tb : ℕ)
    (u : List (Fin R₀.letters)) (W : SelWord RT) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (ys : List (List (Fin d))) (tls : List (List (Fin d))) (yc tc : List (Fin d)),
      ys.length = ts.length → tls.length = ts.length →
      (∀ (i : ℕ) (t : ℕ × ℕ × ℕ) (yl tl : List (Fin d)), ts[i]? = some t → ys[i]? = some yl → tls[i]? = some tl →
        yl.length = nVars (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) ∧
        tl.length = nTurns X ws letterCup (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) ∧
        ReadsAtL ws sm (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) yl u W) →
      FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
        (.cap (A, false)) tb yc tc u
        [] W [] →
      FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ (cutCap letter A ts)
        tb (ys.flatten ++ yc) (tls.flatten ++ tc) u [] W []
  | [], [], [], yc, tc, _, _, _, hcap => by simpa [cutCap] using hcap
  | t :: ts, yl :: ys, tl :: tls, yc, tc, hy, ht, hL, hcap => by
      obtain ⟨hyl, htl, hR⟩ := hL 0 t yl tl rfl rfl rfl
      have IH := flowAtFL_cutCap hact1 letter A ρ tb u W ts ys tls yc tc (by simpa using hy) (by simpa using ht)
        (fun i t' yl' tl' h1 h2 h3 => hL (i + 1) t' yl' tl' (by simpa using h1) (by simpa using h2)
          (by simpa using h3)) hcap
      have hc : IsReadTree (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) := by
        simp [cutLayer, readPiece, IsReadTree]
      have hf := flowAtL_readTree T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm hact1 hc
        ρ yl tl u W hR
      simp only [cutCap, List.flatten_cons, List.append_assoc]
      have hn : nTurns X ws letterCup (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) = 0 :=
        nTurns_readTree X ws letterCup _ hc
      exact flowAtFL_comp hyl htl
        (flowAtFL_of_flowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free tb hf)
        (by rw [hn, Nat.add_zero]; exact IH)
  | [], _ :: _, _, _, _, hy, _, _, _ => absurd hy (by simp)
  | [], [], _ :: _, _, _, _, ht, _, _ => absurd ht (by simp)
  | _ :: _, [], _, _, _, hy, _, _, _ => absurd hy (by simp)
  | _ :: _, _ :: _, [], _, _, _, ht, _, _ => absurd ht (by simp)

end CutCapF

section RecipeCapF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT) (free : List ℕ)

/-- **A cap of a recipe compiled with the read layers of its cuts carries its source off the pairs** (as
`recipeFlowsL_cutCap`). -/
theorem recipeFlowsFL_cutCap (hact1 : ∀ t, act t 1 = 1) {ρ : H} (w offW offV offT : ℕ) (ms : List AccTerm)
    (ys : List (List (Fin d))) (yc : List (Fin d))
    (hy : (y.drop offV).take (nVars (recipeC NT ws ra cutsAt (.cap w))) = ys.flatten ++ yc)
    (hys : ys.length = (cutsAt w).length)
    (hO : ∀ k, offW ≤ k → k < offW + 4 * (cutsAt w).length → O k = [])
    (hL : ∀ (i : ℕ) (t : ℕ × ℕ × ℕ) (yl : List (Fin d)), ((cutsAt w).map Prod.snd)[i]? = some t → ys[i]? = some yl →
      yl.length = nVars (cutLayer (S := R₀.signature) (readLetterAt NT ws (t.2.1, false)) (ra w) t) ∧
      ReadsAtL ws sm (cutLayer (S := R₀.signature) (readLetterAt NT ws (t.2.1, false)) (ra w) t) yl
        (sideLetters X ws (srcPorts ra (.cap w))) (sideDenL mr P outP pl segs ρ (srcPorts ra (.cap w)) ms ev))
    (hcap : FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
      (.cap (ra w, false))
      offT yc (oracleTurns hr (SelAlg.explicit RT) O (CExpr.cap (S := R₀.signature) (ra w, false))
      (offW + 4 * (cutsAt w).length))
      (sideLetters X ws (srcPorts ra (.cap w))) [] (sideDenL mr P outP pl segs ρ (srcPorts ra (.cap w)) ms ev) []) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv mr P pl ev y O ρ (.cap w) offW offV offT ms := by
  simp only [RecipeFlowsFL]
  have hc : recipeC NT ws ra cutsAt (.cap w) = cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) := rfl
  have hlen : ((cutsAt w).map Prod.snd).length = (cutsAt w).length := List.length_map _
  rw [hy, hc, oracleTurns_cutCap hr O (readLetterAt NT ws) (ra w) _ offW (by rw [hlen]; exact hO), hlen]
  have h := flowAtFL_cutCap T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free hact1
    (readLetterAt NT ws) (ra w) ρ offT (sideLetters X ws (srcPorts ra (.cap w)))
    (sideDenL mr P outP pl segs ρ (srcPorts ra (.cap w)) ms ev) ((cutsAt w).map Prod.snd) ys (ys.map fun _ => [])
    yc _ (by rw [hys, hlen]) (by rw [List.length_map, hys, hlen])
    (fun i t yl tl h1 h2 h3 => by
      obtain ⟨hl, hR⟩ := hL i t yl h1 h2
      have htl : tl = [] := by
        rw [List.getElem?_map, h2] at h3
        exact (Option.some.inj h3).symm
      refine ⟨hl, ?_, hR⟩
      rw [htl, nTurns_readTree X ws letterCup _ (by simp [cutLayer, readPiece, IsReadTree])]
      rfl)
    hcap
  have hf : (ys.map fun _ => ([] : List (Fin d))).flatten = [] := by simp
  rw [hf, List.nil_append] at h
  exact h

end RecipeCapF

section ReadsF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)

/-- **A node with its reads carries its input to the row of its ports off the pairs** (as `flowAtL_withReads`). -/
theorem flowAtFL_withReads (hact1 : ∀ t, act t 1 = 1) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool)
    (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (ρ : H) (tb : ℕ) (u U : List (Fin R₀.letters)) (Ain A : SelWord RT)
    (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))), (∀ st ∈ pieces, readPort endOf st ∈ row →
      (Y st).length =
        nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
      ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
        (Y st) U A) →
    ∀ (c : CExpr R₀.signature) (yc tc : List (Fin d)),
      yc.length = nVars c → tc.length = nTurns X ws letterCup c →
      FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ c tb yc tc u U Ain A →
      FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
        (withReads letter endOf e0 addr row pieces c) tb
        (yc ++ (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y) tc u U Ain A
  | [], _, c, yc, tc, _, _, h => by simpa [withReads] using h
  | st :: pieces, hY, c, yc, tc, hyc, htc, h => by
      have hw : withReads letter endOf e0 addr row (st :: pieces) c =
          withReads letter endOf e0 addr row pieces (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp [withReads, List.foldl_cons]
      rw [hw]
      by_cases hm : readPort endOf st ∈ row
      · simp only [hm, ↓reduceIte, List.filter_cons, decide_true, List.flatMap_cons, ← List.append_assoc]
        obtain ⟨hl, hR⟩ := hY st List.mem_cons_self hm
        have hlay : IsReadTree (readLayer (S := R₀.signature) e0 addr (readPort endOf st)
            (readPieceOf letter endOf st) row) :=
          isReadTree_readLayer e0 addr _ (isReadTree_readPiece _ _) row
        have hL := flowAtL_readTree T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm hact1
          hlay ρ (Y st) [] U A hR
        have hC := flowAtFL_comp hyc htc h
          (flowAtFL_of_flowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free _ hL)
        rw [List.append_nil] at hC
        refine flowAtFL_withReads hact1 letter endOf e0 addr row ρ tb u U Ain A Y pieces
          (fun st' h' => hY st' (List.mem_cons_of_mem _ h')) _ _ _ ?_ ?_ hC
        · simp [nVars_comp_eq, hyc, hl]
        · simp only [nTurns, wordCoords, List.length_append, List.length_map] at htc ⊢
          have := nTurns_readTree X ws letterCup _ hlay
          simp only [nTurns] at this
          omega
      · simp only [hm, ↓reduceIte, List.filter_cons, decide_false]
        exact flowAtFL_withReads hact1 letter endOf e0 addr row ρ tb u U Ain A Y pieces
          (fun st' h' => hY st' (List.mem_cons_of_mem _ h')) c yc tc hyc htc h

end ReadsF

section OwnerF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsR : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT) (free : List ℕ)

/-- **An owner with its reads carries the empty word to its row at a right lift off the pairs** (as
`flowAtL_owner`). -/
theorem flowAtFL_owner (hact1 : ∀ t, act t 1 = 1) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (r : SymPlGH.Record.Direct.Expr)
    (ρ : H) (U : List (Fin R₀.letters)) (A : SelWord RT) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d))
    (hylen : nVars (recipeC NT ws ra cutsAt r) ≤ y.length)
    (hR : RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra
      cutsAt segsR cw cv mr P pl ev y O ρ r 0 0 0 [])
    (hu0 : sideLetters X ws (srcPorts ra r) = []) (hA0 : sideDenL mr P outP pl segsR ρ (srcPorts ra r) [] ev = [])
    (hU : sideLetters X ws (tgtPorts ra r) = U)
    (hside : sideDenL mr P outP pl segsR ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segsR cw cv r 0 0 []) ev = A)
    (htl : (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt r) 0).length =
      nTurns X ws letterCup (recipeC NT ws ra cutsAt r))
    (hY : ∀ st ∈ pieces, readPort endOf st ∈ row →
      (Y st).length =
        nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
      ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
        (Y st) U A)
    (hyR : y = y.take (nVars (recipeC NT ws ra cutsAt r)) ++
      (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y) :
    FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
      (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) 0 y
      (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt r) 0) [] U [] A := by
  have h1 := pass_flow_fl T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra
    cutsAt segsR cw cv mr P pl ev y O ρ r 0 0 0 [] (by simpa using hylen) hR
  rw [List.drop_zero, hu0, hA0, hU, hside] at h1
  have h2 := flowAtFL_withReads T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free hact1
    letter endOf e0 addr row ρ 0 [] U [] A Y pieces hY (recipeC NT ws ra cutsAt r) _ _
    (by rw [List.length_take]; omega) htl h1
  rw [← hyR] at h2
  exact h2

end OwnerF

section StateF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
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
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H}
  (sm : Fin R₀.letters → Bool)

/-- **A node is in order at the lifts off the pairs `free` at the carried positions `ER` from its flow off the
pairs** (as `elimStateOKL_of_flowAt`). -/
theorem elimStateOKFL_of_flowAt (free : List ℕ) (ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀)
    (runs : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1) (keys : KeysOK x)
    (vars : ∀ e ∈ x.2.2.2, e.2.2 < nVars x.1) (hout : outP x.1 = rowPermL outP addr row)
    (fits : ∀ (ρ : H) (leaf fr : ℕ → mr.M), Adm ρ x.1 leaf fr →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x)
        (TurnLettersL T inProgram outP X ws letterCup) ρ x.1 0)
    (U : List (Fin R₀.letters)) (hun : ∀ a ∈ U, sm a = false)
    (H : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      (∀ e ∈ ER, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
      FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ x.1 0 y
        (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) [] U []
        (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr))) :
    ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ free ER row x := by
  refine ⟨runs, keys, vars, hout, fits ρ, fun leaf fr y hA hR hC => ?_⟩
  obtain ⟨hcomp, hflow⟩ := H ρ leaf fr y hA hR hC [] ⟨rfl, rfl, fun i a hi _ => absurd hi (by simp)⟩
  exact ⟨hcomp, hflow.length, hflow.posOf_eq sm hun⟩

end StateF

section OwnerStateF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H}
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (carriesR : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)

/-- **An owner is in order at the lifts off the pairs `free` at the carried positions `ER`** (as `stateOK_ownerL`):
its recipe with its reads carries the empty word to its row off the pairs at every right lift at which the carried
positions `ER` hold. -/
theorem stateOK_ownerFL (free : List ℕ) (ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (letter : ℕ × Bool → Fin R₀.letters)
    (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (r : SymPlGH.Record.Direct.Expr) (mss : List (List AccTerm))
    (hW : WordsOK NT ws ra cutsAt segsAt P X carriesR r)
    (hA : AtomsOK NT ws ra cutsAt segsAt cw cv tabV rail TableOK r 0 0 [])
    (hl0 : ([] : List AccTerm).length = (r.segSrc segsAt ra).length)
    (runs : List.Forall₂ (fun q ms => ms.length = (segsAt (addr q.1)).length) row mss)
    (hout : outP (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) = rowPermL outP addr row)
    (fits : ∀ (ρ : H) (leaf fr : ℕ → mr.M),
      Adm ρ (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) leaf fr →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
        (nodeOL mr outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
          passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
            readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
              (recipeC NT ws ra cutsAt r)))
        (TurnLettersL T inProgram outP X ws letterCup) ρ
        (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) 0)
    (U : List (Fin R₀.letters)) (hun : ∀ a ∈ U, sm a = false)
    (hO0 : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (k : ℕ), wordCount (recipeC NT ws ra cutsAt r) ≤ k →
      nodeOL mr outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
          passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
            readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
              (recipeC NT ws ra cutsAt r)) k = [])
    (hflow : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)),
      Adm ρ (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) leaf fr →
      Rd ρ leaf (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) y →
      (∀ e ∈ ER, Cr ρ (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) y e.2.1 e.2.2
          (e.1.eval leaf fr)) →
      FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
        (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) 0 y
        (oracleTurns hr (SelAlg.explicit RT)
          (nodeOL mr outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
            passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
            passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
              readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
                (recipeC NT ws ra cutsAt r))) (recipeC NT ws ra cutsAt r) 0) [] U []
        (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss (AccTerm.eval leaf fr))) :
    ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      (fun e => segPairs (segsAt (addr e))) addr Rd Cr ρ free ER row
      (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
        passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
        passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
          readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
            (recipeC NT ws ra cutsAt r)) := by
  obtain ⟨hruns, hkeys, hvars⟩ := clauses_ownerL NT ws ra cutsAt segsAt cw cv tabV rail P X carriesR TableOK addr hws
    letter endOf e0 row pieces r mss hW hA hl0 runs
  refine elimStateOKFL_of_flowAt T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm
    wv pl _ addr Rd Cr sm free ER row _ hruns hkeys hvars hout fits U hun fun ρ leaf fr y hAd hRd hCr => ?_
  rw [oracleTurns_withReads hr _ letter endOf e0 addr row pieces _ (hO0 ρ leaf fr)]
  exact hflow ρ leaf fr y hAd hRd hCr

end OwnerStateF

end SymPlGH.Record.Direct
