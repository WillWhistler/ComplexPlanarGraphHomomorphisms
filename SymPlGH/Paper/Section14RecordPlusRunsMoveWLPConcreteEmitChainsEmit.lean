module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitChainsExpr
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitExpr
public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach

/-!
# The chains of the diagram with the emitted vector of an unshaded doubled leaf (Lemma 14.40, (R3))

Let the content `C` of the bigon be replaced by the emitted vector `E = emitE side B₀ H₀ J` before its last rotation,
with the readout leaf of (B2) on the node `pD` of `M^∨` read beside it (`Record.SwapContent`), where the runs of the
map `J` of the aligned form follow those of `C` (`FormRunsS`), the base vector `B₀` and the gathering map `H₀` carry no
occurrence of a node of the program, `pM` is the letter of `M` and `pD` its dual, and neither occurs in the diagram
before the emission. Then the diagram with the emitted vector has its chains (`Record.SwapContent.chains_emit`):

* a node other than `pM` and `pD` occurs in `E` only inside `J`, and its occurrences go back to `C` and forth through
  the runs of the form (`Record.SwapContent.chains`);
* the nodes `pM` and `pD` occur once in the identity on `M^∨` and once at the readout leaf, which stand at the same
  letters of the target and of the reading, and at most once at the cup, which the band of the composite joins to the
  identity (`emitE_band_left`, `emitE_band_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- A node occurs in its own port once, from its first letter. -/
theorem portOccs_self_node (ws : WordProgram) (Q : ℕ) : portOccs ws Q (Q, false) = [(0, false)] := by
  unfold portOccs
  simp only [subOcc, Bool.false_eq_true, ite_false]
  cases h : ws.getD Q .empty with
  | cat a b =>
    simp only []
    by_cases ha : a < Q <;> by_cases hb : b < Q <;>
      simp [ha, hb, subOcc_of_lt ws _ a, subOcc_of_lt ws _ b]
  | dual a =>
    simp only []
    by_cases ha : a < Q <;> simp [ha, subOcc_of_lt ws _ a]
  | _ => simp

/-- A letter node reaches only itself. -/
theorem progReach_letter {ws : WordProgram} {p q : ℕ} (hp : ∃ c o, ws.getD p .empty = .letter c o)
    (h : ProgReach ws p q) : q = p := by
  obtain ⟨c, o, hl⟩ := hp
  cases h with
  | refl => rfl
  | catL h' _ => rw [hl] at h'; cases h'
  | catR h' _ => rw [hl] at h'; cases h'
  | dual h' _ => rw [hl] at h'; cases h'

/-- The dual of a letter node reaches only itself and the letter. -/
theorem progReach_dual_letter {ws : WordProgram} {pM pD q : ℕ} (hM : ∃ c o, ws.getD pM .empty = .letter c o)
    (hD : ws.getD pD .empty = .dual pM) (h : ProgReach ws pD q) : q = pD ∨ q = pM := by
  cases h with
  | refl => exact .inl rfl
  | catL h' _ => rw [hD] at h'; cases h'
  | catR h' _ => rw [hD] at h'; cases h'
  | dual h' h'' =>
    rw [hD] at h'
    cases h'
    exact .inr (progReach_letter hM h'')

section Emit

variable {s s' : Record} {fi κ₀ pD pM oJ : ℕ} {side : Bool} {E C B₀ H₀ J : CExpr P.R.signature}
  {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE : List ((ℕ × ℕ) × Bool)}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **The diagram with the emitted vector has its chains** (see the head of the file). -/
theorem Record.SwapContent.chains_emit
    (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C NewE GoneC bE fE TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)))
    (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hE : E = emitE side B₀ H₀ J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD))
    (hoJ : oJ = emitOJ side B₀ H₀)
    (hr : Record.WRibbonsChain Cat K s) (shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hBw : Backward s.program)
    (hpM : ∃ c o, s.program.getD pM .empty = .letter c o) (hpD : s.program.getD pD .empty = .dual pM)
    (hMD : pM < pD) (hDl : pD < s.program.length)
    (hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program q) B)
    (hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H₀ (Cat.flatAddr s.program q) B)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x) (noD : ∀ p x, ¬ Record.WOcc Cat K s pD p x)
    (hlen : side = false → (runSrc (Cat.plusProgram s.program) J 0).length =
      (runTgt (Cat.plusProgram s.program) H₀ 0).length +
        (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pM, false)).length) :
    Record.WRibbonsChain Cat K s' := by
  subst hE hoJ
  have hMl : pM < s.program.length := hMD.trans hDl
  -- the occurrences in the ports of `pM` and `pD`
  have hfMD : (Cat.flatAddr s.program pM) < (Cat.flatAddr s.program pD) := (hFC s.program hBw pM hMl pD hDl).2.2 hMD
  have noReach : ∀ q < s.program.length, q ≠ pM → q ≠ pD → ∀ b,
      portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) ((Cat.flatAddr s.program pM), b) = [] ∧ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) ((Cat.flatAddr s.program pD), b) = [] := by
    intro q hq h1 h2 b
    refine ⟨hFR s.program hBw pM q hMl hq (fun h => h1 (progReach_letter hpM h)) b,
      hFR s.program hBw pD q hDl hq (fun h => ?_) b⟩
    rcases progReach_dual_letter hpM hpD h with h | h
    · exact h2 h
    · exact h1 h
  have occDD : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pD) ((Cat.flatAddr s.program pD), false) = [(0, false)] := by
    rw [(hFC s.program hBw pD hDl pD hDl).2.1 pM hpD, if_pos rfl, portOccs_of_lt _ (by exact hfMD),
      List.append_nil]
  have occMD : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pM) ((Cat.flatAddr s.program pD), false) = [(0, true)] := by
    rw [(hFC s.program hBw pD hDl pM hMl).2.1 pM hpD, if_neg (Nat.ne_of_gt hMD), List.nil_append,
      portOccs_true_eq, portOccs_self_node]
    simp
  have occDM : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pD) ((Cat.flatAddr s.program pM), false) = [] := portOccs_of_lt _ (by exact hfMD)
  have occMM : portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program pM) ((Cat.flatAddr s.program pM), false) = [(0, false)] := portOccs_self_node _ _
  have hlenD : Record.itemLen Cat s pD = (portWordAt (Cat.plusProgram s.program) ((Cat.flatAddr s.program pD), false)).length := by
    rw [itemLen_eq_qLen hDl, portWordAt_length]
  have hTE : TE.length = (portWordAt (Cat.plusProgram s.program) ((Cat.flatAddr s.program pD), false)).length := by rw [H.tgtLenT, hlenD]
  have hfi' : fi < s'.faces.length := by rw [H.length]; exact H.fi_lt
  have hEfi : Record.nodeTagged Cat K s' (Record.faceContent s' fi) =
      emitE side B₀ H₀ J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD) := H.content_fi
  have hCfi : Record.nodeTagged Cat K s (Record.faceContent s fi) = C := H.oldC
  -- no old occurrence of `pM` or `pD`
  have no_old : ∀ q, (q = pM ∨ q = pD) → 0 < Record.itemLen Cat s q → ∀ B, ¬ Record.WBlockAt Cat K s q B := by
    intro q hq hpos B hB
    have hql : q < s.program.length := by rcases hq with rfl | rfl <;> assumption
    have := wOcc_of_wBlockAt Cat K hql hB hpos
    rcases hq with rfl | rfl
    · exact noM _ _ this
    · exact noD _ _ this
  refine H.chains hr shared (fun q => q < s.program.length ∧ q ≠ pM ∧ q ≠ pD)
    (fun q B => bBack q (unshiftB (emitOJ side B₀ H₀) B)) (fun q B => shiftB (emitOJ side B₀ H₀) (bFwd q B))
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- an old occurrence of `E` lies in `J` and goes back to `C`
    rintro q ⟨hq, h1, h2⟩ B hB
    rcases emitE_occ_cases hB with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact absurd h (hB₀ q hq B')
    · exact absurd h (hH₀ q hq B')
    · cases side <;> simp [emitCup, (noReach q hq h1 h2 false).1, (noReach q hq h1 h2 false).2] at h
    · simp [(noReach q hq h1 h2 false).2] at h
    · exact X.block q hq _ h
  · rintro q ⟨hq, -, -⟩ B B' hB hB' hs
    exact emitE_chainLinked_J (X.step q hq B B' hB hB' hs)
  · rintro q ⟨hq, h1, h2⟩ B hB
    rcases emitE_occ_cases hB with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨hl, h⟩
    · exact absurd h (hB₀ q hq B')
    · exact absurd h (hH₀ q hq B')
    · cases side <;> simp [emitCup, (noReach q hq h1 h2 false).1, (noReach q hq h1 h2 false).2] at h
    · simp [(noReach q hq h1 h2 false).2] at h
    · have := emitE_chainLinked_J (side := side) (B₀ := B₀) (H₀ := H₀) (fM := Cat.flatAddr s.program pM) (fD := Cat.flatAddr s.program pD)
        (X.backFwd q hq _ h)
      rwa [shiftB_unshiftB hl] at this
  · rintro q ⟨hq, -, -⟩ B ks hB hks
    obtain ⟨D, hD, hDt, hDc⟩ := X.tgtBlock q hq B ks hB hks
    refine ⟨shiftB (emitOJ side B₀ H₀) D, emitE_occAt_J hD, fun p hp => ?_, emitE_chainLinked_J hDc⟩
    obtain ⟨a, ha⟩ := hDt p hp
    have hlt : ks p < (runTgt (Cat.plusProgram s.program) J 0).length := (List.getElem?_eq_some_iff.mp ha).1
    refine ⟨a, ?_⟩
    rw [emitE_runTgt]
    cases side with
    | true =>
      simp only [ite_true, swapOff]
      rw [List.getElem?_append_right (by simp [lettersAt]; omega)]
      simp only [lettersAt, List.length_map, List.length_range, hTE, Nat.add_sub_cancel_left,
        List.getElem?_map, ha, Option.map_some]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, swapOff, Nat.zero_add]
      rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, ha]
      rfl
  · rintro q ⟨hq, h1, h2⟩
    exact (noReach q hq h1 h2 false).2
  · -- the nodes `pM` and `pD`
    intro q hq hO hsh hocc B₁ B₂ hB₁ hB₂
    have hqs : q < s.program.length := by rw [← H.program]; exact hq
    have hqMD : q = pM ∨ q = pD := by
      by_contra hc
      push Not at hc
      exact hO ⟨hqs, hc.1, hc.2⟩
    have hpos : 0 < Record.itemLen Cat s q := by
      obtain ⟨p, x, hx⟩ := hocc
      have := wOcc_lt_itemLen hq hx
      rw [H.itemLen] at this; omega
    have hlenq : Record.itemLen Cat s q = ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length := itemLen_eq_qLen hqs
    -- the occurrence at the identity
    obtain ⟨kq, hkq⟩ : ∃ kq, portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) ((Cat.flatAddr s.program pD), false) = [kq] := by
      rcases hqMD with rfl | rfl
      · exact ⟨_, occMD⟩
      · exact ⟨_, occDD⟩
    have hkqle := portOccs_le_length (ws := Cat.plusProgram s.program) _ _ kq (by rw [hkq]; exact List.mem_singleton_self _)
    have hI : Record.WBlockAt Cat K s' q (.content fi ⟨emitIL side B₀ H₀ J, 0, kq.1, kq.2⟩) := by
      refine ⟨hfi', ?_⟩
      rw [hEfi, H.program]
      exact emitE_occAt_ident (by rw [hkq]; exact List.mem_singleton_self _)
    have liftStep : ∀ Y Y', OccAt (Cat.plusProgram s.program) (emitE side B₀ H₀ J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD)) (Cat.flatAddr s.program q) Y →
        OccAt (Cat.plusProgram s.program) (emitE side B₀ H₀ J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD)) (Cat.flatAddr s.program q) Y' →
        ChainStep (Cat.plusProgram s.program) (emitE side B₀ H₀ J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD)) (Cat.flatAddr s.program q) Y Y' →
        Record.WChainLinked Cat K s' q (.content fi Y) (.content fi Y') := by
      intro Y Y' hY hY' hs
      refine Relation.EqvGen.rel _ _ ⟨⟨hfi', ?_⟩, ⟨hfi', ?_⟩, rfl, ?_⟩ <;> rw [hEfi, H.program] <;> assumption
    -- every occurrence is chained to the one at the identity
    have toI : ∀ B, Record.WBlockAt Cat K s' q B →
        Record.WChainLinked Cat K s' q B (.content fi ⟨emitIL side B₀ H₀ J, 0, kq.1, kq.2⟩) := by
      intro B hB
      cases B with
      | content f Y =>
        by_cases hf : f = fi
        · subst hf
          have hY := hB.2
          rw [hEfi, H.program] at hY
          rcases emitE_occ_cases hY with ⟨B', h⟩ | ⟨B', h⟩ | ⟨hl, hp0, h⟩ | ⟨hl, hp0, h⟩ | ⟨-, h⟩
          · exact absurd h (hB₀ q hqs B')
          · exact absurd h (hH₀ q hqs B')
          · -- at the cup
            obtain ⟨leaf, port, off, rev⟩ := Y
            simp only at hl hp0 h
            subst hl hp0
            cases side with
            | true =>
              simp only [emitCup, ite_true] at h
              rw [hkq, List.mem_singleton] at h
              subst h
              have hle := portOccs_le_length (ws := Cat.plusProgram s.program) _ _ (off, rev)
                (by rw [hkq]; exact List.mem_singleton_self _)
              exact liftStep _ _ hY (by have := hI.2; rw [hEfi, H.program] at this; exact this)
                (emitE_band_right (by simpa using hle))
            | false =>
              simp only [emitCup, Bool.false_eq_true, ite_false] at h
              rcases hqMD with rfl | rfl
              · rw [occMM, List.mem_singleton] at h
                rw [occMD] at hkq
                obtain rfl : kq = (0, true) := (List.singleton_inj.mp hkq).symm
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                have hle := portOccs_le_length (ws := Cat.plusProgram s.program) _ _ (0, true) (by rw [occMD]; exact List.mem_singleton_self _)
                exact liftStep _ _ hY (by have := hI.2; rw [hEfi, H.program] at this; exact this)
                  (emitE_band_left (by rw [portWordAt_length]) (by rw [portWordAt_length]; simpa using hle)
                    (hlen rfl))
              · rw [occDM] at h; cases h
          · -- at the identity
            obtain ⟨leaf, port, off, rev⟩ := Y
            simp only at hl hp0 h
            subst hl hp0
            rw [hkq, List.mem_singleton] at h
            subst h
            exact Relation.EqvGen.refl _
          · exact absurd (show Record.WBlockAt Cat K s q
                (.content f (bBack q (unshiftB (emitOJ side B₀ H₀) Y))) from
                ⟨H.fi_lt, by rw [hCfi]; exact X.block q hqs _ h⟩) (no_old q hqMD hpos _)
        · exact absurd ((H.content_iff hf).mp hB) (no_old q hqMD hpos _)
      | side κ c off rev =>
        by_cases hκ : κ = κ₀
        · subst hκ
          have hk := H.side_new hB
          rw [hkq, List.mem_singleton] at hk
          have hc : c = 2 := by
            obtain ⟨⟨p'', hp'', -⟩ | ⟨p'', d, -, hc'⟩, -⟩ := hB
            · exact absurd ((H.cross κ p'').mp hp'') (H.freshCross p'')
            · exact hc'
          subst hc
          refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hI, hB, fun p hp => ?_⟩)
          rw [H.itemLen] at hp
          have hp' : p < ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length := by rw [← hlenq]; exact hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk.symm
          set i := if kq.2 then kq.1 + ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length - 1 - p else kq.1 + p with hi
          have hiD : i < (portWordAt (Cat.plusProgram s.program) ((Cat.flatAddr s.program pD), false)).length := by
            simp only [hi]; split <;> omega
          have hiP : i < Record.itemLen Cat s pD := by rw [hlenD]; exact hiD
          have hsw : (swapSlots Cat s κ pD)[i]? = some (κ, 2, i) := by
            simp [swapSlots, hiP, readSide]
          refine ⟨hfi', ?_⟩
          simp only [H.itemLen, H.program, hEfi, emitE_runTgt]
          cases side with
          | true =>
            refine ⟨i, false, ?_, ?_⟩
            · simp only [ite_true]
              rw [List.getElem?_append_left (by simp [lettersAt]; omega), emitLetters_getElem? hiD]
              simp [blockLetter, hi]
            · rw [H.slots]; simp only [ite_true]
              rw [List.getElem?_append_left (by simp [swapSlots]; omega), hsw]
              simp [hi, hlenq]
          | false =>
            refine ⟨(runTgt (Cat.plusProgram s.program) J 0).length + i, false, ?_, ?_⟩
            · simp only [Bool.false_eq_true, ite_false]
              rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
                emitLetters_getElem? hiD]
              simp [blockLetter, hi]
            · have hO := H.lenOE
              rw [List.length_map] at hO
              rw [H.slots]; simp only [Bool.false_eq_true, ite_false]
              rw [List.getElem?_append_right (by omega), show (runTgt (Cat.plusProgram s.program) J 0).length + i -
                (Record.readingSlots Cat s fi).length = i by omega, hsw]
              simp [hi, hlenq]
        · exact absurd ((H.side_iff hκ).mp hB) (no_old q hqMD hpos _)
    exact Relation.EqvGen.trans _ _ _ (toI B₁ hB₁) (Relation.EqvGen.symm _ _ (toI B₂ hB₂))

end Emit

end SymPlGH.Paper.Section14Record
