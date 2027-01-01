module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitChainsEmit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitNoneLOuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitNoneROuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOcc

/-!
# The chains of the diagram with the emitted vector without another wire (Lemma 14.40, (R3))

The chains of the diagram with the emitted vector hold for every shape of the emitted vector whose occurrences lie in
a box `B₀` without occurrences of nodes of the program, at a cup, at the identity on `M^∨` or inside the map `J`,
whose target is that of `J` moved with the letters of the identity beside it, and whose cup is joined to the identity
by a band (`Record.SwapContent.chains_emitShape`, with the proof of `Record.SwapContent.chains_emit`). Without another
wire the emitted vector is `U ; (cup_M ; (J ⊗ 1_{M^∨}))` on the left side (`emitNLE`) and
`U ; (cup_{M^∨} ; (1_{M^∨} ⊗ J))` on the right side (`emitNRE`), for the unit `U`; both have these properties, so the
diagrams with them have their chains (`Record.SwapContent.chains_emitNL`, `Record.SwapContent.chains_emitNR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The occurrences in the ports of the letter of the exposed wire and of its dual -/

theorem emit_portOccs_facts {ws : WordProgram} {pM pD : ℕ} (hFC : Cat.FlatCat) (hBw : Backward ws)
    (hpD : ws.getD pD .empty = .dual pM) (hMD : pM < pD) (hDl : pD < ws.length) :
    Cat.flatAddr ws pM < Cat.flatAddr ws pD ∧
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws pD) (Cat.flatAddr ws pD, false) = [(0, false)] ∧
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws pM) (Cat.flatAddr ws pD, false) = [(0, true)] ∧
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws pD) (Cat.flatAddr ws pM, false) = [] ∧
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws pM) (Cat.flatAddr ws pM, false) = [(0, false)] := by
  have hMl : pM < ws.length := hMD.trans hDl
  have hfMD : Cat.flatAddr ws pM < Cat.flatAddr ws pD := (hFC ws hBw pM hMl pD hDl).2.2 hMD
  refine ⟨hfMD, ?_, ?_, portOccs_of_lt _ (by exact hfMD), portOccs_self_node _ _⟩
  · rw [(hFC ws hBw pD hDl pD hDl).2.1 pM hpD, if_pos rfl, portOccs_of_lt _ (by exact hfMD), List.append_nil]
  · rw [(hFC ws hBw pD hDl pM hMl).2.1 pM hpD, if_neg (Nat.ne_of_gt hMD), List.nil_append,
      portOccs_true_eq, portOccs_self_node]
    simp

section Shape

variable {s s' : Record} {fi κ₀ pD pM oJ cl il : ℕ} {side : Bool} {E C B₀ J : CExpr P.R.signature}
  {pc : ℕ × Bool} {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE : List ((ℕ × ℕ) × Bool)}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **The diagram with an emitted vector of a given shape has its chains** (see the head of the file). -/
theorem Record.SwapContent.chains_emitShape
    (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C NewE GoneC bE fE TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)))
    (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hr : Record.WRibbonsChain Cat K s) (shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hBw : Backward s.program)
    (hpM : ∃ c o, s.program.getD pM .empty = .letter c o) (hpD : s.program.getD pD .empty = .dual pM)
    (hMD : pM < pD) (hDl : pD < s.program.length)
    (hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program q) B)
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x) (noD : ∀ p x, ¬ Record.WOcc Cat K s pD p x)
    (hC : ∀ Q B, OccAt (Cat.plusProgram s.program) E Q B → (∃ B', OccAt (Cat.plusProgram s.program) B₀ Q B') ∨
      (B.leaf = cl ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs (Cat.plusProgram s.program) Q pc) ∨
      (B.leaf = il ∧ B.port = 0 ∧
        (B.off, B.rev) ∈ portOccs (Cat.plusProgram s.program) Q (Cat.flatAddr s.program pD, false)) ∨
      (oJ ≤ B.leaf ∧ OccAt (Cat.plusProgram s.program) J Q (unshiftB oJ B)))
    (hpc : pc = (Cat.flatAddr s.program pM, false) ∨ pc = (Cat.flatAddr s.program pD, false))
    (hJo : ∀ Q B, OccAt (Cat.plusProgram s.program) J Q B → OccAt (Cat.plusProgram s.program) E Q (shiftB oJ B))
    (hJc : ∀ Q B B', ChainLinked (Cat.plusProgram s.program) J Q B B' →
      ChainLinked (Cat.plusProgram s.program) E Q (shiftB oJ B) (shiftB oJ B'))
    (hIo : ∀ Q (kd : ℕ × Bool), kd ∈ portOccs (Cat.plusProgram s.program) Q (Cat.flatAddr s.program pD, false) →
      OccAt (Cat.plusProgram s.program) E Q ⟨il, 0, kd.1, kd.2⟩)
    (htgt : runTgt (Cat.plusProgram s.program) E 0 =
      if side then lettersAt il (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pD, false)).length
          false ++ (runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)
      else (runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ) ++
        lettersAt il (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pD, false)).length false)
    (hband : ∀ q, (q = pM ∨ q = pD) → ∀ off rev,
      (off, rev) ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) pc →
      ∃ kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, false),
        ChainStep (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) ⟨cl, 0, off, rev⟩ ⟨il, 0, kd.1, kd.2⟩) :
    Record.WRibbonsChain Cat K s' := by
  have hMl : pM < s.program.length := hMD.trans hDl
  obtain ⟨-, occDD, occMD, -, -⟩ := emit_portOccs_facts (Cat := Cat) hFC hBw hpD hMD hDl
  have noReach : ∀ q < s.program.length, q ≠ pM → q ≠ pD → ∀ b,
      portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pM, b) = [] ∧
      portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, b) = [] := by
    intro q hq h1 h2 b
    refine ⟨hFR s.program hBw pM q hMl hq (fun h => h1 (progReach_letter hpM h)) b,
      hFR s.program hBw pD q hDl hq (fun h => ?_) b⟩
    rcases progReach_dual_letter hpM hpD h with h | h
    · exact h2 h
    · exact h1 h
  have npc : ∀ q < s.program.length, q ≠ pM → q ≠ pD →
      portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) pc = [] := by
    intro q hq h1 h2
    rcases hpc with rfl | rfl
    · exact (noReach q hq h1 h2 false).1
    · exact (noReach q hq h1 h2 false).2
  have hlenD : Record.itemLen Cat s pD =
      (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pD, false)).length := by
    rw [itemLen_eq_qLen hDl, portWordAt_length]
  have hTE : TE.length = (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pD, false)).length := by
    rw [H.tgtLenT, hlenD]
  have hfi' : fi < s'.faces.length := by rw [H.length]; exact H.fi_lt
  have hEfi : Record.nodeTagged Cat K s' (Record.faceContent s' fi) = E := H.content_fi
  have hCfi : Record.nodeTagged Cat K s (Record.faceContent s fi) = C := H.oldC
  have no_old : ∀ q, (q = pM ∨ q = pD) → 0 < Record.itemLen Cat s q → ∀ B, ¬ Record.WBlockAt Cat K s q B := by
    intro q hq hpos B hB
    have hql : q < s.program.length := by rcases hq with rfl | rfl <;> assumption
    have := wOcc_of_wBlockAt Cat K hql hB hpos
    rcases hq with rfl | rfl
    · exact noM _ _ this
    · exact noD _ _ this
  refine H.chains hr shared (fun q => q < s.program.length ∧ q ≠ pM ∧ q ≠ pD)
    (fun q B => bBack q (unshiftB oJ B)) (fun q B => shiftB oJ (bFwd q B)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro q ⟨hq, h1, h2⟩ B hB
    rcases hC _ B hB with ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact absurd h (hB₀ q hq B')
    · rw [npc q hq h1 h2] at h; cases h
    · rw [(noReach q hq h1 h2 false).2] at h; cases h
    · exact X.block q hq _ h
  · rintro q ⟨hq, -, -⟩ B B' hB hB' hs
    exact hJc _ _ _ (X.step q hq B B' hB hB' hs)
  · rintro q ⟨hq, h1, h2⟩ B hB
    rcases hC _ B hB with ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨hl, h⟩
    · exact absurd h (hB₀ q hq B')
    · rw [npc q hq h1 h2] at h; cases h
    · rw [(noReach q hq h1 h2 false).2] at h; cases h
    · have := hJc _ _ _ (X.backFwd q hq _ h)
      rwa [shiftB_unshiftB hl] at this
  · rintro q ⟨hq, -, -⟩ B ks hB hks
    obtain ⟨D, hD, hDt, hDc⟩ := X.tgtBlock q hq B ks hB hks
    refine ⟨shiftB oJ D, hJo _ _ hD, fun p hp => ?_, hJc _ _ _ hDc⟩
    obtain ⟨a, ha⟩ := hDt p hp
    have hlt : ks p < (runTgt (Cat.plusProgram s.program) J 0).length := (List.getElem?_eq_some_iff.mp ha).1
    refine ⟨a, ?_⟩
    rw [htgt]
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
  · intro q hq hO hsh hocc B₁ B₂ hB₁ hB₂
    have hqs : q < s.program.length := by rw [← H.program]; exact hq
    have hqMD : q = pM ∨ q = pD := by
      by_contra hc
      push Not at hc
      exact hO ⟨hqs, hc.1, hc.2⟩
    have hpos : 0 < Record.itemLen Cat s q := by
      obtain ⟨p, x, hx⟩ := hocc
      have := wOcc_lt_itemLen hq hx
      rw [H.itemLen] at this; omega
    have hlenq : Record.itemLen Cat s q =
        ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length := itemLen_eq_qLen hqs
    obtain ⟨kq, hkq⟩ : ∃ kq, portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q)
        (Cat.flatAddr s.program pD, false) = [kq] := by
      rcases hqMD with rfl | rfl
      · exact ⟨_, occMD⟩
      · exact ⟨_, occDD⟩
    have hkqle := portOccs_le_length (ws := Cat.plusProgram s.program) _ _ kq
      (by rw [hkq]; exact List.mem_singleton_self _)
    have hIE : OccAt (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) ⟨il, 0, kq.1, kq.2⟩ :=
      hIo _ _ (by rw [hkq]; exact List.mem_singleton_self _)
    have hI : Record.WBlockAt Cat K s' q (.content fi ⟨il, 0, kq.1, kq.2⟩) := by
      refine ⟨hfi', ?_⟩
      rw [hEfi, H.program]
      exact hIE
    have toI : ∀ B, Record.WBlockAt Cat K s' q B →
        Record.WChainLinked Cat K s' q B (.content fi ⟨il, 0, kq.1, kq.2⟩) := by
      intro B hB
      cases B with
      | content f Y =>
        by_cases hf : f = fi
        · subst hf
          have hY := hB.2
          rw [hEfi, H.program] at hY
          rcases hC _ _ hY with ⟨B', h⟩ | ⟨hl, hp0, h⟩ | ⟨hl, hp0, h⟩ | ⟨-, h⟩
          · exact absurd h (hB₀ q hqs B')
          · -- at the cup
            obtain ⟨leaf, port, off, rev⟩ := Y
            simp only at hl hp0 h
            subst hl hp0
            obtain ⟨kd, hkd, hst⟩ := hband q hqMD off rev h
            rw [hkq, List.mem_singleton] at hkd
            subst hkd
            refine Relation.EqvGen.rel _ _ ⟨hB, hI, rfl, ?_⟩
            rw [hEfi, H.program]; exact hst
          · -- at the identity
            obtain ⟨leaf, port, off, rev⟩ := Y
            simp only at hl hp0 h
            subst hl hp0
            rw [hkq, List.mem_singleton] at h
            subst h
            exact Relation.EqvGen.refl _
          · exact absurd (show Record.WBlockAt Cat K s q (.content f (bBack q (unshiftB oJ Y))) from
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
          have hp' : p < ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length := by
            rw [← hlenq]; exact hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk.symm
          set i := if kq.2 then kq.1 + ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length - 1 - p
            else kq.1 + p with hi
          have hiD : i < (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pD, false)).length := by
            simp only [hi]; split <;> omega
          have hiP : i < Record.itemLen Cat s pD := by rw [hlenD]; exact hiD
          have hsw : (swapSlots Cat s κ pD)[i]? = some (κ, 2, i) := by
            simp [swapSlots, hiP, readSide]
          refine ⟨hfi', ?_⟩
          simp only [H.itemLen, H.program, hEfi, htgt]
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

end Shape

/-! ## The two shapes without another wire -/

section NoneShapes

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem emitNLE_occ_split {U J : CExpr S} {pc pd : ℕ × Bool} {Q : ℕ} {B : OccBlock}
    (h : OccAt W (.comp U (.comp (.cup pc) (.tensor J (.identity pd)))) Q B) :
    (∃ B', OccAt W U Q B') ∨ (B.leaf = leafCount U ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q pc) ∨
    (B.leaf = leafCount U + 1 + leafCount J ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q pd) ∨
    (leafCount U + 1 ≤ B.leaf ∧ OccAt W J Q (unshiftB (leafCount U + 1) B)) := by
  rcases occAt_comp0' h with ⟨-, h⟩ | ⟨hl, h⟩
  · exact .inl ⟨_, h⟩
  rcases occAt_comp0' h with ⟨hl1, h⟩ | ⟨hl1, h⟩
  · obtain ⟨h1, h2, h3⟩ := occAt_cup_iff.mp h
    simp only [unshiftB] at h1 h2 h3
    exact .inr (.inl ⟨by omega, h2, h3⟩)
  · rw [leafCount_cup] at hl1 h
    rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
    · have e : unshiftB 1 (unshiftB (leafCount U) B) = unshiftB (leafCount U + 1) B := by
        cases B; simp only [unshiftB, OccBlock.mk.injEq, and_true]; omega
      rw [e] at h
      refine .inr (.inr (.inr ⟨?_, h⟩))
      simp only [unshiftB] at hl1; omega
    · obtain ⟨h1, h2, h3⟩ := occAt_ident_iff.mp h
      simp only [unshiftB] at h1 h2 h3 hl1 hl2
      exact .inr (.inr (.inl ⟨by omega, h2, h3⟩))

theorem emitNRE_occ_split {U J : CExpr S} {pc pd : ℕ × Bool} {Q : ℕ} {B : OccBlock}
    (h : OccAt W (.comp U (.comp (.cup pc) (.tensor (.identity pd) J))) Q B) :
    (∃ B', OccAt W U Q B') ∨ (B.leaf = leafCount U ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q pc) ∨
    (B.leaf = leafCount U + 1 ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q pd) ∨
    (leafCount U + 2 ≤ B.leaf ∧ OccAt W J Q (unshiftB (leafCount U + 2) B)) := by
  rcases occAt_comp0' h with ⟨-, h⟩ | ⟨hl, h⟩
  · exact .inl ⟨_, h⟩
  rcases occAt_comp0' h with ⟨hl1, h⟩ | ⟨hl1, h⟩
  · obtain ⟨h1, h2, h3⟩ := occAt_cup_iff.mp h
    simp only [unshiftB] at h1 h2 h3
    exact .inr (.inl ⟨by omega, h2, h3⟩)
  · rw [leafCount_cup] at hl1 h
    rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
    · obtain ⟨h1, h2, h3⟩ := occAt_ident_iff.mp h
      simp only [unshiftB] at h1 h2 h3 hl1 hl2
      exact .inr (.inr (.inl ⟨by omega, h2, h3⟩))
    · rw [leafCount_identity] at hl2 h
      have e : unshiftB 1 (unshiftB 1 (unshiftB (leafCount U) B)) = unshiftB (leafCount U + 2) B := by
        cases B; simp only [unshiftB, OccBlock.mk.injEq, and_true]; omega
      rw [e] at h
      refine .inr (.inr (.inr ⟨?_, h⟩))
      simp only [unshiftB] at hl1 hl2; omega

end NoneShapes

section NoneChains

variable {s s' : Record} {fi κ₀ pD pM : ℕ} {C U J : CExpr P.R.signature}
  {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE : List ((ℕ × ℕ) × Bool)}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **The diagram with the emitted vector without another wire on the left side has its chains.** -/
theorem Record.SwapContent.chains_emitNL
    (H : Record.SwapContent Cat K s s' fi κ₀ pD false
      (emitNLE U J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false)) C NewE GoneC bE fE TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount U + 1))))
    (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hr : Record.WRibbonsChain Cat K s) (shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hBw : Backward s.program)
    (hpM : ∃ c o, s.program.getD pM .empty = .letter c o) (hpD : s.program.getD pD .empty = .dual pM)
    (hMD : pM < pD) (hDl : pD < s.program.length)
    (hU : ∃ i kU, U = Cat.wrapOcc s.program (Cat.legTag s.program i 0) kU [] [])
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x) (noD : ∀ p x, ¬ Record.WOcc Cat K s pD p x)
    (hlen : (runSrc (Cat.plusProgram s.program) J 0).length =
      (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pM, false)).length) :
    Record.WRibbonsChain Cat K s' := by
  obtain ⟨-, -, occMD, occDM, occMM⟩ := emit_portOccs_facts (Cat := Cat) hFC hBw hpD hMD hDl
  have hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) U (Cat.flatAddr s.program q) B := by
    obtain ⟨i, kU, rfl⟩ := hU
    intro q hq
    exact wrapOcc_noOccAt hBw hFR hq i kU [] [] (by simp) (by simp)
  refine H.chains_emitShape (cl := leafCount U) (il := leafCount U + 1 + leafCount J)
    (pc := (Cat.flatAddr s.program pM, false)) (B₀ := U) X hr shared hFC hFR hBw hpM hpD hMD hDl hB₀ noM noD
    (fun Q B h => emitNLE_occ_split h) (.inl rfl) ?_ ?_ ?_ ?_ ?_
  · intro Q B h
    have := occAt_comp_right0 (f := U) (occAt_comp_right0 (f := CExpr.cup (Cat.flatAddr s.program pM, false))
      (occAt_tensor_left0 (g := CExpr.identity (Cat.flatAddr s.program pD, false)) h))
    rw [emitShiftB_shiftB, leafCount_cup, Nat.add_comm 1 (leafCount U)] at this
    exact this
  · intro Q B B' h
    have := chainLinked_comp_right0 U _ (chainLinked_comp_right0 (CExpr.cup (Cat.flatAddr s.program pM, false)) _
      (chainLinked_tensor_left0 J (CExpr.identity (Cat.flatAddr s.program pD, false)) h))
    rw [emitShiftB_shiftB, emitShiftB_shiftB, leafCount_cup, Nat.add_comm 1 (leafCount U)] at this
    exact this
  · intro Q kd h
    have hI : OccAt (Cat.plusProgram s.program) (CExpr.identity (S := P.R.signature)
        (Cat.flatAddr s.program pD, false)) Q ⟨0, 0, kd.1, kd.2⟩ := occAt_ident_iff.mpr ⟨rfl, rfl, h⟩
    have := occAt_comp_right0 (f := U) (occAt_comp_right0 (f := CExpr.cup (Cat.flatAddr s.program pM, false))
      (occAt_tensor_right0 (f := J) hI))
    rw [emitShiftB_shiftB, emitShiftB_shiftB, leafCount_cup] at this
    convert this using 1
    simp only [shiftB, OccBlock.mk.injEq, and_true]; omega
  · simp only [Bool.false_eq_true, ite_false, emitNLE, runTgt, leafCount, Nat.zero_add]
    rw [runTgt_offset _ J]
  · intro q hq off rev h
    rcases hq with hq | hq <;> rw [hq] at h ⊢
    · rw [occMM, List.mem_singleton] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨(0, true), by rw [occMD]; exact List.mem_singleton_self _, ?_⟩
      have hle := portOccs_le_length (ws := Cat.plusProgram s.program) _ _ (0, true)
        (by rw [occMD]; exact List.mem_singleton_self _)
      have hQ : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program pM)).length =
          (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pM, false)).length := by
        rw [portWordAt_length]
      set m := (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pM, false)).length with hm
      have hMD' : m ≤ (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pD, false)).length := by
        simp only at hle; omega
      have hin : ChainStep (Cat.plusProgram s.program)
          (.comp (.cup (Cat.flatAddr s.program pM, false)) (.tensor J (.identity (Cat.flatAddr s.program pD, false))))
          (Cat.flatAddr s.program pM) ⟨0, 0, 0, false⟩ ⟨1 + leafCount J, 0, 0, true⟩ := by
        refine Or.inr ⟨_, _, (compPairs_comp0 (W := Cat.plusProgram s.program) _ _ ▸ List.mem_cons_self),
          fun p hp => ?_⟩
        rw [hQ] at hp
        refine ⟨m + (m - 1 - p), ?_, ?_⟩
        · simp only [runTgt, List.map_append]
          rw [List.getElem?_append_right (by simp [lettersAt, hm]),
            show (List.map Prod.fst (lettersAt 0 (portWordAt (Cat.plusProgram s.program)
              (Cat.flatAddr s.program pM, false)).length false)).length = m by simp [lettersAt, hm],
            show m + (m - 1 - p) - m = m - 1 - p by omega, List.getElem?_map,
            lettersAt_reverse_getElem? (by omega)]
          simp only [Option.map_some, blockLetter, Bool.false_eq_true, ite_false, Nat.zero_add, Option.some.injEq,
            Prod.mk.injEq, true_and]
          omega
        · simp only [runSrc, List.map_append]
          have h1 : (List.map Prod.fst (runSrc (Cat.plusProgram s.program) J
              (leafCount (CExpr.cup (S := P.R.signature) (Cat.flatAddr s.program pM, false))))).length = m := by
            rw [runSrc_offset _ J]; simp [hlen, hm]
          rw [List.getElem?_append_right (by omega), h1, show m + (m - 1 - p) - m = m - 1 - p by omega,
            List.getElem?_map, emitLetters_getElem? (by omega)]
          simp only [Option.map_some, blockLetter, ite_true, Nat.zero_add, Option.some.injEq, Prod.mk.injEq]
          refine ⟨by rw [leafCount_cup], by rw [hQ]⟩
      have := chainStep_comp_right0 U _ hin
      simp only [emitNLE]
      convert this using 2 <;> simp [shiftB] <;> omega
    · rw [occDM] at h; cases h

/-- **The diagram with the emitted vector without another wire on the right side has its chains.** -/
theorem Record.SwapContent.chains_emitNR
    (H : Record.SwapContent Cat K s s' fi κ₀ pD true
      (emitNRE U J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false)) C NewE GoneC bE fE TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount U + 2))))
    (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hr : Record.WRibbonsChain Cat K s) (shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hBw : Backward s.program)
    (hpM : ∃ c o, s.program.getD pM .empty = .letter c o) (hpD : s.program.getD pD .empty = .dual pM)
    (hMD : pM < pD) (hDl : pD < s.program.length)
    (hU : ∃ i kU, U = Cat.wrapOcc s.program (Cat.legTag s.program i 0) kU [] [])
    (noM : ∀ p x, ¬ Record.WOcc Cat K s pM p x) (noD : ∀ p x, ¬ Record.WOcc Cat K s pD p x) :
    Record.WRibbonsChain Cat K s' := by
  have hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) U (Cat.flatAddr s.program q) B := by
    obtain ⟨i, kU, rfl⟩ := hU
    intro q hq
    exact wrapOcc_noOccAt hBw hFR hq i kU [] [] (by simp) (by simp)
  refine H.chains_emitShape (cl := leafCount U) (il := leafCount U + 1)
    (pc := (Cat.flatAddr s.program pD, false)) (B₀ := U) X hr shared hFC hFR hBw hpM hpD hMD hDl hB₀ noM noD
    (fun Q B h => emitNRE_occ_split h) (.inr rfl) ?_ ?_ ?_ ?_ ?_
  · intro Q B h
    have := occAt_comp_right0 (f := U) (occAt_comp_right0 (f := CExpr.cup (Cat.flatAddr s.program pD, false))
      (occAt_tensor_right0 (f := CExpr.identity (Cat.flatAddr s.program pD, false)) h))
    rw [emitShiftB_shiftB, emitShiftB_shiftB, leafCount_cup, leafCount_identity] at this
    convert this using 2; omega
  · intro Q B B' h
    have := chainLinked_comp_right0 U _ (chainLinked_comp_right0 (CExpr.cup (Cat.flatAddr s.program pD, false)) _
      (chainLinked_tensor_right0 (CExpr.identity (Cat.flatAddr s.program pD, false)) J h))
    simp only [emitShiftB_shiftB, leafCount_cup, leafCount_identity] at this
    convert this using 2 <;> omega
  · intro Q kd h
    have hI : OccAt (Cat.plusProgram s.program) (CExpr.identity (S := P.R.signature)
        (Cat.flatAddr s.program pD, false)) Q ⟨0, 0, kd.1, kd.2⟩ := occAt_ident_iff.mpr ⟨rfl, rfl, h⟩
    have := occAt_comp_right0 (f := U) (occAt_comp_right0 (f := CExpr.cup (Cat.flatAddr s.program pD, false))
      (occAt_tensor_left0 (g := J) hI))
    rw [emitShiftB_shiftB, leafCount_cup] at this
    convert this using 1
    simp only [shiftB, OccBlock.mk.injEq, and_true]; omega
  · simp only [ite_true, emitNRE, runTgt, leafCount, Nat.zero_add]
    rw [runTgt_offset _ J]
  · intro q _ off rev h
    refine ⟨(off, rev), h, ?_⟩
    have hle := portOccs_le_length (ws := Cat.plusProgram s.program) _ _ (off, rev) h
    simp only [portWordAt_length] at hle
    have hin : ChainStep (Cat.plusProgram s.program)
        (.comp (.cup (Cat.flatAddr s.program pD, false)) (.tensor (.identity (Cat.flatAddr s.program pD, false)) J))
        (Cat.flatAddr s.program q) ⟨0, 0, off, rev⟩ ⟨1, 0, off, rev⟩ := by
      refine Or.inr ⟨_, _, (compPairs_comp0 (W := Cat.plusProgram s.program) _ _ ▸ List.mem_cons_self),
        fun p hp => ?_⟩
      have hk : (if rev then off + ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length - 1 - p
          else off + p) < (portWordAt (Cat.plusProgram s.program) (Cat.flatAddr s.program pD, false)).length := by
        rw [portWordAt_length]; dsimp only; split <;> omega
      refine ⟨if rev then off + ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length - 1 - p
        else off + p, ?_, ?_⟩
      · simp only [runTgt, List.map_append]
        rw [List.getElem?_append_left (by simp [lettersAt]; omega), List.getElem?_map, emitLetters_getElem? hk]
        simp [blockLetter]
      · simp only [runSrc, List.map_append, leafCount_cup]
        rw [List.getElem?_append_left (by simp [lettersAt]; omega), List.getElem?_map, emitLetters_getElem? hk]
        simp [blockLetter]
    have := chainStep_comp_right0 U _ hin
    simp only [emitNRE]
    convert this using 2 <;> simp [shiftB] <;> omega

end NoneChains

end SymPlGH.Paper.Section14Record
