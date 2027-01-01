module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitNoneLOuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitRec

/-!
# The emitted vector without another wire on the left side replaces the content of the bigon (Lemma 14.40)

Without another wire, the nodes of the emitted vector on the left side of the hub are the cup of the exposed wire
`pM` at `n`, the identity of its dual `pD` at `n + 1`, the aligned map beside the identity at `n + 2`, the composite
at `n + 3`, its scalar multiple at `n + 4`, the unit at `n + 5` and the map applied to it at `n + 6`. Its expansion is
`U ; (cup ; (J ⊗ I))` (`emitNoneL_tagged`), with `U` the local tensor of the unit, a gathering map with no legs; the
source of the aligned map reads the exposed wire (`emitNoneL_typing`), and the readout reads its dual string
(`emit_srcN`).

Let `s'` be `s` with the bigon `fi` reading its reading followed by the readout leaf `κ₀` on `pD`, with the content
`n + 6`, and the readout leaf added to the tree of the hub. When the runs of the aligned map follow those of the old
content `C` of the bigon, `s'` is a content replaced in its face, the map placed after `leafCount U + 1` leaves, with
its outer part (`emitNoneL_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The local tensor of a unit is a gathering map with no legs. -/
theorem emitNone_gather {ws : WordProgram} {i t' : ℕ} {kU : Fin P.R.signature.coupons}
    (hkU : Cat.fixed t' (legWord ws []) (legWord ws []) = some kU) :
    GatherShape (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) kU [] []) 0 0 (fun j => 2 + j)
      (fun j => legCode i 0 j) := by
  have hG := gatherShape_fixed (Cat := Cat) ws i t' [] [] hkU
  have h0 : Cat.flatW (legWord ws []) = [] := rfl
  rw [h0] at hG
  simpa using hG

/-- **The source letters of the aligned map without another wire and the letters of the readout**: the source
letters are those of the exposed wire; the readout reads its dual string, so its letter `m - 1 - i` is the source
letter `i` read the other way. -/
theorem emit_srcN {sJ : List Item} {ws : WordProgram} {W0 : Word} (h1 : Cat.flatW (itemsWord ws sJ) = Cat.flatW W0) :
    ∀ i < (Cat.flatW W0).length, ∃ a, (Cat.flatW (WordNode.dualWord W0))[(Cat.flatW W0).length - 1 - i]? = some a ∧
      a.1 = ((Cat.flatW (itemsWord ws sJ)).getD i (0, false)).1 ∧
      a.2 = !((Cat.flatW (itemsWord ws sJ)).getD i (0, false)).2 := by
  intro i hi
  have hd : Cat.flatW (WordNode.dualWord W0) = WordNode.dualWord (Cat.flatW W0) := Cat.flatMap_wl_dualWord W0
  rw [hd, h1]
  refine ⟨((Cat.flatW W0)[i].1, !(Cat.flatW W0)[i].2), ?_, ?_, ?_⟩
  · simp only [WordNode.dualWord, List.getElem?_map]
    rw [List.getElem?_reverse (by omega), show (Cat.flatW W0).length - 1 - ((Cat.flatW W0).length - 1 - i) = i by omega,
      List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_getElem _ _ hi]

section Emitted

variable {R : Record}

/-- **The expansion of the emitted vector without another wire on the left side** (see the head of the file). -/
theorem emitNoneL_tagged (hE : Record.ExpOK Cat K R) {n t' pM pD j ci : ℕ}
    (e0 : R.exprs[n]? = some (.cup pM)) (e1 : R.exprs[n + 1]? = some (.ident pD))
    (e2 : R.exprs[n + 2]? = some (.mtensor j (n + 1))) (hj : j < n + 2)
    (e3 : R.exprs[n + 3]? = some (.mcomp n (n + 2))) (e4 : R.exprs[n + 4]? = some (.scalar ci (n + 3)))
    (e5 : R.exprs[n + 5]? = some (.fixed t' [] [])) (e6 : R.exprs[n + 6]? = some (.apply (n + 4) (n + 5))) :
    ∃ kU, Cat.fixed t' (legWord R.program []) (legWord R.program []) = some kU ∧
      Record.nodeTagged Cat K R (n + 6) =
        emitNLE (Cat.wrapOcc R.program (Cat.legTag R.program (n + 5) 0) kU [] [])
          (Record.nodeTagged Cat K R j) (Cat.flatAddr R.program pM, false) (Cat.flatAddr R.program pD, false) := by
  have h6 := lt_of_getElem?_eq_some e6
  obtain ⟨hj0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
  have eC : Record.nodeTagged Cat K R n = .cup (Cat.flatAddr R.program pM, false) := by
    apply nodeTagged_eq_of_plusAt
    rw [plusAt_eq Cat _ K R _ hj0, hej0]; rfl
  obtain ⟨-, hpI⟩ := plusAt_ident_sl Cat K e1
  have eI := nodeTagged_eq_of_plusAt hpI
  have e2' := (nodeTagged_binop hE e2 hj (by omega) (.inl rfl)).1 rfl
  have e3' := (nodeTagged_binop hE e3 (by omega) (by omega) (.inr rfl)).2 rfl
  obtain ⟨-, hp4⟩ := plusAt_scalar_sl Cat K e4 (by omega)
  have e4' : Record.nodeTagged Cat K R (n + 4) = Record.nodeTagged Cat K R (n + 3) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp4; rw [hp4]
  have hl5 := vacFixed_legs (K := K) e5
  obtain ⟨kU, hkU, eU⟩ := plusAt_fixed_shape e5 (hE.plusAt hl5)
  obtain ⟨s4, t4, hl4⟩ := exprLegs_of_typed (K := K) hE.typed (show n + 4 < R.exprs.length by omega)
  obtain ⟨-, hp6⟩ := plusAt_apply_sl Cat K hE.typed e6 (by omega) (by omega) (hE.plusAt hl5) (hE.plusAt hl4) hl5 hl4
  have e6' := nodeTagged_eq_of_plusAt hp6
  refine ⟨kU, hkU, ?_⟩
  rw [e6', eU, e4', e3', e2', eC, eI]
  rfl

/-- **The words at the source of the aligned map without another wire on the left side**: the letters of the
exposed wire; the cup and the identity of the dual read as many letters. -/
theorem emitNoneL_typing (hE : Record.ExpOK Cat K R) {n pM pD j : ℕ}
    (e0 : R.exprs[n]? = some (.cup pM)) (e1 : R.exprs[n + 1]? = some (.ident pD))
    (e2 : R.exprs[n + 2]? = some (.mtensor j (n + 1))) (hj : j < n + 2)
    (e3 : R.exprs[n + 3]? = some (.mcomp n (n + 2)))
    (hwD : R.program.word pD = WordNode.dualWord (R.program.word pM)) (hpM : pM < R.program.length)
    (hpD : pD < R.program.length) {sJ tJ : List Item} (hlJ : R.exprLegs K j = some (sJ, tJ)) :
    Cat.flatW (itemsWord R.program sJ) = Cat.flatW (R.program.word pM) ∧
      (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R j) 0).length =
        (Cat.flatW (R.program.word pM)).length ∧
      (portWordAt (Cat.plusProgram R.program) (Cat.flatAddr R.program pM, false)).length =
        (Cat.flatW (R.program.word pM)).length ∧
      (portWordAt (Cat.plusProgram R.program) (Cat.flatAddr R.program pD, false)).length =
        (Cat.flatW (R.program.word pM)).length := by
  have h3 := lt_of_getElem?_eq_some e3
  have hl0 : R.exprLegs K n = some ([], [Item.node pM false, Item.node pM true]) := by
    rw [exprLegs_eq K R n (List.getElem?_eq_some_iff.mp e0).1, (List.getElem?_eq_some_iff.mp e0).2]; rfl
  obtain ⟨hl1, -⟩ := plusAt_ident_sl Cat K e1
  have hl2 := exprLegs_binop_of (K := K) e2 hj (by omega) hlJ hl1 rfl
  have hw := mcomp_words_of hE.typed e3 (by omega) (by omega) hl0 hl2
  have e1' : itemsWord R.program (sJ ++ [Item.node pD false]) = itemsWord R.program sJ ++ R.program.word pD := by
    unfold itemsWord; rw [List.flatMap_append]; simp [Item.word]
  have hw' : R.program.word pM ++ (WordNode.dualWord (R.program.word pM) ++ []) =
      itemsWord R.program sJ ++ R.program.word pD := by
    rw [← e1']; exact hw
  rw [List.append_nil, hwD] at hw'
  have hsJ : itemsWord R.program sJ = R.program.word pM := (List.append_cancel_right hw').symm
  refine ⟨by rw [hsJ], ?_, length_portWordAt_flatAddr (Cat := Cat) (ws := R.program) hpM false, ?_⟩
  · obtain ⟨src, tgt, hlg, -, -, hin⟩ := hE.typed j (by omega)
    rw [hlJ] at hlg
    simp only [Option.some.injEq, Prod.mk.injEq] at hlg
    obtain ⟨rfl, rfl⟩ := hlg
    rw [(Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hlJ 0).1,
      pLen_ports_flatW (Cat := Cat) _ (fun it hit => hin it (List.mem_append_left _ hit)), hsJ]
  · rw [length_portWordAt_flatAddr (Cat := Cat) (ws := R.program) hpD false, hwD, length_flatW_dualWord]

end Emitted

/-- **The parts of the emitted vector without another wire on the left side of the hub** (see the head of the
file). -/
theorem emitNoneL_parts {s : Record} (hE : Record.ExpOK Cat K s) {n t' pM pD j ci : ℕ}
    (e0 : s.exprs[n]? = some (.cup pM)) (e1 : s.exprs[n + 1]? = some (.ident pD))
    (e2 : s.exprs[n + 2]? = some (.mtensor j (n + 1))) (hj : j < n + 2)
    (e3 : s.exprs[n + 3]? = some (.mcomp n (n + 2))) (e4 : s.exprs[n + 4]? = some (.scalar ci (n + 3)))
    (e5 : s.exprs[n + 5]? = some (.fixed t' [] [])) (e6 : s.exprs[n + 6]? = some (.apply (n + 4) (n + 5)))
    (hwD : s.program.word pD = WordNode.dualWord (s.program.word pM)) (hpM : pM < s.program.length)
    (hpD : pD < s.program.length) {sJ tJ : List Item} (hlJ : s.exprLegs K j = some (sJ, tJ))
    {fi κ₀ h : ℕ} {tf : RTree → RTree} {Q : RTree → Prop} (hfi : fi < s.faces.length)
    (hcr : ∀ T, (tf T).crossingsKN = T.crossingsKN) (hci : ∀ T, (tf T).crossingsKI = T.crossingsKI)
    (hrd : ∀ T x, x ∈ (tf T).readoutsKND ↔ x ∈ T.readoutsKND ∨ (x = (κ₀, pD, 0) ∧ Q T))
    (hhub : ∃ T, (h, T) ∈ s.vertexTrees ∧ Q T)
    (hfc : ∀ p, (κ₀, p) ∉ Record.crossingItems s) (hfr : ∀ p d, (κ₀, p, d) ∉ Record.readoutItems s)
    (hff : ∀ f, ∀ it ∈ Record.faceReading (s.faces.getD f ([], [], 0)), it.key ≠ κ₀)
    (hCl : (runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0).length =
      (Record.readingSlots Cat s fi).length)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsS Cat K s (Record.nodeTagged Cat K s j) (Record.nodeTagged Cat K s (Record.faceContent s fi))
      back fwd bBack bFwd NewM NewC) (iE : ℕ → WPos) :
    ∃ U : CExpr P.R.signature,
      Record.SwapContent Cat K s
        (s.swapRec fi (Record.faceReading (s.faces.getD fi ([], [], 0)) ++ [⟨κ₀, none, pD⟩]) (n + 6) h tf)
        fi κ₀ pD false
        (emitNLE U (Record.nodeTagged Cat K s j) (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
        (Record.nodeTagged Cat K s (Record.faceContent s fi))
        (embNew (leafCount U + 1) (leafCount (Record.nodeTagged Cat K s j)) NewM) NewC
        (fun x => back (unshiftL (leafCount U + 1) x))
        (fun y => shiftL (leafCount U + 1) (fwd y))
        (lettersAt (leafCount U + 1 + leafCount (Record.nodeTagged Cat K s j))
          (Cat.flatW (s.program.word pM)).length false)
        ((runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s j) 0).map (shiftLB (leafCount U + 1))) ∧
      ExprEmbed (Cat.plusProgram s.program)
        (emitNLE U (Record.nodeTagged Cat K s j) (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
        (Record.nodeTagged Cat K s j) (leafCount U + 1) ∧
      (∀ vb ∈ lettersAt (leafCount U + 1 + leafCount (Record.nodeTagged Cat K s j))
          (Cat.flatW (s.program.word pM)).length false,
        ¬ EmbIn (leafCount U + 1) (leafCount (Record.nodeTagged Cat K s j)) vb.1) ∧
      Record.EmitOuter Cat K
        (s.swapRec fi (Record.faceReading (s.faces.getD fi ([], [], 0)) ++ [⟨κ₀, none, pD⟩]) (n + 6) h tf)
        fi κ₀ (leafCount U + 1) (Cat.plusProgram s.program) (Record.nodeTagged Cat K s j)
        (fun k => (Cat.flatW (itemsWord s.program sJ)).getD k (0, false))
        (emitNoEnd κ₀ (Cat.flatW (s.program.word pM)).length)
        (emitNLlab (leafCount U) (Cat.flatW (s.program.word pM)).length) iE iE ∧
      ∃ kU, Cat.fixed t' (legWord s.program []) (legWord s.program []) = some kU ∧
        U = Cat.wrapOcc s.program (Cat.legTag s.program (n + 5) 0) kU [] [] := by
  obtain ⟨kU, hkU, hET⟩ := emitNoneL_tagged (K := K) hE e0 e1 e2 hj e3 e4 e5 e6
  have hU := emitNone_gather (Cat := Cat) (i := n + 5) hkU
  obtain ⟨hfl, hJs, hc, hd⟩ := emitNoneL_typing (K := K) hE e0 e1 e2 hj e3 hwD hpM hpD hlJ
  have hsM := emit_srcN (Cat := Cat) hfl
  set m := (Cat.flatW (s.program.word pM)).length with hm
  set U := Cat.wrapOcc s.program (Cat.legTag s.program (n + 5) 0) kU [] [] with hUdef
  set J := Record.nodeTagged Cat K s j with hJdef
  set s' := s.swapRec fi (Record.faceReading (s.faces.getD fi ([], [], 0)) ++ [⟨κ₀, none, pD⟩]) (n + 6) h tf
    with hs'
  have hoJ : leafCount U + (leafCount (CExpr.cup (S := P.R.signature) (Cat.flatAddr s.program pM, false)) + 0) =
      leafCount U + 1 := by
    simp only [leafCount]
  have M0 := ((exprEmbed_self (W := Cat.plusProgram s.program) (J := J)).tensorL
    (CExpr.identity (Cat.flatAddr s.program pD, false))).compR
    (CExpr.cup (Cat.flatAddr s.program pM, false)) |>.compR U
  rw [hoJ] at M0
  have hTE : ∀ vb ∈ lettersAt (leafCount U + 1 + leafCount J) m false,
      ¬ EmbIn (leafCount U + 1) (leafCount J) vb.1 := by
    intro vb hvb hin
    simp only [lettersAt, List.mem_map, List.mem_range] at hvb
    obtain ⟨i, -, rfl⟩ := hvb
    have := hin.2; simp only at this; omega
  have hiL : Record.itemLen Cat s pD = m := by
    unfold Record.itemLen; rw [hwD, length_flatW_dualWord]
  have H' : Record.SwapContent Cat K s s' fi κ₀ pD false
      (emitNLE U J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
      (Record.nodeTagged Cat K s (Record.faceContent s fi))
      (embNew (leafCount U + 1) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount U + 1) x))
      (fun y => shiftL (leafCount U + 1) (fwd y))
      (lettersAt (leafCount U + 1 + leafCount J) m false)
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount U + 1))) := by
    refine Record.swapContent_of_embed M0 X Record.swapRec_program Record.swapRec_exprs Record.swapRec_length hfi
      (fun f hf => Record.swapRec_other hf) ?_ rfl (fun κ p => by rw [Record.swapRec_crossingItems hcr])
      (fun κ => by rw [Record.swapRec_crossingInvs hci]) ?_ hfc hfr hff
      (Record.swapRec_slots Cat hfi (side := false) rfl) ?_ hTE (by simp [lettersAt, hiL]) hCl
    · rw [Record.swapRec_content_fi hfi, hET]
    · intro κ p d
      rw [Record.swapRec_readouts (x := (κ, p, d)) (Q := fun T => (κ, p, d) = (κ₀, pD, 0) ∧ Q T)
        (fun T => hrd T (κ, p, d))]
      · constructor
        · rintro (h1 | ⟨T, -, h2, -⟩)
          · exact .inl h1
          · simp only [Prod.mk.injEq] at h2; exact .inr h2
        · rintro (h1 | ⟨rfl, rfl, rfl⟩)
          · exact .inl h1
          · obtain ⟨T, hT, hq⟩ := hhub; exact .inr ⟨T, hT, rfl, hq⟩
    · rw [emitNL_tgt, hd]; rfl
  refine ⟨U, H', M0, hTE, ?_, kU, hkU, rfl⟩
  exact H'.emitNL_outer hU hc hd hJs (fun i hi => by
    obtain ⟨a, ha, h1, h2⟩ := hsM i hi
    exact ⟨a, by rw [hwD]; exact ha, h1, h2⟩)

end SymPlGH.Paper.Section14Record
