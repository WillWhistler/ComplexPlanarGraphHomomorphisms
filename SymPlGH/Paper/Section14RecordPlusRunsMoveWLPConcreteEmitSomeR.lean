module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeROuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitRec

/-!
# The emitted vector on the right side of the hub replaces the content of the bigon (Lemma 14.40)

With another wire at `pA`, the nodes of the emitted vector on the right side of the hub are the gathering map of the
wire alone at `n`, the cup of the dual `pD` of the exposed wire at `n + 1`, the two side by side (the cup first) at
`n + 2`, the identity of the dual at `n + 3`, the identity beside the aligned map at `n + 4`, the composite at `n + 5`,
its scalar multiple at `n + 6`, the base vector of the wire at `n + 7` and the map applied to it at `n + 8`. Its
expansion is `G ; ((cup ⊗ H) ; (I ⊗ J))` (`emitSomeR_tagged`); the source of the aligned map reads the exposed wire,
then the other wire (`emitSomeR_typing`).

Let `s'` be `s` with the bigon `fi` reading the readout leaf `κ₀` on `pD` followed by its reading, with the content
`n + 8`, and the readout leaf added to the tree of the hub. When the runs of the aligned map follow those of the old
content `C` of the bigon, `s'` is a content replaced in its face, the map placed after
`leafCount G + leafCount H + 2` leaves, with its outer part (`emitSomeR_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Emitted

variable {R : Record}

/-- **The expansion of the emitted vector on the right side of the hub** (see the head of the file). -/
theorem emitSomeR_tagged (hE : Record.ExpOK Cat K R) {n t t' pA pD j ci : ℕ}
    (e0 : R.exprs[n]? = some (.fixedMap t [pA] [pA])) (e1 : R.exprs[n + 1]? = some (.cup pD))
    (e2 : R.exprs[n + 2]? = some (.mtensor (n + 1) n)) (e3 : R.exprs[n + 3]? = some (.ident pD))
    (e4 : R.exprs[n + 4]? = some (.mtensor (n + 3) j)) (hj : j < n + 4)
    (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4))) (e6 : R.exprs[n + 6]? = some (.scalar ci (n + 5)))
    (e7 : R.exprs[n + 7]? = some (.fixed t' [] [pA])) (e8 : R.exprs[n + 8]? = some (.apply (n + 6) (n + 7))) :
    ∃ kH kG, Cat.fixed t (legWord R.program [pA]) (legWord R.program [pA]) = some kH ∧
      Cat.fixed t' (legWord R.program []) (legWord R.program [pA]) = some kG ∧
      Record.nodeTagged Cat K R (n + 8) =
        emitRE (Cat.wrapOcc R.program (Cat.legTag R.program (n + 7) 0) kG [] (Cat.flatW (legWord R.program [pA])))
          (Cat.wrapOcc R.program (Cat.legTag R.program n 0) kH (Cat.flatW (legWord R.program [pA]))
            (Cat.flatW (legWord R.program [pA])))
          (Record.nodeTagged Cat K R j) (Cat.flatAddr R.program pD, false) (Cat.flatAddr R.program pD, false) := by
  have h8 := lt_of_getElem?_eq_some e8
  obtain ⟨kH, hkH⟩ := vacFixedMap_some hE.cov e0
  have eW := nodeTagged_eq_of_plusAt (plusAt_fixedMap (K := K) e0 hkH)
  obtain ⟨hj1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
  have eC : Record.nodeTagged Cat K R (n + 1) = .cup (Cat.flatAddr R.program pD, false) := by
    apply nodeTagged_eq_of_plusAt
    rw [plusAt_eq Cat _ K R _ hj1, hej1]; rfl
  obtain ⟨-, hpI⟩ := plusAt_ident_sl Cat K e3
  have eI := nodeTagged_eq_of_plusAt hpI
  have e2' := (nodeTagged_binop hE e2 (by omega) (by omega) (.inl rfl)).1 rfl
  have e4' := (nodeTagged_binop hE e4 (by omega) hj (.inl rfl)).1 rfl
  have e5' := (nodeTagged_binop hE e5 (by omega) (by omega) (.inr rfl)).2 rfl
  obtain ⟨-, hp6⟩ := plusAt_scalar_sl Cat K e6 (by omega)
  have e6' : Record.nodeTagged Cat K R (n + 6) = Record.nodeTagged Cat K R (n + 5) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp6; rw [hp6]
  have hl7 := vacFixed_legs (K := K) e7
  obtain ⟨kG, hkG, eG⟩ := plusAt_fixed_shape e7 (hE.plusAt hl7)
  obtain ⟨s6, t6, hl6⟩ := exprLegs_of_typed (K := K) hE.typed (show n + 6 < R.exprs.length by omega)
  obtain ⟨-, hp8⟩ := plusAt_apply_sl Cat K hE.typed e8 (by omega) (by omega) (hE.plusAt hl7) (hE.plusAt hl6) hl7 hl6
  have e8' := nodeTagged_eq_of_plusAt hp8
  refine ⟨kH, kG, hkH, hkG, ?_⟩
  rw [e8', eG, e6', e5', e2', e4', eW, eC, eI]
  rfl

end Emitted

section Typing

variable {R : Record}

/-- **The words at the source of the aligned map in the emitted vector on the right side**: the letters of the
exposed wire, then those of the other wire; the cup and the identity of the dual read as many letters as the exposed
wire. -/
theorem emitSomeR_typing (hE : Record.ExpOK Cat K R) {n t pA pM pD j : ℕ}
    (e0 : R.exprs[n]? = some (.fixedMap t [pA] [pA])) (e1 : R.exprs[n + 1]? = some (.cup pD))
    (e2 : R.exprs[n + 2]? = some (.mtensor (n + 1) n)) (e3 : R.exprs[n + 3]? = some (.ident pD))
    (e4 : R.exprs[n + 4]? = some (.mtensor (n + 3) j)) (hj : j < n + 4)
    (e5 : R.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)))
    (hwD : R.program.word pD = WordNode.dualWord (R.program.word pM)) (hpD : pD < R.program.length)
    {sJ tJ : List Item} (hlJ : R.exprLegs K j = some (sJ, tJ)) :
    Cat.flatW (itemsWord R.program sJ) = Cat.flatW (R.program.word pM) ++ Cat.flatW (legWord R.program [pA]) ∧
      (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R j) 0).length =
        (Cat.flatW (R.program.word pM)).length + (Cat.flatW (legWord R.program [pA])).length ∧
      (portWordAt (Cat.plusProgram R.program) (Cat.flatAddr R.program pD, false)).length =
        (Cat.flatW (R.program.word pM)).length := by
  have h5 := lt_of_getElem?_eq_some e5
  have hl0 : R.exprLegs K n = some ([Item.node pA false], [Item.node pA false]) := by
    obtain ⟨hj0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
    rw [exprLegs_eq K R n hj0, hej0]; rfl
  have hl1 : R.exprLegs K (n + 1) = some ([], [Item.node pD false, Item.node pD true]) := by
    obtain ⟨hj1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
    rw [exprLegs_eq K R (n + 1) hj1, hej1]; rfl
  obtain ⟨hl3, -⟩ := plusAt_ident_sl Cat K e3
  have hl2 := exprLegs_binop_of (K := K) e2 (by omega) (by omega) hl1 hl0 rfl
  have hl4 := exprLegs_binop_of (K := K) e4 (by omega) hj hl3 hlJ rfl
  have hw := mcomp_words_of hE.typed e5 (by omega) (by omega) hl2 hl4
  have e1' : itemsWord R.program ([Item.node pD false] ++ sJ) = R.program.word pD ++ itemsWord R.program sJ := by
    unfold itemsWord; rw [List.flatMap_append]; simp [Item.word]
  have hw' : R.program.word pD ++ (WordNode.dualWord (R.program.word pD) ++ (R.program.word pA ++ [])) =
      R.program.word pD ++ itemsWord R.program sJ := by
    rw [← e1']; exact hw
  have hdd : WordNode.dualWord (WordNode.dualWord (R.program.word pM)) = R.program.word pM := by
    simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]
  have hsJ : itemsWord R.program sJ = R.program.word pM ++ R.program.word pA := by
    rw [← List.append_cancel_left hw', List.append_nil, hwD, hdd]
  have hfa : Cat.flatW (legWord R.program [pA]) = Cat.flatW (R.program.word pA) := by
    simp [legWord]
  have h1 : Cat.flatW (itemsWord R.program sJ) =
      Cat.flatW (R.program.word pM) ++ Cat.flatW (legWord R.program [pA]) := by
    rw [hsJ, hfa]; simp [PlusCatalogue.flatW]
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨src, tgt, hlg, -, -, hin⟩ := hE.typed j (by omega)
    rw [hlJ] at hlg
    simp only [Option.some.injEq, Prod.mk.injEq] at hlg
    obtain ⟨rfl, rfl⟩ := hlg
    rw [(Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hlJ 0).1,
      pLen_ports_flatW (Cat := Cat) _ (fun it hit => hin it (List.mem_append_left _ hit)), h1, List.length_append]
  · rw [length_portWordAt_flatAddr (Cat := Cat) (ws := R.program) hpD false, hwD, length_flatW_dualWord]

end Typing

section Letters

/-- **The source letters of the aligned map on the right side and the letters of the readout**: the source letters
are those of the exposed wire, then those of the other wire; the readout reads the dual string of the exposed wire, so
its letter `m - 1 - i` is the source letter `i` read the other way. -/
theorem emit_srcR {sJ : List Item} {ws : WordProgram} {v : Word} {W0 : Word}
    (h1 : Cat.flatW (itemsWord ws sJ) = Cat.flatW W0 ++ v) :
    (∀ j < v.length, (Cat.flatW (itemsWord ws sJ)).getD ((Cat.flatW W0).length + j) (0, false) =
      v.getD j (0, false)) ∧
      ∀ i < (Cat.flatW W0).length, ∃ a, (Cat.flatW (WordNode.dualWord W0))[(Cat.flatW W0).length - 1 - i]? = some a ∧
        a.1 = ((Cat.flatW (itemsWord ws sJ)).getD i (0, false)).1 ∧
        a.2 = !((Cat.flatW (itemsWord ws sJ)).getD i (0, false)).2 := by
  refine ⟨fun j hj => by rw [h1, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left], fun i hi => ?_⟩
  have hd : Cat.flatW (WordNode.dualWord W0) = WordNode.dualWord (Cat.flatW W0) := Cat.flatMap_wl_dualWord W0
  rw [hd, h1, List.getD_append _ _ _ _ hi]
  refine ⟨((Cat.flatW W0)[i].1, !(Cat.flatW W0)[i].2), ?_, ?_, ?_⟩
  · simp only [WordNode.dualWord, List.getElem?_map]
    rw [List.getElem?_reverse (by omega), show (Cat.flatW W0).length - 1 - ((Cat.flatW W0).length - 1 - i) = i by omega,
      List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_getElem _ _ hi]

end Letters

/-- **The parts of the emitted vector on the right side of the hub** (see the head of the file). -/
theorem emitSomeR_parts {s : Record} (hE : Record.ExpOK Cat K s) {n t t' pA pM pD j ci : ℕ}
    (e0 : s.exprs[n]? = some (.fixedMap t [pA] [pA])) (e1 : s.exprs[n + 1]? = some (.cup pD))
    (e2 : s.exprs[n + 2]? = some (.mtensor (n + 1) n)) (e3 : s.exprs[n + 3]? = some (.ident pD))
    (e4 : s.exprs[n + 4]? = some (.mtensor (n + 3) j)) (hj : j < n + 4)
    (e5 : s.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4))) (e6 : s.exprs[n + 6]? = some (.scalar ci (n + 5)))
    (e7 : s.exprs[n + 7]? = some (.fixed t' [] [pA])) (e8 : s.exprs[n + 8]? = some (.apply (n + 6) (n + 7)))
    (hwD : s.program.word pD = WordNode.dualWord (s.program.word pM))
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
      back fwd bBack bFwd NewM NewC) :
    ∃ (G H : CExpr P.R.signature) (oH : ℕ → ℕ) (oG : ℕ → ℕ),
      Record.SwapContent Cat K s
        (s.swapRec fi (⟨κ₀, none, pD⟩ :: Record.faceReading (s.faces.getD fi ([], [], 0))) (n + 8) h tf)
        fi κ₀ pD true
        (emitRE G H (Record.nodeTagged Cat K s j) (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false))
        (Record.nodeTagged Cat K s (Record.faceContent s fi))
        (embNew (leafCount G + leafCount H + 2) (leafCount (Record.nodeTagged Cat K s j)) NewM) NewC
        (fun x => back (unshiftL (leafCount G + leafCount H + 2) x))
        (fun y => shiftL (leafCount G + leafCount H + 2) (fwd y))
        (lettersAt (leafCount G + leafCount H + 1) (Cat.flatW (s.program.word pM)).length false)
        ((runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s j) 0).map
          (shiftLB (leafCount G + leafCount H + 2))) ∧
      ExprEmbed (Cat.plusProgram s.program)
        (emitRE G H (Record.nodeTagged Cat K s j) (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false))
        (Record.nodeTagged Cat K s j) (leafCount G + leafCount H + 2) ∧
      (∀ vb ∈ lettersAt (leafCount G + leafCount H + 1) (Cat.flatW (s.program.word pM)).length false,
        ¬ EmbIn (leafCount G + leafCount H + 2) (leafCount (Record.nodeTagged Cat K s j)) vb.1) ∧
      Record.EmitOuter Cat K
        (s.swapRec fi (⟨κ₀, none, pD⟩ :: Record.faceReading (s.faces.getD fi ([], [], 0))) (n + 8) h tf)
        fi κ₀ (leafCount G + leafCount H + 2) (Cat.plusProgram s.program) (Record.nodeTagged Cat K s j)
        (fun k => (Cat.flatW (itemsWord s.program sJ)).getD k (0, false))
        (emitRoEnd fi κ₀ (leafCount G) oH (Cat.flatW (s.program.word pM)).length)
        (emitRlab (Cat.plusProgram s.program) G H (Cat.flatW (legWord s.program [pA])).length
          (Cat.flatW (s.program.word pM)).length)
        (fun j => .content fi (oG j, 0)) (fun j => .content fi (j + (leafCount G + 1), 0)) ∧
      ∃ kH kG, Cat.fixed t (legWord s.program [pA]) (legWord s.program [pA]) = some kH ∧
        Cat.fixed t' (legWord s.program []) (legWord s.program [pA]) = some kG ∧
        G = Cat.wrapOcc s.program (Cat.legTag s.program (n + 7) 0) kG [] (Cat.flatW (legWord s.program [pA])) ∧
        H = Cat.wrapOcc s.program (Cat.legTag s.program n 0) kH (Cat.flatW (legWord s.program [pA]))
          (Cat.flatW (legWord s.program [pA])) := by
  obtain ⟨kH, kG, hkH, hkG, hET⟩ := emitSomeR_tagged (K := K) hE e0 e1 e2 e3 e4 hj e5 e6 e7 e8
  obtain ⟨hG, hH⟩ := emitSome_gather (Cat := Cat) (i := n) hkH hkG (n + 7)
  obtain ⟨hfl, hJs, hd⟩ := emitSomeR_typing (K := K) hE e0 e1 e2 e3 e4 hj e5 hwD hpD hlJ
  obtain ⟨hGf, hHi, hHo⟩ := emitSome_flags (K := K) e0 hkH e7 hkG
  obtain ⟨hsA, hsM⟩ := emit_srcR (Cat := Cat) hfl
  set v := Cat.flatW (legWord s.program [pA]) with hv
  set m := (Cat.flatW (s.program.word pM)).length with hm
  set G := Cat.wrapOcc s.program (Cat.legTag s.program (n + 7) 0) kG [] v with hGdef
  set H := Cat.wrapOcc s.program (Cat.legTag s.program n 0) kH v v with hHdef
  set J := Record.nodeTagged Cat K s j with hJdef
  set s' := s.swapRec fi (⟨κ₀, none, pD⟩ :: Record.faceReading (s.faces.getD fi ([], [], 0))) (n + 8) h tf
    with hs'
  have hoJ : leafCount G + (leafCount (CExpr.tensor (CExpr.cup (S := P.R.signature) (Cat.flatAddr s.program pD, false)) H) +
      (leafCount (CExpr.identity (S := P.R.signature) (Cat.flatAddr s.program pD, false)) + 0)) =
      leafCount G + leafCount H + 2 := by
    simp only [leafCount]; omega
  have M0 := ((exprEmbed_self (W := Cat.plusProgram s.program) (J := J)).tensorR
    (CExpr.identity (Cat.flatAddr s.program pD, false))).compR
    (CExpr.tensor (CExpr.cup (Cat.flatAddr s.program pD, false)) H) |>.compR G
  rw [hoJ] at M0
  have hTE : ∀ vb ∈ lettersAt (leafCount G + leafCount H + 1) m false,
      ¬ EmbIn (leafCount G + leafCount H + 2) (leafCount J) vb.1 := by
    intro vb hvb hin
    simp only [lettersAt, List.mem_map, List.mem_range] at hvb
    obtain ⟨i, -, rfl⟩ := hvb
    have := hin.1; simp only at this; omega
  have hiL : Record.itemLen Cat s pD = m := by
    unfold Record.itemLen; rw [hwD, length_flatW_dualWord]
  have H' : Record.SwapContent Cat K s s' fi κ₀ pD true
      (emitRE G H J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false))
      (Record.nodeTagged Cat K s (Record.faceContent s fi))
      (embNew (leafCount G + leafCount H + 2) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount G + leafCount H + 2) x))
      (fun y => shiftL (leafCount G + leafCount H + 2) (fwd y))
      (lettersAt (leafCount G + leafCount H + 1) m false)
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount G + leafCount H + 2))) := by
    refine Record.swapContent_of_embed M0 X Record.swapRec_program Record.swapRec_exprs Record.swapRec_length hfi
      (fun f hf => Record.swapRec_other hf) ?_ rfl (fun κ p => by rw [Record.swapRec_crossingItems hcr])
      (fun κ => by rw [Record.swapRec_crossingInvs hci]) ?_ hfc hfr hff
      (Record.swapRec_slots Cat hfi (side := true) rfl) ?_ hTE (by simp [lettersAt, hiL]) hCl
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
    · rw [emitR_tgt, hd]; rfl
  refine ⟨G, H, fun j => v.length + 2 + j, fun j => 2 + j, H', M0, hTE, ?_, kH, kG, hkH, hkG, rfl, rfl⟩
  exact H'.emitR_outer hG hH hd hd (by rw [hJs]) (fun i hi e he h1 => hGf i hi e he (by rw [h1]))
    hHi hHo (fun i hi => hsA i hi) (fun i hi => by
      obtain ⟨a, ha, h1, h2⟩ := hsM i hi
      exact ⟨a, by rw [hwD]; exact ha, h1, h2⟩)

end SymPlGH.Paper.Section14Record
