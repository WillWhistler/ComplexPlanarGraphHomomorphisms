module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCups

/-!
# The unshaded bigon on records: the content of a face fits the visit (Theorem 14.10, `The diagram`)

A content whose items are read along a reading spells the words of that reading (`Record.FaceAt.tgt_eq`). For the
content of a face before its step of the visit, the target starts with the items of the shift, the cup positions fit
the rotated target (`cupsFit_blocks`), and when a cup wraps the target with the cups starts with the string of `κQ`
(`WBVisitKeys.step_pre`): the facts that `WBVisitKeys.contentStep_spec` asks for.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem itemsWord_flatten_eq (ws : WordProgram) : ∀ (G : List (List Item)),
    itemsWord ws G.flatten = (G.map (itemsWord ws)).flatten
  | [] => rfl
  | l :: G => by
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, ← itemsWord_flatten_eq ws G]
    simp [itemsWord]

theorem flatten_forall₂_words {ws : WordProgram} {W : RItem → Word} :
    ∀ {L : List RItem} {G : List (List Item)}, List.Forall₂ (fun it l => itemsWord ws l = W it) L G →
      (G.map (itemsWord ws)).flatten = (L.map W).flatten
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by
    simp only [List.map_cons, List.flatten_cons, h, flatten_forall₂_words hr]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A content read along a reading spells its words.** -/
theorem Record.FaceAt.tgt_eq {s : Record} {fi : ℕ} {L : List RItem} {W : RItem → Word}
    (hg : s.GState K Kt letters bank Gen) (h : s.FaceAt K fi L W) :
    ∃ fm, s.formOfNode (s.contentOf fi) = some fm ∧ (nodeValue K s fm.node).tgt = (L.map W).flatten := by
  obtain ⟨fm, hfo, S, G, hl₁, -, hG, -⟩ := h
  refine ⟨fm, hfo, ?_⟩
  obtain ⟨hmem, -⟩ := Record.formOfNode_mem_node hfo
  obtain ⟨a, b, e₁, -, t₁, -⟩ := hg.old.typed fm.node (hg.sound fm hmem).1
  rw [hl₁] at e₁
  cases e₁
  rw [← t₁, itemsWord_flatten_eq, flatten_forall₂_words hG]

/-- **The cup positions of a reading of single items and cups fit**: inserted one after the other, each lies within
the target as it is at its turn. -/
theorem cupsFit_blocks (ws : WordProgram) (W : Word) (C : List (RItem × RItem)) :
    ∀ (L : List RItem), CupBlocks C L →
      (∀ a ∈ L, WBVisitKeys.inCups C a = true → (ws.word a.node).length = W.length) →
      ∀ (pre Y : Word), Y.length = itemsLen ws (L.filter fun it => !WBVisitKeys.inCups C it) →
        CupsFit W (blockPos ws C L pre.length) (pre ++ Y) := by
  intro L hL
  induction hL with
  | nil => intro _ _ _ _; trivial
  | one a rest ha hrest ih =>
    intro hw pre Y hY
    cases rest with
    | nil => trivial
    | cons b rest' =>
      have hfl : (a :: b :: rest').filter (fun it => !WBVisitKeys.inCups C it) =
          a :: (b :: rest').filter (fun it => !WBVisitKeys.inCups C it) := by simp [List.filter_cons, ha]
      rw [hfl, itemsLen_cons] at hY
      have hpos : blockPos ws C (a :: b :: rest') pre.length =
          blockPos ws C (b :: rest') (pre ++ Y.take (ws.word a.node).length).length := by
        simp only [blockPos, ha, Bool.false_eq_true, ↓reduceIte, itemsLen, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, List.length_append, List.length_take]
        congr 1
        omega
      rw [hpos, show pre ++ Y = (pre ++ Y.take (ws.word a.node).length) ++ Y.drop (ws.word a.node).length by
        rw [List.append_assoc, List.take_append_drop]]
      exact ih (fun a' ha' => hw a' (List.mem_cons_of_mem _ ha')) _ _ (by simp; omega)
  | cup a b rest c hc hac hbc hrest ih =>
    intro hw pre Y hY
    have haC : WBVisitKeys.inCups C a = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    have hbC : WBVisitKeys.inCups C b = true := List.any_eq_true.mpr ⟨c, hc, by simp [hbc]⟩
    have hwa := hw a List.mem_cons_self haC
    have hwb := hw b (List.mem_cons_of_mem _ List.mem_cons_self) hbC
    have hfl : (a :: b :: rest).filter (fun it => !WBVisitKeys.inCups C it) =
        rest.filter (fun it => !WBVisitKeys.inCups C it) := by simp [List.filter_cons, haC, hbC]
    rw [hfl] at hY
    simp only [blockPos, haC, ↓reduceIte, CupsFit]
    refine ⟨by simp, ?_⟩
    have e : (pre ++ Y).take pre.length ++ (W ++ WordNode.dualWord W) ++ (pre ++ Y).drop pre.length =
        (pre ++ (W ++ WordNode.dualWord W)) ++ Y := by simp
    rw [e]
    have hl : pre.length + itemsLen ws [a, b] = (pre ++ (W ++ WordNode.dualWord W)).length := by
      simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append,
        length_dualWord', hwa, hwb]
      omega
    rw [hl]
    exact ih (fun a' ha' => hw a' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))) _ _ hY

theorem blockPos_ge (ws : WordProgram) (C : List (RItem × RItem)) :
    ∀ (L : List RItem) (m p : ℕ), p ∈ blockPos ws C L m → m ≤ p
  | [], _, _, h => by simp [blockPos] at h
  | [_], _, _, h => by simp [blockPos] at h
  | a :: b :: rest, m, p, h => by
    unfold blockPos at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · have := blockPos_ge ws C rest _ p h; omega
    · have := blockPos_ge ws C (b :: rest) _ p h; omega

theorem cupsWord_prefix (W : Word) : ∀ (ps : List ℕ) (X Z : Word), (∀ p ∈ ps, X.length ≤ p) →
    ∃ R, cupsWord W ps (X ++ Z) = X ++ R
  | [], X, Z, _ => ⟨Z, rfl⟩
  | p :: ps, X, Z, h => by
    have hp := h p List.mem_cons_self
    have e : (X ++ Z).take p ++ (W ++ WordNode.dualWord W) ++ (X ++ Z).drop p =
        X ++ (Z.take (p - X.length) ++ (W ++ WordNode.dualWord W) ++ Z.drop (p - X.length)) := by
      rw [List.take_append, List.drop_append, List.take_of_length_le hp,
        List.drop_of_length_le hp]
      simp
    simp only [cupsWord]
    rw [e]
    exact cupsWord_prefix W ps X _ fun q hq => h q (List.mem_cons_of_mem _ hq)

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-- **The content of a face before its step of the visit fits the step**: its target starts with the items of the
shift, the cup positions fit the rotated target, and with the cups it starts with the string of `κQ` when a cup
wraps. -/
theorem step_pre {W : RItem → Word} {fi : ℕ} {s : Record} {more : WordProgram}
    (hg : s.GState K Kt letters bank Gen) (h : s.FaceAt K fi (Record.faceReading (faceAt r fi)) W)
    (Fi : V.FaceFacts r W fi) (hlen : ∀ a, (W a).length = (r.program.word a.node).length)
    (hprog : s.program = r.program ++ more) (hP : V.PQ < r.program.length) :
    ∃ fm, s.formOfNode (s.contentOf fi) = some fm ∧
      (∃ R, (nodeValue K s fm.node).tgt = itemsWord s.program (V.stepItems r fi) ++ R) ∧
      CupsFit (s.program.word V.PQ) (V.stepCups r fi)
        (NVal.rotateOut (itemsWord s.program (V.stepItems r fi)).length (nodeValue K s fm.node)).tgt ∧
      (V.stepWraps r fi = true → ∃ R, cupsWord (s.program.word V.PQ) (V.stepCups r fi)
        (NVal.rotateOut (itemsWord s.program (V.stepItems r fi)).length (nodeValue K s fm.node)).tgt =
          s.program.word V.PQ ++ R) := by
  obtain ⟨fm, hfo, ht⟩ := h.tgt_eq hg
  refine ⟨fm, hfo, ?_⟩
  set O := Record.faceReading (faceAt r fi) with hO
  set N := Record.faceReading (V.faceAfter r (faceAt r fi)) with hN
  set C := V.faceCups r (faceAt r fi) with hC
  set k := V.shift r C O N with hk
  set N' := startReading C N with hN'
  have hwP : s.program.word V.PQ = r.program.word V.PQ := by rw [hprog]; exact WordProgram.word_append _ _ hP
  -- the words of the items of the shift
  have hsi : itemsWord s.program (V.stepItems r fi) = ((O.take k).map W).flatten := by
    have : V.stepItems r fi = (O.take k).map r.itemOf := rfl
    rw [this]
    unfold itemsWord
    rw [List.flatMap_map, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨h₁, h₂⟩ := Fi.items x hx
    rw [hprog, Item.word_append _ _ _ h₁, h₂]
  have hOW : (O.map W).flatten = ((O.take k).map W).flatten ++ ((O.drop k).map W).flatten := by
    rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
  refine ⟨⟨((O.drop k).map W).flatten, by rw [ht, hsi, hOW]⟩, ?_⟩
  -- the rotated target spells the new reading without the cups
  have hmemN : ∀ a ∈ N', a ∈ N := by
    intro a ha; rw [hN'] at ha; unfold startReading at ha
    split at ha
    · exact (List.mem_rotate).mp ha
    · exact ha
  have hrot : (NVal.rotateOut (itemsWord s.program (V.stepItems r fi)).length (nodeValue K s fm.node)).tgt =
      ((N'.filter fun it => !inCups C it).map W).flatten := by
    have hkO : k ≤ O.length := by
      rw [hk]; unfold shift
      split
      · exact Nat.zero_le _
      · exact List.findIdx_le_length
    have hA := Fi.reading.1
    simp only [NVal.rotateOut]
    rw [ht, hsi, hOW, List.drop_left, List.take_left]
    have e₁ : ((O.drop k).map W).flatten ++ ((O.take k).map W).flatten = ((O.rotate k).map W).flatten := by
      rw [List.rotate_eq_drop_append_take hkO]; simp
    rw [e₁]
    change ((O.rotate k).map W).flatten = _
    rw [← hA, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun x hx => ?_)
    have hxN : x ∈ N := hmemN x (List.mem_of_mem_filter hx)
    have hxO : V.unrename r x ∈ O := by
      have : V.unrename r x ∈ (O.rotate k) := by
        rw [← hA]; exact List.mem_map_of_mem hx
      exact List.mem_rotate.mp this
    show W (V.unrename r x) = W x
    exact Fi.unrename x hxN hxO
  rw [hrot]
  have hB : CupBlocks C N' := Fi.reading.2
  have hpos : V.stepCups r fi = blockPos r.program C N' 0 := by
    show cupPositions r C N' = _
    rw [cupPositions_eq_firstPos, firstPos_eq_blockPos r.program C Fi.cupSides N' hB]
  have hw : ∀ a ∈ N', inCups C a = true → (r.program.word a.node).length = (s.program.word V.PQ).length := by
    intro a ha hca
    obtain ⟨c, hc, hks⟩ := List.any_eq_true.mp hca
    simp only [Bool.or_eq_true, beq_iff_eq] at hks
    rw [← hlen, hwP]
    rcases hks with e | e
    · rw [Fi.leave c hc a (hmemN a ha) e.symm]
    · rw [Fi.enter c hc a (hmemN a ha) e.symm, length_dualWord']
  have hYlen : (((N'.filter fun it => !inCups C it).map W).flatten).length =
      itemsLen r.program (N'.filter fun it => !inCups C it) := by
    simp only [List.length_flatten, List.map_map, itemsLen]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp [hlen]
  refine ⟨?_, fun hwr => ?_⟩
  · rw [hpos]
    have := cupsFit_blocks r.program (s.program.word V.PQ) C N' hB hw [] _ hYlen
    simpa using this
  · -- the reading starts with a cup, read from its last item
    have hwr' : wraps C N = true := hwr
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.mp hwr'
    simp only [Bool.and_eq_true, beq_iff_eq] at hcw
    obtain ⟨hl, -⟩ := hcw
    obtain ⟨last, hlast⟩ : ∃ last, N.getLast? = some last := by
      cases h' : N.getLast? with
      | none => rw [h'] at hl; simp at hl
      | some x => exact ⟨x, rfl⟩
    rw [hlast] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    obtain ⟨init, hNe⟩ : ∃ init, N = init ++ [last] := List.getLast?_eq_some_iff.mp hlast
    have hN'e : N' = last :: init := by
      rw [hN']; unfold startReading; rw [if_pos hwr', hNe, List.rotate_eq_drop_append_take (by simp)]
      simp
    have hlC : inCups C last = true := List.any_eq_true.mpr ⟨c, hc, by simp [hl]⟩
    rw [hpos]
    rw [hN'e] at hB hw ⊢
    cases hB with
    | one _ _ ha _ => rw [ha] at hlC; cases hlC
    | cup a b rest c' hc' hac hbc hrest =>
      have haC : inCups C last = true := hlC
      simp only [blockPos, haC, ↓reduceIte, cupsWord]
      have e : (((((last :: b :: rest).filter fun it => !inCups C it).map W).flatten).take 0 ++
          (s.program.word V.PQ ++ WordNode.dualWord (s.program.word V.PQ)) ++
          ((((last :: b :: rest).filter fun it => !inCups C it).map W).flatten).drop 0) =
          s.program.word V.PQ ++ (WordNode.dualWord (s.program.word V.PQ) ++
            (((last :: b :: rest).filter fun it => !inCups C it).map W).flatten) := by simp
      rw [e]
      refine cupsWord_prefix _ _ _ _ fun p hp => ?_
      have := blockPos_ge r.program C rest _ p hp
      have hwa := hw last List.mem_cons_self haC
      simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      omega

end WBVisitKeys

end SymPlGH.Paper.Section14Record
