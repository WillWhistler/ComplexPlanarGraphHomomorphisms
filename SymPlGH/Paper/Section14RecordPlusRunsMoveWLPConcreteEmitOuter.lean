module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitArcs
public import SymPlGH.Paper.Section14RecordPlusRunsFormGather
public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherBox
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunEnds

/-!
# The joins of the emitted vector (Lemma 14.11, (B2), (B5); Lemma 14.40)

The emitted vector with another wire, the cup of the exposed wire on the right of the gathering map of the other wire
(the hub on the left side), is the expression `G ; ((H ⊗ cup) ; (J ⊗ I))`: the base vector `G` of the other wire,
the gathering map `H` of that wire alone, the cup of the exposed wire, the aligned map `J` and the identity `I` of the
dual of the exposed wire. Its joins (`emitL_joins`) are the joins of `G`, of `H` and of `J`, each output of `G` with
the input of `H` at its place, each output of `H` with the source letter of `J` at its place, the first half of the
cup with the source letters of `J` that follow, and the second half of the cup with the letters of `I`, reversed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- The emitted vector on the left side of the hub. -/
abbrev emitLE (G H J : CExpr P.R.signature) (pc pd : ℕ × Bool) : CExpr P.R.signature :=
  .comp G (.comp (.tensor H (.cup pc)) (.tensor J (.identity pd)))

section Joins

variable {W : WordProgram} {G H J : CExpr P.R.signature} {pc pd : ℕ × Bool} {ma m : ℕ} {oG cG oH cH : ℕ → ℕ}
  (hG : GatherShape W G 0 ma oG cG) (hH : GatherShape W H ma ma oH cH)
  (hc : (portWordAt W pc).length = m) (hd : (portWordAt W pd).length = m)
  (hJ : (runSrc W J 0).length = ma + m)

theorem joinsAt_cup_false {p : ℕ × Bool} {o : ℕ} {x y : ℕ × ℕ} : ¬ JoinsAt W (CExpr.cup (S := P.R.signature) p) o x y := by
  rintro ⟨φ, h⟩; exact h

theorem joinsAt_identity_false {p : ℕ × Bool} {o : ℕ} {x y : ℕ × ℕ} :
    ¬ JoinsAt W (CExpr.identity (S := P.R.signature) p) o x y := by
  rintro ⟨φ, h⟩; exact h

include hG hH hc hd hJ in
/-- **The joins of the emitted vector on the left side** (see the head of the file). -/
theorem emitL_joins {x y : ℕ × ℕ} (h : JoinsAt W (emitLE G H J pc pd) 0 x y) :
    (x.1 < leafCount G ∧ y.1 < leafCount G ∧ JoinsAt W G 0 x y) ∨
    (leafCount G ≤ x.1 ∧ x.1 < leafCount G + leafCount H ∧ leafCount G ≤ y.1 ∧ y.1 < leafCount G + leafCount H ∧
      JoinsAt W H 0 (unshiftL (leafCount G) x) (unshiftL (leafCount G) y)) ∨
    (∃ j < ma, x = tgtLetter W G j ∧ y = (leafCount G + j, 0)) ∨
    (leafCount G + leafCount H + 1 ≤ x.1 ∧ leafCount G + leafCount H + 1 ≤ y.1 ∧
      JoinsAt W J 0 (unshiftL (leafCount G + leafCount H + 1) x) (unshiftL (leafCount G + leafCount H + 1) y)) ∨
    (∃ k < ma, x = shiftL (leafCount G) (tgtLetter W H k) ∧
      y = shiftL (leafCount G + leafCount H + 1) (srcLetter W J k)) ∨
    (∃ i < m, x = (leafCount G + leafCount H, i) ∧
      y = shiftL (leafCount G + leafCount H + 1) (srcLetter W J (ma + i))) ∨
    (∃ t < m, x = (leafCount G + leafCount H, m - 1 - t) ∧ y = (leafCount G + leafCount H + 1 + leafCount J, t)) := by
  have lQ : leafCount (CExpr.tensor H (CExpr.cup (S := P.R.signature) pc)) = leafCount H + 1 := rfl
  rcases joinsAt_comp0 G _ h with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hk, hy₀, rfl⟩
  · exact .inl ⟨hx, hy, hj⟩
  · rcases joinsAt_comp0 _ _ hj with ⟨hx', hy', hj'⟩ | ⟨hx', hy', hj'⟩ | ⟨k, a, b, y₀, hk, hy₀, hyy⟩
    · rcases joinsAt_tensor0 _ _ hj' with ⟨hx'', hy'', hj''⟩ | ⟨-, -, hj''⟩
      · simp only [unshiftL] at hx'' hy'' hj''
        refine .inr (.inl ⟨hx, by omega, hy, by omega, hj''⟩)
      · exact absurd hj'' joinsAt_cup_false
    · rw [lQ] at hx' hy' hj'
      rcases joinsAt_tensor0 _ _ hj' with ⟨hx'', hy'', hj''⟩ | ⟨-, -, hj''⟩
      · simp only [unshiftL] at hx' hy' hx'' hy'' hj''
        refine .inr (.inr (.inr (.inl ⟨by omega, by omega, ?_⟩)))
        have e1 : x.1 - leafCount G - (leafCount H + 1) = x.1 - (leafCount G + leafCount H + 1) := by omega
        have e2 : y.1 - leafCount G - (leafCount H + 1) = y.1 - (leafCount G + leafCount H + 1) := by omega
        simpa [unshiftL, e1, e2] using hj''
      · exact absurd hj'' joinsAt_identity_false
    · -- the pairs of the inner composite
      have hT : runTgt W (CExpr.tensor H (CExpr.cup (S := P.R.signature) pc)) 0 =
          runTgt W H 0 ++ (lettersAt (leafCount H) m false ++ (lettersAt (leafCount H) m true).reverse) := by
        simp only [runTgt, Nat.zero_add, hc]
      have hS : runSrc W (CExpr.tensor J (CExpr.identity (S := P.R.signature) pd)) 0 =
          runSrc W J 0 ++ lettersAt (leafCount J) m false := by
        simp only [runSrc, Nat.zero_add, hd]
      rw [hT] at hk
      rw [hS] at hy₀
      have hHl : (runTgt W H 0).length = ma := hH.tgtLen
      have hxx : x = shiftL (leafCount G) (unshiftL (leafCount G) x) := (shiftL_unshiftL hx).symm
      have hyy' : y = shiftL (leafCount G) (shiftL (leafCount H + 1) y₀) := by
        rw [← lQ, ← hyy]; exact (shiftL_unshiftL hy).symm
      have hL1 : ∀ (o : ℕ) (b : Bool), (lettersAt o m b).length = m := fun o b => by simp [lettersAt]
      by_cases k1 : k < ma
      · rw [List.getElem?_append_left (by rw [hHl]; exact k1)] at hk
        rw [List.getElem?_append_left (by rw [hJ]; omega)] at hy₀
        obtain ⟨-, hk'⟩ := tgt_of_getElem? hk
        obtain ⟨-, hy', -⟩ := src_of_getElem? hy₀
        refine .inr (.inr (.inr (.inr (.inl ⟨k, k1, ?_, ?_⟩))))
        · rw [hxx, hk']
        · rw [hyy', hy', shiftL_add]; congr 1; omega
      · rw [List.getElem?_append_right (by rw [hHl]; omega), hHl] at hk
        by_cases k2 : k < ma + m
        · rw [List.getElem?_append_left (by rw [hL1]; omega)] at hk
          rw [List.getElem?_append_left (by rw [hJ]; exact k2)] at hy₀
          obtain ⟨-, hy', -⟩ := src_of_getElem? hy₀
          simp only [lettersAt, List.getElem?_map, List.getElem?_range (show k - ma < m by omega),
            Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
          refine .inr (.inr (.inr (.inr (.inr (.inl ⟨k - ma, by omega, ?_, ?_⟩)))))
          · rw [hxx, ← hk.1]; simp only [shiftL, Prod.mk.injEq]; constructor <;> (try trivial) <;> omega
          · rw [hyy', hy', shiftL_add, show ma + (k - ma) = k by omega]; congr 1; omega
        · rw [List.getElem?_append_right (by rw [hL1]; omega), hL1] at hk
          rw [List.getElem?_append_right (by rw [hJ]; omega), hJ] at hy₀
          have hlt : k - ma - m < m := by
            by_contra hc'
            rw [List.getElem?_eq_none (by rw [List.length_reverse, hL1]; omega)] at hk; cases hk
          have hlt' : k - (ma + m) < m := by omega
          rw [List.getElem?_reverse (by rw [hL1]; omega)] at hk
          simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map,
            List.getElem?_range (show m - 1 - (k - ma - m) < m by omega), Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hk
          simp only [lettersAt, List.getElem?_map, List.getElem?_range hlt',
            Option.map_some, Option.some.injEq, Prod.mk.injEq] at hy₀
          refine .inr (.inr (.inr (.inr (.inr (.inr ⟨k - ma - m, hlt, ?_, ?_⟩)))))
          · rw [hxx, ← hk.1]; simp only [shiftL, Prod.mk.injEq]; constructor <;> (try trivial) <;> omega
          · rw [hyy', ← hy₀.1]; simp only [shiftL, Prod.mk.injEq]; constructor <;> (try trivial) <;> omega
  · -- the pairs of the outer composite
    have hS : runSrc W (CExpr.comp (CExpr.tensor H (CExpr.cup (S := P.R.signature) pc))
        (CExpr.tensor J (CExpr.identity pd))) 0 = runSrc W H 0 := by
      simp [runSrc]
    rw [hS] at hy₀
    obtain ⟨hk1, hy', -⟩ := src_of_getElem? hy₀
    rw [hH.srcLen] at hk1
    have := hH.src k hk1
    rw [hy₀] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨-, hx'⟩ := tgt_of_getElem? hk
    refine .inr (.inr (.inl ⟨k, hk1, hx', ?_⟩))
    rw [this.1]; simp [shiftL, Nat.add_comm]

end Joins

/-! ## The letters, the markers, the target and the runs of the pieces -/

section Pieces

variable {W : WordProgram} {G H J : CExpr P.R.signature} {pc pd : ℕ × Bool}

theorem emitL_markers {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (emitLE G H J pc pd)) :
    e ∈ markers G ∨ (∃ e' ∈ markers H, e = (e'.1 + leafCount G, e'.2)) ∨
      (∃ e' ∈ markers J, e = (e'.1 + (leafCount G + leafCount H + 1), e'.2)) := by
  rcases mem_markers_comp.mp he with he | ⟨e₁, he₁, rfl⟩
  · exact .inl he
  rcases mem_markers_comp.mp he₁ with he₂ | ⟨e₂, he₂, rfl⟩
  · rw [markers_tensor] at he₂
    rcases List.mem_append.mp he₂ with he₃ | he₃
    · exact .inr (.inl ⟨e₁, he₃, rfl⟩)
    · obtain ⟨e₃, he₃, -⟩ := List.mem_map.mp he₃
      simp [markers, leavesFrom] at he₃
  · rw [markers_tensor] at he₂
    rcases List.mem_append.mp he₂ with he₃ | he₃
    · refine .inr (.inr ⟨e₂, he₃, ?_⟩)
      simp only [leafCount, Prod.mk.injEq, and_true]; omega
    · obtain ⟨e₃, he₃, -⟩ := List.mem_map.mp he₃
      simp [markers, leavesFrom] at he₃

theorem emitL_marker_G {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers G) : e ∈ markers (emitLE G H J pc pd) :=
  mem_markers_comp.mpr (.inl he)

theorem emitL_marker_H {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers H) :
    (e.1 + leafCount G, e.2) ∈ markers (emitLE G H J pc pd) := by
  refine mem_markers_comp.mpr (.inr ⟨e, mem_markers_comp.mpr (.inl ?_), rfl⟩)
  rw [markers_tensor]; exact List.mem_append_left _ he

theorem emitL_tgt : runTgt W (emitLE G H J pc pd) 0 =
    (runTgt W J 0).map (shiftLB (leafCount G + leafCount H + 1)) ++
      lettersAt (leafCount G + leafCount H + 1 + leafCount J) (portWordAt W pd).length false := by
  simp only [emitLE, runTgt, leafCount, Nat.zero_add]
  rw [runTgt_offset W J]
  congr 2 <;> omega

theorem emitL_letter {y : ℕ × ℕ} (h : RunLetter W (emitLE G H J pc pd) y) :
    (y.1 < leafCount G ∧ LetterAt W G 0 y) ∨
    (leafCount G ≤ y.1 ∧ y.1 < leafCount G + leafCount H ∧ LetterAt W H 0 (unshiftL (leafCount G) y)) ∨
    (y.1 = leafCount G + leafCount H ∧ y.2 < (portWordAt W pc).length) ∨
    (leafCount G + leafCount H + 1 ≤ y.1 ∧ y.1 < leafCount G + leafCount H + 1 + leafCount J) ∨
    (y.1 = leafCount G + leafCount H + 1 + leafCount J ∧ y.2 < (portWordAt W pd).length) := by
  rw [runLetter_eq] at h
  rcases letterAt_comp.mp h with h | h
  · exact .inl ⟨by have := (letterAt_range h).2; omega, h⟩
  rcases letterAt_comp.mp h with h | h
  · rcases (letterAt_comp (f := H) (g := CExpr.cup pc)).mp (show LetterAt W (.comp H (.cup pc)) _ y from h) with h' | h'
    · have r := letterAt_range h'
      refine .inr (.inl ⟨by omega, by omega, ?_⟩)
      rw [← letterAt_offset W H (leafCount G), shiftL_unshiftL (by omega)]
      simpa using h'
    · obtain ⟨e, he, h1, h2⟩ := h'
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only at h1
      rcases h2 with h2 | h2
      · simp [runSrc] at h2
      · simp only [runTgt, List.map_append, List.mem_append, lettersAt, List.map_map, List.map_reverse,
          List.mem_map, List.mem_range, List.mem_reverse, Function.comp] at h2
        refine .inr (.inr (.inl ⟨by simp at h1; omega, ?_⟩))
        rcases h2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi
  · rcases (letterAt_comp (f := J) (g := CExpr.identity pd)).mp
      (show LetterAt W (.comp J (.identity pd)) _ y from h) with h' | h'
    · have r := letterAt_range h'
      exact .inr (.inr (.inr (.inl ⟨by simp only [leafCount] at r; omega, by simp only [leafCount] at r; omega⟩)))
    · obtain ⟨e, he, h1, h2⟩ := h'
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only at h1
      refine .inr (.inr (.inr (.inr ⟨by simp only [leafCount] at h1; omega, ?_⟩)))
      rcases h2 with h2 | h2 <;>
        · simp only [runSrc, runTgt, lettersAt, List.map_map, List.mem_map, List.mem_range] at h2
          obtain ⟨i, hi, rfl⟩ := h2
          exact hi

theorem emitL_linked_G {u v : ℕ × ℕ} (h : LinkedAt W G 0 u v) : LinkedAt W (emitLE G H J pc pd) 0 u v :=
  LinkedAt.comp_left h

theorem emitL_linked_H {u v : ℕ × ℕ} (h : LinkedAt W H 0 u v) :
    LinkedAt W (emitLE G H J pc pd) 0 (shiftL (leafCount G) u) (shiftL (leafCount G) v) :=
  linkedAt_comp_right0 (LinkedAt.comp_left (LinkedAt.tensor_left h))

end Pieces

/-! ## The slots of the new readout and the flags of the ends -/

section Slots

variable {Cat : PlusCatalogue P} {K : RecordKit} {s s' : Record} {fi κ₀ pD : ℕ} {side : Bool}
  {E C : CExpr P.R.signature} {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE OE : List ((ℕ × ℕ) × Bool)}
  (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C NewE GoneC bE fE TE OE)
include H

omit H in
theorem swapSlots_getElem? {s : Record} {κ₀ pD t : ℕ} (ht : t < Record.itemLen Cat s pD) :
    (swapSlots Cat s κ₀ pD)[t]? = some (κ₀, readSide, t) := by
  unfold swapSlots; rw [List.getElem?_map, List.getElem?_range ht]; rfl

/-- **A slot join of the face `fi`**: a letter of the new readout with the letter of `TE` at its place, or an old
slot with a letter of `OE`. -/
theorem Record.SwapContent.slot_cases {y : ℕ × ℕ} {κ c k : ℕ}
    (h : Record.WJoin Cat K s' (.content fi y) (.side κ c k)) :
    (κ = κ₀ ∧ c = readSide ∧ ∃ b, TE[k]? = some (y, b)) ∨ (κ ≠ κ₀ ∧ ∃ b, (y, b) ∈ OE) := by
  obtain ⟨-, j, b, hx, hk⟩ := h
  rw [H.plusProgram, H.content_fi, H.tgt] at hx
  rw [H.slots] at hk
  have hT := H.lenT
  have hO := H.lenOE
  cases side with
  | true =>
    simp only [ite_true] at hx hk
    by_cases hj : j < TE.length
    · rw [List.getElem?_append_left hj] at hx
      rw [List.getElem?_append_left (by omega)] at hk
      obtain ⟨h1, h2, h3, -⟩ := Record.SwapContent.swapSlots_key hk
      subst h3
      exact .inl ⟨h1, h2, b, hx⟩
    · rw [List.getElem?_append_right (by omega)] at hx
      rw [List.getElem?_append_right (by omega), hT] at hk
      exact .inr ⟨H.slot_key hk, b, List.mem_of_getElem? hx⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hx hk
    by_cases hj : j < OE.length
    · rw [List.getElem?_append_left hj] at hx
      rw [List.getElem?_append_left (by omega)] at hk
      exact .inr ⟨H.slot_key hk, b, List.mem_of_getElem? hx⟩
    · rw [List.getElem?_append_right (by omega)] at hx
      rw [List.getElem?_append_right (by omega), ← hO] at hk
      obtain ⟨h1, h2, h3, -⟩ := Record.SwapContent.swapSlots_key hk
      rw [← h3] at hx
      exact .inl ⟨h1, h2, b, hx⟩

/-- **The letter of `TE` at the place `t` is joined to the letter `t` of the new readout.** -/
theorem Record.SwapContent.slot_join {t : ℕ} {y : ℕ × ℕ} {b : Bool} (ht : TE[t]? = some (y, b)) :
    Record.WJoin Cat K s' (.content fi y) (.side κ₀ readSide t) := by
  have hT := H.lenT
  have hO := H.lenOE
  have htl : t < TE.length := (List.getElem?_eq_some_iff.mp ht).1
  have hti : t < Record.itemLen Cat s pD := by rw [← H.tgtLenT]; exact htl
  refine ⟨by rw [H.length]; exact H.fi_lt, ?_⟩
  rw [H.plusProgram, H.content_fi, H.tgt, H.slots]
  cases side with
  | true =>
    refine ⟨t, b, ?_, ?_⟩
    · simp only [ite_true]; rw [List.getElem?_append_left htl]; exact ht
    · simp only [ite_true]; rw [List.getElem?_append_left (by omega)]; exact swapSlots_getElem? hti
  | false =>
    refine ⟨OE.length + t, b, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]; rw [List.getElem?_append_right (by omega)]; simpa using ht
    · simp only [Bool.false_eq_true, ite_false]; rw [List.getElem?_append_right (by omega), hO]
      simpa using swapSlots_getElem? hti

/-- The flags of a marker of the new content at the face `fi`. -/
theorem Record.SwapContent.marker_flags {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers E) :
    (Record.AuxAt Cat K s' (.content fi (e.1, 0)) ↔ Record.markerAux Cat K s e = true) ∧
      (Record.StartAt Cat K s' (.content fi (e.1, 0)) ↔
        Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) := by
  have heE : e ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' fi)) := by rw [H.content_fi]; exact he
  have hfl : fi < s'.faces.length := by rw [H.length]; exact H.fi_lt
  refine ⟨⟨?_, fun h => .inl ⟨fi, _, rfl, hfl, e, heE, rfl, by rw [markerAux_congr_sw H.program H.exprs]; exact h⟩⟩,
    ⟨?_, fun h => .inl ⟨fi, _, rfl, hfl, e, heE, rfl, by rw [runStarts_congr_sw H.program H.exprs]; exact h⟩⟩⟩
  · rintro (⟨f, y, hfy, -, e', he', hy, hax⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      have : e' = e := markers_eq_of_fst he' heE (by simpa using hy.symm)
      rw [this, markerAux_congr_sw H.program H.exprs] at hax; exact hax
    · cases h
  · rintro (⟨f, y, hfy, -, e', he', hy, hst⟩ | ⟨_, _, h, -⟩)
    · simp only [WPos.content.injEq] at hfy
      obtain ⟨rfl, rfl⟩ := hfy
      have : e' = e := markers_eq_of_fst he' heE (by simpa using hy.symm)
      rw [this, runStarts_congr_sw H.program H.exprs] at hst; exact hst
    · cases h

/-- The flags of a letter of the new readout. -/
theorem Record.SwapContent.readout_flags {t : ℕ} (ht : t < Record.itemLen Cat s pD) :
    (Record.AuxAt Cat K s' (.side κ₀ 2 t) ↔
      ∃ a, (Cat.flatW (s.program.word pD))[t]? = some a ∧ Cat.isColour a = false) ∧
    (Record.StartAt Cat K s' (.side κ₀ 2 t) ↔
      ∃ a, (Cat.flatW (s.program.word pD))[t]? = some a ∧ Cat.isColour a = false ∧ a.2 = true) := by
  have hmem : (κ₀, pD, 0) ∈ Record.readoutItems s' := (H.readouts κ₀ pD 0).mpr (.inr ⟨rfl, rfl, rfl⟩)
  have only : ∀ p d, (κ₀, p, d) ∈ Record.readoutItems s' → p = pD ∧ d = 0 := by
    intro p d h
    rcases (H.readouts κ₀ p d).mp h with h | h
    · exact absurd h (H.freshRead p d)
    · exact ⟨h.2.1, h.2.2⟩
  have hiL : Record.itemLen Cat s' pD = Record.itemLen Cat s pD := by rw [H.itemLen]
  constructor
  · constructor
    · rintro (⟨_, _, h, -⟩ | ⟨κ, k, h, p, d, hp, hk, -, a, ha, hc⟩)
      · cases h
      · simp only [WPos.side.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := only p d hp
        rw [H.program] at ha
        exact ⟨a, ha, hc⟩
    · rintro ⟨a, ha, hc⟩
      refine .inr ⟨κ₀, t, rfl, pD, 0, hmem, by rw [hiL]; exact ht, fun ij hij => by simp [Record.readoutPairs] at hij,
        a, by rw [H.program]; exact ha, hc⟩
  · constructor
    · rintro (⟨_, _, h, -⟩ | ⟨κ, k, h, p, d, hp, hk, -, a, ha, hc, hd⟩)
      · cases h
      · simp only [WPos.side.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := only p d hp
        rw [H.program] at ha
        exact ⟨a, ha, hc, hd⟩
    · rintro ⟨a, ha, hc, hd⟩
      refine .inr ⟨κ₀, t, rfl, pD, 0, hmem, by rw [hiL]; exact ht, fun ij hij => by simp [Record.readoutPairs] at hij,
        a, by rw [H.program]; exact ha, hc, hd⟩

/-- A letter of the new readout is an end of the diagram. -/
theorem Record.SwapContent.readout_end {t : ℕ} (ht : t < Record.itemLen Cat s pD) :
    Record.WEnd Cat K s' (.side κ₀ 2 t) :=
  ⟨pD, 0, (H.readouts κ₀ pD 0).mpr (.inr ⟨rfl, rfl, rfl⟩), rfl, by rw [H.itemLen]; exact ht,
    fun ij hij => by simp [Record.readoutPairs] at hij⟩

/-- No two letters of the new readout are joined. -/
theorem Record.SwapContent.readout_no_join {c k : ℕ} {b : WPos} (h : Record.WJoin Cat K s' (.side κ₀ c k) b) : False := by
  cases b with
  | content _ _ => exact h
  | side κ' c' k' =>
    obtain ⟨-, ⟨p, hp, -⟩ | ⟨p, d, hp, -, -, hij⟩⟩ := h
    · exact H.freshCross p ((H.cross κ₀ p).mp hp)
    · rcases (H.readouts κ₀ p d).mp hp with h | ⟨-, -, rfl⟩
      · exact H.freshRead p d h
      · simp [Record.readoutPairs] at hij

end Slots

end SymPlGH.Paper.Section14Record
