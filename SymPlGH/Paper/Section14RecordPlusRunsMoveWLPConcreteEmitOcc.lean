module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitChainsEmit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacMergeLeaves
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvItems
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvKeys

/-!
# The occurrences in the emitted vector (Lemma 14.11, Lemma 14.40)

Let the content `C` of the bigon be replaced by the emitted vector `E = emitE side B₀ H₀ J` before its last rotation,
with the readout leaf on the node `pD` of `M^∨` read beside it and added to a tree (`Record.swapRec`), where `pM` is
the letter of the exposed wire `M` and `pD` its dual, the base vector `B₀` and the gathering map `H₀` carry no
occurrence of a node of the program, and the runs of the map `J` follow those of `C` (`FormRunsS`). The new leaf is
`pM`. Then:

* the shared leaves are those before (`Record.swapRec_shared`): the new readout leaf adds the item node `pD`, which
  is a port of the expressions, so it lies above no shared leaf; and `pM` is no shared leaf, since it lies below that
  port (`not_sharedLeaf_of_portRoot`);
* a letter node other than `pM` occurs in no port of `pD` (`emit_readOcc`), and in `E` only inside `J`, where its
  occurrences go back to `C` through the runs of the form (`emitE_occOld`); the node `pM`, which occurs nowhere in `J`,
  occurs in `E` only on created letters (`emitE_occNew`);
* a local tensor of the kit with its legs carries no occurrence of a node of the program (`wrapOcc_noOccAt`);
* two occurrences of `pM` on one run stand at one letter of `M`, when the occurrences of the letter `p` lie on the
  outer runs of the place `kM p` of the source of `J` (`Record.SwapContent.emit_newLeafWires`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The shared leaves -/

theorem mem_allItems_iff_getD (r : Record) (it : RItem) :
    it ∈ r.allItems ↔ ∃ j < r.faces.length, it ∈ Record.faceReading (r.faces.getD j ([], [], 0)) := by
  rw [Record.allItems_eq, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hit⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, faceReading_mem_iff]; exact hit⟩
  · rintro ⟨j, hj, h⟩
    rw [List.getD_eq_getElem _ _ hj, faceReading_mem_iff] at h
    exact ⟨_, List.getElem_mem hj, h⟩

/-- **The item nodes of a record with a face replaced and a readout leaf added**: those before, and the node `pD`
of the new readout leaf. -/
theorem Record.swapRec_itemNodes {s : Record} {fi c' h κ₀ pD : ℕ} {R : List RItem} {tf : RTree → RTree}
    {Q : RTree → Prop} (hfi : fi < s.faces.length)
    (hR₁ : ∀ it ∈ R, it ∈ Record.faceReading (s.faces.getD fi ([], [], 0)) ∨ it.node = pD)
    (hR₂ : ∀ it ∈ Record.faceReading (s.faces.getD fi ([], [], 0)), it ∈ R)
    (hcr : ∀ T, (tf T).crossingsKN = T.crossingsKN)
    (hrd : ∀ T x, x ∈ (tf T).readoutsKND ↔ x ∈ T.readoutsKND ∨ (x = (κ₀, pD, 0) ∧ Q T)) :
    (∀ x ∈ Record.itemNodes s, x ∈ Record.itemNodes (s.swapRec fi R c' h tf)) ∧
      ∀ x ∈ Record.itemNodes (s.swapRec fi R c' h tf), x ∈ Record.itemNodes s ∨ x = pD := by
  have hread : ∀ y, y ∈ Record.readoutItems (s.swapRec fi R c' h tf) ↔
      y ∈ Record.readoutItems s ∨ ∃ T, (h, T) ∈ s.vertexTrees ∧ (y = (κ₀, pD, 0) ∧ Q T) :=
    fun y => Record.swapRec_readouts (fun T => hrd T y)
  have hcross := Record.swapRec_crossingItems (s := s) (fi := fi) (R := R) (c' := c') (h := h) hcr
  have hitems₁ : ∀ it ∈ s.allItems, it ∈ (s.swapRec fi R c' h tf).allItems := by
    intro it hit
    obtain ⟨j, hj, hm⟩ := (mem_allItems_iff_getD s it).mp hit
    refine (mem_allItems_iff_getD _ it).mpr ⟨j, by rw [Record.swapRec_length]; exact hj, ?_⟩
    by_cases hjf : j = fi
    · subst hjf; rw [Record.swapRec_reading_fi hfi]; exact hR₂ it hm
    · rw [Record.swapRec_other hjf]; exact hm
  have hitems₂ : ∀ it ∈ (s.swapRec fi R c' h tf).allItems, it ∈ s.allItems ∨ it.node = pD := by
    intro it hit
    obtain ⟨j, hj, hm⟩ := (mem_allItems_iff_getD _ it).mp hit
    rw [Record.swapRec_length] at hj
    by_cases hjf : j = fi
    · subst hjf
      rw [Record.swapRec_reading_fi hfi] at hm
      rcases hR₁ it hm with h1 | h1
      · exact .inl ((mem_allItems_iff_getD s it).mpr ⟨j, hj, h1⟩)
      · exact .inr h1
    · rw [Record.swapRec_other hjf] at hm
      exact .inl ((mem_allItems_iff_getD s it).mpr ⟨j, hj, hm⟩)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases mem_itemNodes.mp hx with h1 | ⟨κ, h1⟩ | ⟨κ, d, h1⟩
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h1
      exact mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, hitems₁ it hit, rfl⟩))
    · exact mem_itemNodes.mpr (.inr (.inl ⟨κ, by rw [hcross]; exact h1⟩))
    · exact mem_itemNodes.mpr (.inr (.inr ⟨κ, d, (hread _).mpr (.inl h1)⟩))
  · rcases mem_itemNodes.mp hx with h1 | ⟨κ, h1⟩ | ⟨κ, d, h1⟩
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h1
      rcases hitems₂ it hit with h2 | h2
      · exact .inl (mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, h2, rfl⟩)))
      · exact .inr h2
    · exact .inl (mem_itemNodes.mpr (.inr (.inl ⟨κ, by rw [← hcross]; exact h1⟩)))
    · rcases (hread _).mp h1 with h2 | ⟨T, -, h2, -⟩
      · exact .inl (mem_itemNodes.mpr (.inr (.inr ⟨κ, d, h2⟩)))
      · simp only [Prod.mk.injEq] at h2; exact .inr h2.2.1

/-- **The shared leaves of a record with a face replaced and a readout leaf on a port of the expressions added** are
those before. -/
theorem Record.swapRec_shared {s : Record} {fi c' h κ₀ pD : ℕ} {R : List RItem} {tf : RTree → RTree}
    {Q : RTree → Prop} (hfi : fi < s.faces.length)
    (hR₁ : ∀ it ∈ R, it ∈ Record.faceReading (s.faces.getD fi ([], [], 0)) ∨ it.node = pD)
    (hR₂ : ∀ it ∈ Record.faceReading (s.faces.getD fi ([], [], 0)), it ∈ R)
    (hcr : ∀ T, (tf T).crossingsKN = T.crossingsKN)
    (hrd : ∀ T x, x ∈ (tf T).readoutsKND ↔ x ∈ T.readoutsKND ∨ (x = (κ₀, pD, 0) ∧ Q T))
    (hD : ∃ e ∈ s.exprs, pD ∈ e.portRoots) :
    ∀ q, Record.SharedLeaf K (s.swapRec fi R c' h tf) q ↔ Record.SharedLeaf K s q := by
  obtain ⟨sub, sup⟩ := Record.swapRec_itemNodes (c' := c') (h := h) hfi hR₁ hR₂ hcr hrd
  intro q
  unfold Record.SharedLeaf
  rw [Record.swapRec_program, portFree_eq (r := s) (r' := s.swapRec fi R c' h tf) rfl rfl]
  constructor
  · rintro ⟨hl, hn⟩
    exact ⟨hl, fun p hp => hn p (sub p hp)⟩
  · rintro ⟨hl, hn⟩
    refine ⟨hl, fun p hp hr => ?_⟩
    rcases sup p hp with h1 | rfl
    · exact hn p h1 hr
    · obtain ⟨-, -, -, -, hpf⟩ := hl
      obtain ⟨e, he, hpe⟩ := hD
      exact hpf p (List.mem_flatMap.mpr ⟨e, he, hpe⟩) hr

/-- **A node below a port of the expressions is no shared leaf.** -/
theorem not_sharedLeaf_of_portRoot {r : Record} {p q : ℕ} (he : ∃ e ∈ r.exprs, p ∈ e.portRoots)
    (hr : ProgReach r.program p q) : ¬ Record.SharedLeaf K r q := by
  rintro ⟨⟨-, -, -, -, hpf⟩, -⟩
  obtain ⟨e, he, hpe⟩ := he
  exact hpf p (List.mem_flatMap.mpr ⟨e, he, hpe⟩) hr

/-! ## The occurrences of the letter nodes -/

section Occ

variable {ws : WordProgram} {pM pD : ℕ}

theorem lt_of_dual_occ (hB : Backward ws) (hpD : ws.getD pD .empty = .dual pM) (hDl : pD < ws.length) :
    pM < pD := by
  have := hB pD hDl
  rw [List.getD_eq_getElem _ _ hDl] at hpD
  rw [hpD] at this
  exact this

/-- **A letter node other than `pM` occurs neither in the port of `pM` nor in that of its dual `pD`.** -/
theorem emit_noReach_occ (hFR : Cat.FlatReach) (hB : Backward ws) (hpM : ∃ c o, ws.getD pM .empty = .letter c o)
    (hpD : ws.getD pD .empty = .dual pM) (hDl : pD < ws.length) {q : ℕ}
    (hq : ∃ c o, ws.getD q .empty = .letter c o) (hqM : q ≠ pM) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws pM, b) = [] ∧
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws pD, b) = [] := by
  have hql := letter_lt_sw hq
  have hMl : pM < ws.length := (lt_of_dual_occ hB hpD hDl).trans hDl
  have hqD : q ≠ pD := by
    rintro rfl; obtain ⟨c, o, h⟩ := hq; rw [hpD] at h; cases h
  refine ⟨hFR ws hB pM q hMl hql (fun h => hqM (progReach_letter hpM h)) b,
    hFR ws hB pD q hDl hql (fun h => ?_) b⟩
  rcases progReach_dual_letter hpM hpD h with h1 | h1
  · exact hqD h1
  · exact hqM h1

/-- **No letter node other than `pM` occurs in the port of `pD`** (the clause `readOcc` of the transfer). -/
theorem emit_readOcc (hFR : Cat.FlatReach) (hB : Backward ws) (hpM : ∃ c o, ws.getD pM .empty = .letter c o)
    (hpD : ws.getD pD .empty = .dual pM) (hDl : pD < ws.length) :
    ∀ q, (∃ c o, ws.getD q .empty = .letter c o) → ¬ q = pM →
      ∀ kd, kd ∉ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws pD, false) := by
  intro q hq hqM kd hkd
  rw [(emit_noReach_occ hFR hB hpM hpD hDl hq hqM false).2] at hkd
  exact List.not_mem_nil hkd

/-- **A local tensor of the kit with its legs carries no occurrence of a node of the program.** -/
theorem wrapOcc_noOccAt (hB : Backward ws) (hFR : Cat.FlatReach) {q : ℕ} (hq : q < ws.length) (i : ℕ)
    (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters) :
    ∀ B, ¬ OccAt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v) (Cat.flatAddr ws q) B := by
  rintro B ⟨e, he, -, bp, hbp, -, hkd⟩
  rw [vacLeavesFree_of_inN hB hFR hq (vacLeavesInN_wrapOcc (N := VacGood ws q) i k u v hu hv) e he bp hbp] at hkd
  exact List.not_mem_nil hkd

end Occ

section Emit

variable {s : Record} {side : Bool} {B₀ H₀ J C : CExpr P.R.signature} {pM pD : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **An old letter node occurs in the emitted vector only inside `J`, and its occurrences go back to `C`** (the
clause `occOld` of the transfer). -/
theorem emitE_occOld (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC) (hFR : Cat.FlatReach)
    (hB : Backward s.program) (hpM : ∃ c o, s.program.getD pM .empty = .letter c o)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program q) B)
    (hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H₀ (Cat.flatAddr s.program q) B) :
    ∀ q p x, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ q = pM →
      OccLetter (Cat.plusProgram s.program)
        (emitE side B₀ H₀ J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD)) (Cat.flatAddr s.program q) p x →
      ¬ embNew (emitOJ side B₀ H₀) (leafCount J) NewM x ∧
        ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y ∧
          ExprLinked (Cat.plusProgram s.program) C y (back (unshiftL (emitOJ side B₀ H₀) x)) := by
  intro q p x hq hqM hx
  have hql := letter_lt_sw hq
  obtain ⟨hp, B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
  have nMD := emit_noReach_occ (Cat := Cat) hFR hB hpM hpD hDl hq hqM false
  rcases emitE_occ_cases hB' with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨hle, h⟩
  · exact absurd h (hB₀ q hql B')
  · exact absurd h (hH₀ q hql B')
  · cases side <;> simp only [emitCup, Bool.false_eq_true, ite_false, ite_true, nMD.1, nMD.2] at h <;>
      exact absurd h List.not_mem_nil
  · rw [nMD.2] at h; exact absurd h List.not_mem_nil
  · have hJ : OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program q) p
        (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (unshiftB (emitOJ side B₀ H₀) B) p) :=
      (occLetter_iff _ _ _ _ _).mpr ⟨hp, _, h, rfl⟩
    obtain ⟨hnm, y, hy, hl⟩ := X.occ q p _ ⟨hql, hq⟩ hJ
    have hlt : B.leaf < emitOJ side B₀ H₀ + leafCount J := by
      obtain ⟨e, he, h1, -⟩ := h
      have := leavesFrom_range J 0 e he
      simp only [unshiftB] at h1
      omega
    refine ⟨?_, y, hy, hl⟩
    rintro (h1 | h1)
    · exact h1 ⟨hle, hlt⟩
    · exact hnm h1

/-- **The node `pM`, absent from `J`, occurs in the new content only on created letters** (the clause `occNew` of
the transfer). -/
theorem emit_occNew {E : CExpr P.R.signature} {oJ : ℕ} (M : ExprEmbed (Cat.plusProgram s.program) E J oJ)
    (hJ : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) J (Cat.flatAddr s.program pM) p y) :
    ∀ q p x, q = pM → OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      embNew oJ (leafCount J) NewM x := by
  rintro q p x rfl hx
  by_contra h
  obtain ⟨hin, -⟩ := not_embNew h
  exact hJ p _ (M.occ _ p x hx hin)

end Emit

/-! ## The wires of the new leaf -/

section Wires

variable {s s' : Record} {fi κ₀ pD pM : ℕ} {side : Bool} {E J C : CExpr P.R.signature} {oJ : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {NewM NewC : ℕ × ℕ → Prop}
  {TE : List ((ℕ × ℕ) × Bool)} {srcL : ℕ → Letter} {oEnd : ℕ → WPos} {olab : WPos → ℕ ⊕ ℕ}
  {iEnd₁ iEnd₂ : ℕ → WPos}

/-- **Two occurrences of `pM` on one run stand at one letter** (the clause `newLeafWires` of the transfer), when the
occurrences of the letter `p` are outer letters on the runs of the place `kM p` of the source of `J`. -/
theorem Record.SwapContent.emit_newLeafWires
    (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C (embNew oJ (leafCount J) NewM) NewC
      (fun x => back (unshiftL oJ x)) (fun y => shiftL oJ (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)))
    (M : ExprEmbed (Cat.plusProgram s.program) E J oJ)
    (O : Record.EmitOuter Cat K s' fi κ₀ oJ (Cat.plusProgram s.program) J srcL oEnd olab iEnd₁ iEnd₂)
    (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn oJ (leafCount J) vb.1) {kM : ℕ → ℕ} (hkM : ∀ p p', kM p = kM p' → p = p')
    (hlab : ∀ p x, Record.WOcc Cat K s' pM p x → emitOut fi κ₀ oJ (leafCount J) x ∧ olab x = .inl (kM p) ∧
      kM p < (runSrc (Cat.plusProgram s.program) J 0).length) :
    ∀ q q', q = pM → q' = pM → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p' := by
  rintro q q' rfl rfl p p' x y hx hy hl
  refine ⟨rfl, ?_⟩
  obtain ⟨hox, hlx, hkx⟩ := hlab p x hx
  obtain ⟨hoy, hly, hky⟩ := hlab p' y hy
  have hc := H.emit_cls_linked M O hTE hl (emit_out_new hox)
  rw [emitCls_out hox, emitCls_out hoy, hlx, hly] at hc
  have hc' : jEnds (Cat.plusProgram s.program) J (srcAt (Cat.plusProgram s.program) J (kM p)) =
      jEnds (Cat.plusProgram s.program) J (srcAt (Cat.plusProgram s.program) J (kM p')) := Sum.inl.inj hc
  have h2 : jEnds (Cat.plusProgram s.program) J (srcAt (Cat.plusProgram s.program) J (kM p')) (.src (kM p)) := by
    rw [← hc']; exact jEnds_self (q := .src (kM p)) hkx
  exact hkM _ _ (S.sep (kM p') hky (kM p) hkx h2.2).symm

end Wires

end SymPlGH.Paper.Section14Record
