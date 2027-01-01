module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesNodes

/-!
# A crossing passing one letter carries the occurrences (Lemma 14.40, (R3); Lemma 14.22)

At a crossing passing one letter (`CrossShape`: the source `Y a` and the target `a' Y` for the string `Y` of a node
`pn` and letters `a`, `a'`), the occurrences of a node `X` other than the two letters and the two concatenations are
those of `Y`, in the source from its first letter and in the target from its second (`crossShape_occs`). So the
joins of the crossing carry the occurrences, an occurrence in the target to the one in the source one place back
(`goodE_crossShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The occurrences at a crossing passing one letter**: those of the passed string, from the first letter of the
source and from the second letter of the target. -/
theorem crossShape_occs {ws : WordProgram} {X : ℕ} {s t : ℕ × Bool} (hsh : CrossShape ws X s t) (hXs : X ≠ s.1)
    (hXa : ∀ pn a, ws.getD s.1 .empty = .cat pn a → X ≠ a) :
    ∃ pn, (portWordAt ws s).length = (ws.word pn).length + 1 ∧ (portWordAt ws t).length = (ws.word pn).length + 1 ∧
      portOccs ws X s = subOcc ws X (pn + 1) pn ∧
      portOccs ws X t = (subOcc ws X (pn + 1) pn).map fun kd => (kd.1 + 1, kd.2) := by
  obtain ⟨hs2, ht2, pn, a, a', hS, hT, hpnS, haS, hpnT, ha'T, hlet, hlet', hXa', hXT⟩ := hsh
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only at hs2 ht2 hS hT hpnS haS hpnT ha'T hXT hXs hXa
  subst hs2 ht2
  have hXa0 := hXa pn a hS
  have ws1 := word_cat_read hS hpnS haS
  have wt1 := word_cat_read hT ha'T hpnT
  have l1 := length_word_of_letter hlet
  have l1' := length_word_of_letter hlet'
  refine ⟨pn, by simp [portWordAt, ws1, l1], by simp [portWordAt, wt1, l1']; omega, ?_, ?_⟩
  · simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id']
    rw [subOcc]
    simp only [hS, Ne.symm hXs, ↓reduceIte, List.nil_append, hpnS, haS,
      subOcc_of_letter hlet hXa0, List.map_nil, List.append_nil]
    exact subOcc_fuel ws X pn s1 (pn + 1) (by omega) (by omega)
  · simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id']
    rw [subOcc]
    simp only [hT, Ne.symm hXT, ↓reduceIte, List.nil_append, ha'T, hpnT,
      subOcc_of_letter hlet' hXa', l1']
    rw [subOcc_fuel ws X pn t1 (pn + 1) (by omega) (by omega)]

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The joins of a crossing passing one letter carry the occurrences.** -/
theorem goodE_crossShape {l : ℕ} {s t : ℕ × Bool} {X : ℕ} (hsh : CrossShape (Cat.plusProgram ws) X s t)
    (hXs : X ≠ s.1) (hXa : ∀ pn a, (Cat.plusProgram ws).getD s.1 .empty = .cat pn a → X ≠ a) (o : ℕ) :
    GoodE Cat ws (.table l s t) o X := by
  obtain ⟨hlen, hpos, hlet⟩ := crossShape_letters hsh
  obtain ⟨pn, hls, hlt, hos, hot⟩ := crossShape_occs hsh hXs hXa
  have hbd : ∀ kd ∈ subOcc (Cat.plusProgram ws) X (pn + 1) pn, kd.1 + ((Cat.plusProgram ws).word X).length ≤ ((Cat.plusProgram ws).word pn).length := fun kd hk =>
    subOcc_le_length (Cat.plusProgram ws) X (pn + 1) pn kd hk
  -- the occurrences of the leaf
  have occ_of : ∀ B, OccAtO Cat ws (.table l s t) o X B →
      B.leaf = o ∧ ((B.port = 0 ∧ (B.off, B.rev) ∈ subOcc (Cat.plusProgram ws) X (pn + 1) pn) ∨
        (B.port = (portWordAt (Cat.plusProgram ws) s).length ∧ ∃ k, B.off = k + 1 ∧ (k, B.rev) ∈ subOcc (Cat.plusProgram ws) X (pn + 1) pn)) := by
    rintro B ⟨e, he, h1, bp, hbp, h2, hk⟩
    simp only [leavesFrom, List.mem_singleton] at he
    subst he
    refine ⟨h1.symm, ?_⟩
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · exact .inl ⟨h2.symm, by rw [← hos]; exact hk⟩
    · rw [hot] at hk
      obtain ⟨kd, hkd, he⟩ := List.mem_map.mp hk
      simp only [Prod.mk.injEq] at he
      refine .inr ⟨h2.symm, kd.1, he.1.symm, ?_⟩
      rw [← he.2]; exact hkd
  have occ_s : ∀ k rv, (k, rv) ∈ subOcc (Cat.plusProgram ws) X (pn + 1) pn →
      OccAtO Cat ws (.table l s t) o X ⟨o, 0, k, rv⟩ := fun k rv hk =>
    ⟨(o, .table l s t), by simp [leavesFrom], rfl, (0, s), by simp [leafPorts], rfl, by rw [hos]; exact hk⟩
  have occ_t : ∀ k rv, (k, rv) ∈ subOcc (Cat.plusProgram ws) X (pn + 1) pn →
      OccAtO Cat ws (.table l s t) o X ⟨o, (portWordAt (Cat.plusProgram ws) s).length, k + 1, rv⟩ := fun k rv hk =>
    ⟨(o, .table l s t), by simp [leavesFrom], rfl, ((portWordAt (Cat.plusProgram ws) s).length, t), by simp [leafPorts], rfl,
      by rw [hot]; exact List.mem_map.mpr ⟨(k, rv), hk, rfl⟩⟩
  have cross : ∀ k rv, (k, rv) ∈ subOcc (Cat.plusProgram ws) X (pn + 1) pn →
      CrossO Cat ws (.table l s t) o X ⟨o, 0, k, rv⟩ ⟨o, (portWordAt (Cat.plusProgram ws) s).length, k + 1, rv⟩ := fun k rv hk => by
    have hb := hbd _ hk
    refine ⟨l, s, t, by simp [leavesFrom], rfl, rfl, rfl, fun p hp => ?_⟩
    refine ⟨k + 1 + (if rv then ((Cat.plusProgram ws).word X).length - 1 - p else p), ?_, ?_, ?_, rfl⟩
    · rw [hlt]; split <;> omega
    · simp only [blockLetter]; congr 1; split <;> omega
    · simp only [blockLetter]
      rw [(hlet _ (by omega) (by rw [hlt]; split <;> omega)).1]
      congr 1; split <;> omega
  intro x y φ hj
  obtain ⟨j, hj, rfl, rfl, -⟩ := hj
  have hls' : (portWordAt (Cat.plusProgram ws) s).length = ((Cat.plusProgram ws).word pn).length + 1 := hls
  have htc0 : tableCont (Cat.plusProgram ws) s (portWordAt (Cat.plusProgram ws) s).length 0 =
      (portWordAt (Cat.plusProgram ws) s).length - 1 := by
    obtain ⟨hs2, -, pn', a, a', hS', -, -, -, -, -, hlet0, -⟩ := hsh
    unfold tableCont
    rw [hs2, hS']
    simp only [Bool.false_eq_true, ↓reduceIte, length_word_of_letter hlet0]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun B p hB hp hBx => ?_, fun B p hB hp hBx => ?_⟩
  · simp only [PlusCatalogue.qLen] at hp
    obtain ⟨hlo, hpo | ⟨hpo, k, hko, hk⟩⟩ := occ_of B hB
    · exfalso
      have hb := hbd _ hpo.2
      simp only [blockLetter, Prod.mk.injEq, hpo.1] at hBx
      cases hr : B.rev <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hBx hb <;> omega
    · have hb := hbd _ hk
      have hBe : B = ⟨o, (portWordAt (Cat.plusProgram ws) s).length, k + 1, B.rev⟩ := by
        obtain ⟨b1, b2, b3, b4⟩ := B; simp only at hlo hpo hko ⊢; rw [hlo, hpo, hko]
      simp only [blockLetter, Prod.mk.injEq, hpo, hko] at hBx
      have hj1 : 1 ≤ j := by
        cases hr : B.rev <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hBx <;> omega
      refine ⟨⟨o, 0, k, B.rev⟩, occ_s k B.rev hk, ?_, ?_⟩
      · simp only [blockLetter, Prod.mk.injEq]
        rw [(hlet j hj1 hj).1]
        refine ⟨trivial, ?_⟩
        cases hr : B.rev <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hBx hb ⊢ <;> omega
      · rw [hBe]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨occ_s k B.rev hk, occ_t k B.rev hk,
          .inr (cross k B.rev hk)⟩)
  · simp only [PlusCatalogue.qLen] at hp
    obtain ⟨hlo, hpo | ⟨hpo, k, hko, hk⟩⟩ := occ_of B hB
    · have hk := hpo.2
      have hb := hbd _ hk
      have hBe : B = ⟨o, 0, B.off, B.rev⟩ := by
        obtain ⟨b1, b2, b3, b4⟩ := B; simp only at hlo hpo ⊢; rw [hlo, hpo.1]
      simp only [blockLetter, Prod.mk.injEq, hpo.1] at hBx
      have hj1 : 1 ≤ j := by
        by_contra h0
        have h0' : j = 0 := by omega
        subst h0'
        rw [htc0] at hBx
        cases hr : B.rev <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hBx hb <;> omega
      rw [(hlet j hj1 hj).1] at hBx
      refine ⟨⟨o, (portWordAt (Cat.plusProgram ws) s).length, B.off + 1, B.rev⟩, occ_t _ _ hk, ?_, ?_⟩
      · simp only [blockLetter, Prod.mk.injEq]
        refine ⟨trivial, ?_⟩
        cases hr : B.rev <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hBx hb ⊢ <;> omega
      · rw [hBe]
        exact Relation.EqvGen.rel _ _ ⟨occ_s _ _ hk, occ_t _ _ hk, .inr (cross _ _ hk)⟩
    · exfalso
      have hb := hbd _ hk
      simp only [blockLetter, Prod.mk.injEq, hpo, hko] at hBx
      have htc : tableCont (Cat.plusProgram ws) s (portWordAt (Cat.plusProgram ws) s).length j <
          (portWordAt (Cat.plusProgram ws) s).length := by
        unfold tableCont
        obtain ⟨hs2, -, pn', a, a', hS', -, -, -, -, -, hlet0, -⟩ := hsh
        rw [hs2, hS']
        simp only [Bool.false_eq_true, ↓reduceIte, length_word_of_letter hlet0]
        exact Nat.mod_lt _ (by omega)
      cases hr : B.rev <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hBx <;> omega

/-! ## Segments of letters tied to the occurrences -/

variable (Cat ws) in
/-- **A segment of letters tied to the occurrences** of the port `w`: the occurrence `kd` of `Q` stands at the
letters of the segment as `blk kd` does, and every occurrence with a letter in the segment is such an occurrence, at
its place. -/
def SegTie (c : CExpr P.R.signature) (o Q : ℕ) (L : List (ℕ × ℕ)) (w : ℕ × Bool) (blk : ℕ × Bool → OccBlock) :
    Prop :=
  L.length = Cat.plen ws w ∧
  (∀ kd ∈ portOccs (Cat.plusProgram ws) Q w, OccAtO Cat ws c o Q (blk kd) ∧
    ∀ p < Cat.qLen ws Q, L[Cat.occPos ws Q kd p]? = some (blockLetter (Cat.plusProgram ws) Q (blk kd) p)) ∧
  ∀ (B : OccBlock) (p m : ℕ) (x : ℕ × ℕ), OccAtO Cat ws c o Q B → p < Cat.qLen ws Q →
    blockLetter (Cat.plusProgram ws) Q B p = x → L[m]? = some x →
    ∃ kd ∈ portOccs (Cat.plusProgram ws) Q w, B = blk kd ∧ m = Cat.occPos ws Q kd p

theorem segTie_of_runTie {c : CExpr P.R.signature} {o Q : ℕ} {R : PRun} (h : RunTie Cat ws c o Q R) :
    SegTie Cat ws c o Q (Cat.runLetters ws R) R.2.1 (Cat.runBlock ws Q R) :=
  ⟨length_runLetters Cat ws R, fun kd hk => ⟨h.1 kd hk, fun p hp => runBlock_letter Cat ws Q R hk hp⟩, h.2⟩

/-- **The joins between two tied segments of the same port, at the same places of a composite, carry the
occurrences.** -/
theorem ifaceOn_seg {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ S₁ S₂ L₁ L₂ : List (ℕ × ℕ)} {w : ℕ × Bool}
    {b₁ b₂ : ℕ × Bool → OccBlock}
    (hc : (T₁ ++ L₁ ++ T₂, S₁ ++ L₂ ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o) (hl : T₁.length = S₁.length)
    (h₁ : SegTie Cat ws c o Q L₁ w b₁) (h₂ : SegTie Cat ws c o Q L₂ w b₂) : IfaceOn Cat ws c o Q L₁ L₂ := by
  have hlen : L₁.length = L₂.length := by rw [h₁.1, h₂.1]
  have step : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q w, StepO Cat ws c o Q (b₁ kd) (b₂ kd) := by
    intro kd hk
    refine ⟨_, _, hc, fun p hp => ⟨T₁.length + Cat.occPos ws Q kd p, ?_, ?_⟩⟩
    · have e := (h₁.2.1 kd hk).2 p hp
      have hlt := (List.getElem?_eq_some_iff.mp e).1
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hlt]
      exact e
    · have e := (h₂.2.1 kd hk).2 p hp
      have hlt := (List.getElem?_eq_some_iff.mp e).1
      rw [List.append_assoc, hl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hlt]
      exact e
  have side : ∀ (La Lb : List (ℕ × ℕ)) (ba bb : ℕ × Bool → OccBlock), SegTie Cat ws c o Q La w ba →
      SegTie Cat ws c o Q Lb w bb →
      (∀ kd ∈ portOccs (Cat.plusProgram ws) Q w, ChainX Cat ws c o Q (ba kd) (bb kd)) →
      ∀ (k : ℕ) (x y : ℕ × ℕ), La[k]? = some x → Lb[k]? = some y → GoodJoin Cat ws c o Q x y := by
    intro La Lb ba bb ha hb hch k x y hx hy B p hB hp hBx
    obtain ⟨kd, hk, rfl, rfl⟩ := ha.2.2 B p _ x hB hp hBx hx
    refine ⟨bb kd, (hb.2.1 kd hk).1, ?_, hch kd hk⟩
    have e := (hb.2.1 kd hk).2 p hp
    rw [hy] at e
    exact (Option.some.inj e).symm
  intro k x y hx hy
  refine ⟨side L₁ L₂ b₁ b₂ h₁ h₂ (fun kd hk => Relation.EqvGen.rel _ _
      ⟨(h₁.2.1 kd hk).1, (h₂.2.1 kd hk).1, .inl (step kd hk)⟩) k x y hx hy,
    side L₂ L₁ b₂ b₁ h₂ h₁ (fun kd hk => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      ⟨(h₁.2.1 kd hk).1, (h₂.2.1 kd hk).1, .inl (step kd hk)⟩)) k y x hy hx⟩

/-! ## The segments of a crossing passing one letter -/

section TableSegs

variable {c : CExpr P.R.signature} {o o' l Q : ℕ} {s t w : ℕ × Bool}
  (hm : (o', CExpr.table l s t) ∈ leavesFrom c o)
  (hs : portOccs (Cat.plusProgram ws) Q s = portOccs (Cat.plusProgram ws) Q w)
  (ht : portOccs (Cat.plusProgram ws) Q t = (portOccs (Cat.plusProgram ws) Q w).map fun kd => (kd.1 + 1, kd.2))
  (hls : (portWordAt (Cat.plusProgram ws) s).length = Cat.plen ws w + 1)
include hm hs ht hls

/-- An occurrence at the leaf of a crossing passing one letter: in the passed string of the source, or one place
further in the target. -/
theorem table_occ {B : OccBlock} (hB : OccAtO Cat ws c o Q B) (hl : B.leaf = o') :
    ∃ kd ∈ portOccs (Cat.plusProgram ws) Q w,
      B = ⟨o', 0, kd.1, kd.2⟩ ∨ B = ⟨o', (portWordAt (Cat.plusProgram ws) s).length, kd.1 + 1, kd.2⟩ := by
  obtain ⟨e, he, h1, bp, hbp, h2, hk⟩ := hB
  have he' : (o', e.2) ∈ leavesFrom c o := by rw [← hl, ← h1]; exact he
  rw [leaf_unique he' hm] at hbp
  simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
  rcases hbp with rfl | rfl
  · rw [hs] at hk
    refine ⟨_, hk, .inl ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := B; simp only at hl h2 ⊢; rw [hl, h2]
  · rw [ht] at hk
    obtain ⟨kd, hkd, he2⟩ := List.mem_map.mp hk
    simp only [Prod.mk.injEq] at he2
    refine ⟨kd, hkd, .inr ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := B; simp only at hl h2 he2 ⊢; rw [hl, ← h2, ← he2.1, ← he2.2]

omit hls in
theorem table_occ_src {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    OccAtO Cat ws c o Q ⟨o', 0, kd.1, kd.2⟩ :=
  ⟨_, hm, rfl, (0, s), by simp [leafPorts], rfl, by rw [hs]; exact hk⟩

omit hls in
theorem table_occ_tgt {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    OccAtO Cat ws c o Q ⟨o', (portWordAt (Cat.plusProgram ws) s).length, kd.1 + 1, kd.2⟩ :=
  ⟨_, hm, rfl, ((portWordAt (Cat.plusProgram ws) s).length, t), by simp [leafPorts], rfl,
    by rw [ht]; exact List.mem_map.mpr ⟨kd, hk, rfl⟩⟩

/-- **The passed string at the source of the crossing is a tied segment.** -/
theorem segTie_table_src :
    SegTie Cat ws c o Q (lts o' (Cat.plen ws w)) w (fun kd => ⟨o', 0, kd.1, kd.2⟩) := by
  refine ⟨length_lts _ _, fun kd hk => ⟨table_occ_src hm hs ht hk, fun p hp => ?_⟩,
    fun B p m x hB hp hBx hmx => ?_⟩
  · have hle := occ_le Cat ws hk
    have hlt := runOccPos_lt Cat ws Q hk hp
    rw [lts_getElem?, if_pos hlt]
    simp only [blockLetter, PlusCatalogue.occPos, PlusCatalogue.qLen] at hp ⊢
    congr 2; split <;> omega
  · rw [lts_getElem?] at hmx
    split at hmx
    · next hmw =>
      have hx : x = (o', m) := (Option.some.inj hmx).symm
      have hl : B.leaf = o' := by
        have := congrArg Prod.fst (hBx.trans hx); simpa [blockLetter] using this
      obtain ⟨kd, hk, hB' | hB'⟩ := table_occ hm hs ht hls hB hl
      · refine ⟨kd, hk, hB', ?_⟩
        rw [hB'] at hBx
        have := hBx.trans hx
        simp only [blockLetter, Prod.mk.injEq, PlusCatalogue.occPos, PlusCatalogue.qLen] at this hp ⊢
        cases hr : kd.2 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
      · exfalso
        rw [hB'] at hBx
        have := hBx.trans hx
        simp only [blockLetter, Prod.mk.injEq] at this
        split at this <;> omega
    · simp at hmx

/-- **The passed string at the target of the crossing, after the passing letter, is a tied segment.** -/
theorem segTie_table_tgt :
    SegTie Cat ws c o Q ((List.range (Cat.plen ws w)).map fun i => (o', (portWordAt (Cat.plusProgram ws) s).length + 1 + i))
      w (fun kd => ⟨o', (portWordAt (Cat.plusProgram ws) s).length, kd.1 + 1, kd.2⟩) := by
  refine ⟨by simp, fun kd hk => ⟨table_occ_tgt hm hs ht hk, fun p hp => ?_⟩,
    fun B p m x hB hp hBx hmx => ?_⟩
  · have hle := occ_le Cat ws hk
    have hlt := runOccPos_lt Cat ws Q hk hp
    rw [List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, blockLetter, PlusCatalogue.occPos, PlusCatalogue.qLen] at hp ⊢
    congr 2; split <;> omega
  · rw [List.getElem?_map] at hmx
    by_cases hmw : m < Cat.plen ws w
    · rw [List.getElem?_range hmw, Option.map_some] at hmx
      have hx : x = (o', (portWordAt (Cat.plusProgram ws) s).length + 1 + m) := (Option.some.inj hmx).symm
      have hl : B.leaf = o' := by
        have := congrArg Prod.fst (hBx.trans hx); simpa [blockLetter] using this
      obtain ⟨kd, hk, hB' | hB'⟩ := table_occ hm hs ht hls hB hl
      · exfalso
        have hle := occ_le Cat ws hk
        rw [hB'] at hBx
        have := hBx.trans hx
        simp only [blockLetter, Prod.mk.injEq, PlusCatalogue.qLen] at this hp hle
        split at this <;> omega
      · refine ⟨kd, hk, hB', ?_⟩
        rw [hB'] at hBx
        have := hBx.trans hx
        simp only [blockLetter, Prod.mk.injEq, PlusCatalogue.occPos, PlusCatalogue.qLen] at this hp ⊢
        cases hr : kd.2 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
    · rw [List.getElem?_eq_none (by simp; omega)] at hmx; simp at hmx

/-- **The passing letter carries no occurrence**, at the source and at the target. -/
theorem table_blockless :
    Blockless Cat ws c o Q (o', Cat.plen ws w) ∧
      Blockless Cat ws c o Q (o', (portWordAt (Cat.plusProgram ws) s).length) := by
  constructor <;> intro B p hB hp hBx <;>
  · have hl : B.leaf = o' := by have := congrArg Prod.fst hBx; simpa [blockLetter] using this
    obtain ⟨kd, hk, hB' | hB'⟩ := table_occ hm hs ht hls hB hl <;>
    · have hle := occ_le Cat ws hk
      rw [hB'] at hBx
      simp only [blockLetter, Prod.mk.injEq, PlusCatalogue.qLen] at hBx hp hle
      split at hBx <;> omega

end TableSegs

/-! ## The crossing of a colour letter with a port -/

/-- The occurrences of a node of the flattened prefix in the node of a port are those of the port. -/
theorem subOcc_portNode {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) {Q : ℕ} (hQ : Q < Cat.n0 ws) (f : ℕ)
    (hf : Cat.portNode ws w.1 w.2 + 1 ≤ f) :
    subOcc (Cat.plusProgram ws) Q f (Cat.portNode ws w.1 w.2) = portOccs (Cat.plusProgram ws) Q w := by
  obtain ⟨q, b⟩ := w
  simp only at hw hf ⊢
  have hn01 := Cat.n0_lt_n1' ws
  cases b with
  | false =>
    simp only [PlusCatalogue.portNode, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id']
    exact subOcc_fuel _ Q q f (q + 1) hf (by omega)
  | true =>
    simp only [PlusCatalogue.portNode, ↓reduceIte] at hf ⊢
    have hD : Cat.dualAddr ws q = Cat.n1 ws + q := rfl
    rw [subOcc_fuel _ Q _ f (Cat.dualAddr ws q + 1) hf (by omega), subOcc]
    simp only [Cat.getD_dualAddr ws q hw, show Cat.dualAddr ws q ≠ Q by omega, ↓reduceIte, List.nil_append,
      show q < Cat.dualAddr ws q by omega]
    simp only [portOccs, ↓reduceIte]
    rw [subOcc_fuel _ Q q (Cat.dualAddr ws q) (q + 1) (by omega) (by omega)]

/-- **The occurrences at the crossing of a colour letter with a port** `w`: those of the port, from the first letter
of the source and from the second letter of the target. -/
theorem crossP_occs {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) {Q : ℕ} (hQ : Q < Cat.n0 ws) (sc cc : Bool) :
    portOccs (Cat.plusProgram ws) Q (Cat.catAddr ws w.1 w.2 sc cc true, false) = portOccs (Cat.plusProgram ws) Q w ∧
    portOccs (Cat.plusProgram ws) Q (Cat.catAddr ws w.1 w.2 sc cc false, false) =
      (portOccs (Cat.plusProgram ws) Q w).map (fun kd => (kd.1 + 1, kd.2)) ∧
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc true, false)).length = Cat.plen ws w + 1 ∧
    CrossShape (Cat.plusProgram ws) Q (Cat.catAddr ws w.1 w.2 sc cc true, false)
      (Cat.catAddr ws w.1 w.2 sc cc false, false) := by
  have hG : Cat.GoodTable ws (Cat.catAddr ws w.1 w.2 sc cc true, false) (Cat.catAddr ws w.1 w.2 sc cc false, false) :=
    ⟨rfl, rfl, w.1, hw, w.2, .inl ⟨sc, cc, rfl, rfl⟩⟩
  have hsh := goodTable_shape hG hQ
  have hn01 := Cat.n0_lt_n1' ws
  have hge : ∀ af, 2 * Cat.n1 ws ≤ Cat.catAddr ws w.1 w.2 sc cc af := fun af => by
    simp only [PlusCatalogue.catAddr]; omega
  have hc := Cat.colourLetter_mem sc cc
  have hpn := Cat.portNode_lt ws w.1 hw w.2
  have hla := Cat.leafAddr_lt ws _ hc
  have hlg := leaf_gt_n0 (Cat := Cat) (ws := ws) (Cat.colourLetter sc cc)
  have hlet : ∃ x y, (Cat.plusProgram ws).getD (Cat.leafAddr ws (Cat.colourLetter sc cc)) .empty = .letter x y :=
    ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ hc)⟩
  have h1 : (Cat.plusProgram ws).getD (Cat.catAddr ws w.1 w.2 sc cc true) .empty =
      .cat (Cat.portNode ws w.1 w.2) (Cat.leafAddr ws (Cat.colourLetter sc cc)) :=
    getD_of_getElem? (by rw [Cat.getElem?_catAddr ws w.1 hw]; rfl)
  have h2 : (Cat.plusProgram ws).getD (Cat.catAddr ws w.1 w.2 sc cc false) .empty =
      .cat (Cat.leafAddr ws (Cat.colourLetter sc cc)) (Cat.portNode ws w.1 w.2) :=
    getD_of_getElem? (by rw [Cat.getElem?_catAddr ws w.1 hw]; rfl)
  have ht1 := hge true
  have ht2 := hge false
  refine ⟨?_, ?_, ?_, hsh⟩
  · simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id']
    rw [subOcc]
    simp only [h1, show Cat.catAddr ws w.1 w.2 sc cc true ≠ Q by omega, ↓reduceIte, List.nil_append,
      show Cat.portNode ws w.1 w.2 < Cat.catAddr ws w.1 w.2 sc cc true by omega,
      show Cat.leafAddr ws (Cat.colourLetter sc cc) < Cat.catAddr ws w.1 w.2 sc cc true by omega,
      subOcc_of_letter (X := Q) hlet (by omega), List.map_nil, List.append_nil]
    exact subOcc_portNode hw hQ _ (by omega)
  · simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id']
    rw [subOcc]
    simp only [h2, show Cat.catAddr ws w.1 w.2 sc cc false ≠ Q by omega, ↓reduceIte, List.nil_append,
      show Cat.portNode ws w.1 w.2 < Cat.catAddr ws w.1 w.2 sc cc false by omega,
      show Cat.leafAddr ws (Cat.colourLetter sc cc) < Cat.catAddr ws w.1 w.2 sc cc false by omega,
      subOcc_of_letter (X := Q) hlet (by omega), length_word_of_letter hlet]
    rw [subOcc_portNode hw hQ _ (by omega)]
    rfl
  · simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws w.1 hw, List.length_append,
      List.length_singleton, PlusCatalogue.plen]
    rw [PlusCatalogue.word_portNode Cat ws w.1 hw w.2]
    rfl

end SymPlGH.Paper.Section14Record
