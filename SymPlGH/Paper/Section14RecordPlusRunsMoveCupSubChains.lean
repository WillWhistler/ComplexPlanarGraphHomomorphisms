module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubBlocks

/-!
# The chains of a subdivision by cups and a crossing (Lemma 14.8, Lemma 14.40, (R3))

For a subdivision by cups and a crossing (`Record.CupSub`) with its chain data (`Record.CupChain`), the new diagram
has its chains (`Record.CupChain.chains`). For an old node, every occurrence of the new diagram is chained to an old
occurrence (`Record.CupChain.block_back`): an occurrence of the new content of `fa` is chained to one of the old content
or to one at the target, which stands at a side of the reading, at the far side of `K₀` (when the old letters there
were moved) or at an old occurrence; an occurrence at `K₀` is chained through the cups to a moved side or to an old
occurrence at the moved letters. Every step of a chain of the old diagram goes into a chain of the new one
(`Record.CupChain.step_fwd`): a step of the old content of `fa` to a side of its reading stands at one place of the
target (`TgtCover`, the reading keyed), which the cups carry to the new target; a step to a moved side goes through
the far side of `K₀` and the cups. A new node occurs at the crossing `K₀` once, and every one of its occurrences is
chained there (`Record.CupChain.new_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Lists and expressions -/

theorem occAtO_chainE_lift {ws : WordProgram} {Q : ℕ} {B : OccBlock} :
    ∀ (ss : List PlusCatalogue.CupData) (x : CExpr P.R.signature), OccAtO Cat ws x 0 Q B →
      OccAtO Cat ws (Cat.chainE ws x ss) 0 Q B
  | [], _, h => h
  | _ :: ss, _, h => occAtO_chainE_lift ss _ h.comp_left

theorem chainStep_compLeft {ws : WordProgram} {x g : CExpr P.R.signature} {Q : ℕ} {B B' : OccBlock}
    (h : ChainStep (Cat.plusProgram ws) x Q B B') : ChainStep (Cat.plusProgram ws) (.comp x g) Q B B' := by
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, hk⟩
  · exact .inl ⟨l, s, t, by simp only [leavesFrom, List.mem_append]; exact .inl hl, h1, h2, h3, h4⟩
  · exact .inr ⟨T, Sr, by simp only [compPairs, Nat.zero_add, List.mem_cons, List.mem_append]; exact .inr (.inl hT), hk⟩

theorem chainStep_chainE_lift {ws : WordProgram} {Q : ℕ} {B B' : OccBlock} :
    ∀ (ss : List PlusCatalogue.CupData) (x : CExpr P.R.signature), ChainStep (Cat.plusProgram ws) x Q B B' →
      ChainStep (Cat.plusProgram ws) (Cat.chainE ws x ss) Q B B'
  | [], _, h => h
  | _ :: ss, _, h => chainStep_chainE_lift ss _ (chainStep_compLeft h)

/-- A port of the duals of the ports `l` is the dual of a port of `l`. -/
theorem dualPorts_split {l L₃ a : List (ℕ × Bool)} {w : ℕ × Bool} (h : dualPorts l = L₃ ++ w :: a) :
    ∃ L₀ w₀ R₀, l = L₀ ++ w₀ :: R₀ ∧ w = dualP w₀ ∧ L₃ = dualPorts R₀ := by
  unfold dualPorts at h
  rw [List.map_reverse, List.reverse_eq_iff, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at h
  obtain ⟨l₁, l₂, rfl, -, h₂⟩ := List.map_eq_append_iff.mp h
  obtain ⟨w₀, R₀, rfl, hw, hR⟩ := List.map_eq_cons_iff.mp h₂
  refine ⟨l₁, w₀, R₀, rfl, by rw [← hw]; rfl, ?_⟩
  unfold dualPorts
  rw [List.map_reverse, hR, List.reverse_reverse]

theorem adjPlaces_occPos {ws : WordProgram} {Q : ℕ} (a : ℕ) (kd : ℕ × Bool) :
    AdjPlaces (Cat.qLen ws Q) fun p => a + Cat.occPos ws Q kd p := by
  intro p hp
  dsimp only
  unfold PlusCatalogue.occPos
  split <;> omega

section Hyp

variable {r r' : Record} {fa fW u L K₀ Y A : ℕ} {tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)} {CF : List (ℕ × ℕ)}
  {X' : CExpr P.R.signature} {W₁ Wc W₂ : List (ℕ × Bool)} {delay : ℕ → ℕ}
  (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A tr CF)
  (C : Record.CupChain Cat K r r' fa fW u L K₀ Y A X' W₁ Wc W₂ delay)
include H

/-- A join of two sides of the old diagram is one of the new diagram. -/
theorem Record.CupSub.joinSS {κ c k κ' c' k' : ℕ} (h : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) :
    Record.WJoin Cat K r' (.side κ c k) (.side κ' c' k') := by
  obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := h
  · refine ⟨rfl, .inl ⟨p, (H.cross κ p).mpr (.inl hp), rfl, rfl, ?_, ?_⟩⟩
    · rw [H.itemLenC κ p hp]; exact hk
    · rw [H.itemLenC κ p hp]
  · refine ⟨rfl, .inr ⟨p, d, (H.reads κ p d).mpr hp, rfl, rfl, ?_⟩⟩
    rw [(H.itemLenR κ p d hp).2]; exact hpr

theorem Record.CupSub.slotW_old (hW : fW ≠ fa) {j : ℕ} (h : ¬ (u ≤ j ∧ j < u + L)) :
    (Record.readingSlots Cat r' fW)[j]? = (Record.readingSlots Cat r fW)[j]? := by
  have hl := H.uL
  rw [H.slotsW hW, replL_getElem? (by simpa using hl)]
  split_ifs with h1 h2
  · rfl
  · exfalso; rw [length_farSlots] at h2; exact h ⟨by omega, h2⟩
  · rfl

/-- **An occurrence at the crossing `K₀`** reads the string `Y` at its far or its near side. -/
theorem Record.CupSub.side_K0 {q c off : ℕ} {rev : Bool}
    (h : Record.WBlockAt Cat K r' q (.side K₀ c off rev)) :
    (K₀, Y) ∈ Record.crossingItems r' ∧ c < 2 ∧
      (off, rev) ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q)
        (Cat.flatAddr r'.program Y, Record.sideDual r' K₀ c) := by
  obtain ⟨h1, p', h2, hkd⟩ := h
  have hnr : ∀ p'' d, (K₀, p'', d) ∉ Record.readoutItems r' := fun p'' d h => H.freshR p'' d ((H.reads _ _ _).mp h)
  have hc2 : c < 2 := by
    rcases h1 with ⟨-, -, hc⟩ | ⟨p'', d, hd, -⟩
    · exact hc
    · exact absurd hd (hnr p'' d)
  rcases h2 with h2 | ⟨d, hd⟩
  · rcases (H.cross K₀ p').mp h2 with h0 | ⟨-, rfl, hmem⟩
    · exact absurd h0 (H.freshC p')
    · exact ⟨hmem, hc2, hkd⟩
  · exact absurd hd (hnr p' d)

include C

/-- **The two sides of `K₀` at one occurrence in `Y`.** -/
theorem Record.CupChain.near_far {q : ℕ} (hq : q < r'.program.length) (hmem : (K₀, Y) ∈ Record.crossingItems r')
    {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Cat.flatAddr r'.program Y, false)) :
    Record.WBlockAt Cat K r' q (.side K₀ 1 kd.1 kd.2) ∧
      Record.WBlockAt Cat K r' q (.side K₀ 0 (L - kd.1 - Record.itemLen Cat r' q) (!kd.2)) ∧
      Record.WStep Cat K r' q (.side K₀ 0 (L - kd.1 - Record.itemLen Cat r' q) (!kd.2)) (.side K₀ 1 kd.1 kd.2) := by
  have hlenY := H.lenY hmem
  have hplY : Cat.plen r'.program (Cat.flatAddr r'.program Y, false) = L := by
    rw [plen_eq]; exact (itemLen_eq_qLen (Cat := Cat) C.hY).symm.trans hlenY
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r' q := (itemLen_eq_qLen hq).symm
  have hle := occ_le Cat r'.program hk
  rw [hplY, hnQ] at hle
  have hYn := portOccs_dualP Cat r'.program hk
  rw [hplY, hnQ] at hYn
  refine ⟨⟨.inl ⟨Y, hmem, by decide⟩, Y, .inl hmem, by rw [C.dualFar]; exact hk⟩,
    ⟨.inl ⟨Y, hmem, by decide⟩, Y, .inl hmem, by rw [C.dualNear]; exact hYn⟩, fun p hp => ?_⟩
  refine ⟨rfl, .inl ⟨Y, hmem, rfl, rfl, ?_, ?_⟩⟩ <;>
  · rw [hlenY]
    cases hb : kd.2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- **An occurrence at the near side of `K₀` is joined to the one at the far side.** -/
theorem Record.CupChain.near_to_far {q off : ℕ} {rev : Bool} (hq : q < r'.program.length)
    (h : Record.WBlockAt Cat K r' q (.side K₀ 0 off rev)) :
    ∃ kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Cat.flatAddr r'.program Y, false),
      Record.WBlockAt Cat K r' q (.side K₀ 1 kd.1 kd.2) ∧
      Record.WChainLinked Cat K r' q (.side K₀ 0 off rev) (.side K₀ 1 kd.1 kd.2) := by
  obtain ⟨hmem, -, hk⟩ := H.side_K0 h
  rw [C.dualNear] at hk
  have hlenY := H.lenY hmem
  have hplY : Cat.plen r'.program (Cat.flatAddr r'.program Y, true) = L := by
    rw [plen_eq]; exact (itemLen_eq_qLen (Cat := Cat) C.hY).symm.trans hlenY
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r' q := (itemLen_eq_qLen hq).symm
  have hle := occ_le Cat r'.program hk
  rw [hplY, hnQ] at hle
  have hk' := portOccs_dualP Cat r'.program hk
  rw [hplY, hnQ] at hk'
  obtain ⟨hF, hN, hs⟩ := C.near_far H hq hmem hk'
  have e : (L - (L - off - Record.itemLen Cat r' q) - Record.itemLen Cat r' q, !!rev) = (off, rev) := by
    rw [Bool.not_not]; congr 1; omega
  rw [Prod.mk.injEq] at e
  rw [e.1, e.2] at hN hs
  exact ⟨_, hk', hF, Relation.EqvGen.rel _ _ ⟨hN, hF, hs⟩⟩

omit H in
/-- **An occurrence at the old target of `fa` stands at the new target**, chained to it, at the same place before the
cups and moved by the cups after them. -/
theorem Record.CupChain.old_tgt {q : ℕ} {B : OccBlock} {L₁ : List (ℕ × Bool)} {w : ℕ × Bool} {R₁ : List (ℕ × Bool)}
    {kd : ℕ × Bool}
    (ht : TgtBlockAt (Cat := Cat) (ws := r'.program) X' (W₁ ++ W₂) (Cat.flatAddr r'.program q) B L₁ w R₁ kd) :
    ∃ TB L' R', TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length))
        (seqPorts W₁ Wc W₂ Wc.length) (Cat.flatAddr r'.program q) TB L' w R' kd ∧
      ChainO Cat r'.program (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)) 0 (Cat.flatAddr r'.program q) B TB ∧
      (((∃ a, W₁ = L₁ ++ w :: a) ∧ L' = L₁) ∨ ∃ L₂, L₁ = W₁ ++ L₂ ∧ L' = W₁ ++ Wc ++ dualPorts Wc ++ L₂) := by
  have ht₀ : TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ 0))
      (seqPorts W₁ Wc W₂ 0) (Cat.flatAddr r'.program q) B L₁ w R₁ kd := by
    rw [seqPorts_zero]; exact ht
  obtain ⟨TB, L', R', ht', hch, hA, hB⟩ := tgtBlock_cupSeq ht₀ Wc.length (Nat.zero_le _) le_rfl
  refine ⟨TB, L', R', ht', hch, ?_⟩
  obtain ⟨hW, -⟩ := ht
  rcases List.append_eq_append_iff.mp hW with ⟨a', hL, -⟩ | ⟨c', hW₁, -⟩
  · refine .inr ⟨a', hL, ?_⟩
    rw [hB a' (by simp [hL])]; simp
  · cases c' with
    | nil =>
      simp only [List.append_nil] at hW₁
      refine .inr ⟨[], by simp [hW₁], ?_⟩
      rw [hB [] (by simp [hW₁])]; simp
    | cons c c'' =>
      have hc : c = w := by
        have := hW; rw [hW₁] at this; simp at this; exact this.1
      subst hc
      exact .inl ⟨⟨c'', hW₁⟩, hA c'' (by simp [hW₁])⟩

/-! ## Through the cups to the moved sides -/

/-- **The first half of a cup at the target of `fa` stands at the moved side read there.** -/
theorem Record.CupChain.cupC_step {q : ℕ} (hq : q < r.program.length) {TB : OccBlock} {L₀ : List (ℕ × Bool)}
    {w : ℕ × Bool} {R₁ : List (ℕ × Bool)} {kd' : ℕ × Bool}
    (t : TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length))
      (seqPorts W₁ Wc W₂ Wc.length) (Cat.flatAddr r'.program q) TB (W₁ ++ L₀) w R₁ kd')
    {κ c : ℕ} {sd : ℕ × Bool}
    (hS : ∀ p < Record.itemLen Cat r q, (Record.movedS Cat r fW u L)[Cat.pLen r'.program L₀ +
      Cat.occPos r'.program (Cat.flatAddr r'.program q) kd' p]? = some (κ, c, occPos (Record.itemLen Cat r q) sd p)) :
    Record.WStep Cat K r' q (.content fa TB) (.side κ c sd.1 sd.2) := by
  refine wStep_content_side H.hfa' fun p hp => ?_
  rw [C.itemLen q hq] at hp ⊢
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r q := by
    rw [← C.itemLen q hq, itemLen_eq_qLen (by have := C.lenLe; omega)]
  obtain ⟨b, hb⟩ := C.tgt_fa (t.2.2.2 p (by rw [hnQ]; exact hp))
  have hm := hS p hp
  have hmL : Cat.pLen r'.program L₀ + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd' p < L := by
    have := (List.getElem?_eq_some_iff.mp hm).1
    unfold Record.movedS at this; simp at this; omega
  refine ⟨_, b, hb, ?_⟩
  rw [pLen_append, C.lenW₁, Nat.add_assoc, H.slot_C hmL, hm]

theorem Record.CupChain.key_ne {q : ℕ} {m : ℕ} {κ c k : ℕ}
    (hm : (Record.movedS Cat r fW u L)[m]? = some (κ, c, k)) : κ ≠ K₀ := by
  have hmem := List.mem_of_getElem? hm
  unfold Record.movedS at hmem
  exact H.freshS fW H.hfW _ (List.mem_of_mem_drop (List.mem_of_mem_take hmem))

/-- **A moved side is chained to the far side of `K₀` at the moved letters.** -/
theorem Record.CupChain.moved_route {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q)
    {κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat r q κ c sd) {m : ℕ → ℕ}
    (hm : ∀ p < Record.itemLen Cat r q, (Record.movedS Cat r fW u L)[m p]? =
      some (κ, c, occPos (Record.itemLen Cat r q) sd p)) :
    ∃ off rev, Record.WBlockAt Cat K r' q (.side K₀ 1 off rev) ∧
      (∀ p < Record.itemLen Cat r q, occPos (Record.itemLen Cat r q) (off, rev) p = m p) ∧
      Record.WChainLinked Cat K r' q (.side K₀ 1 off rev) (.side κ c sd.1 sd.2) := by
  obtain ⟨L₀, w, R₀, kd', hWc, hk, hpm⟩ := C.movedCup q hq hpos κ c sd m hs hm
  have hq' : q < r'.program.length := by have := C.lenLe; omega
  have hpos' : 0 < Record.itemLen Cat r' q := by rw [C.itemLen q hq]; exact hpos
  obtain ⟨TB₁, R₁, t₁, hF, hFT, -⟩ := C.far_hub H hq' hWc hk hpos'
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r q := by
    rw [← C.itemLen q hq, itemLen_eq_qLen hq']
  have hκ : κ ≠ K₀ := C.key_ne H (q := q) (hm 0 hpos)
  have hS : Record.WBlockAt Cat K r' q (.side κ c sd.1 sd.2) := (C.sideB q hq κ c sd hκ).mpr hs
  refine ⟨_, _, hF, fun p hp => ?_, ?_⟩
  · rw [← hpm p hp]; unfold occPos PlusCatalogue.occPos; rw [hnQ]; split <;> omega
  · refine Relation.EqvGen.trans _ _ _ hFT (Relation.EqvGen.rel _ _ ⟨C.occ_fa H t₁.2.2.1, hS, ?_⟩)
    exact C.cupC_step H hq t₁ fun p hp => by rw [hpm p hp]; exact hm p hp

/-- **An occurrence at the far side of `K₀` is chained to an old occurrence.** -/
theorem Record.CupChain.far_back {q : ℕ} (hq : q < r.program.length) (hO : q + delay q < r.program.length)
    (hpos : 0 < Record.itemLen Cat r q)
    {off : ℕ} {rev : Bool} (hF : Record.WBlockAt Cat K r' q (.side K₀ 1 off rev)) :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K r' q (.side K₀ 1 off rev) B₀ := by
  have hq' : q < r'.program.length := by have := C.lenLe; omega
  have hpos' : 0 < Record.itemLen Cat r' q := by rw [C.itemLen q hq]; exact hpos
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r q := by
    rw [← C.itemLen q hq, itemLen_eq_qLen hq']
  obtain ⟨hmem, -, hk⟩ := H.side_K0 hF
  rw [C.dualFar] at hk
  obtain ⟨L₀, w, R₀, kd', hWc, hk', heq⟩ := C.ycatR q hO _ hk
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨TB₁, R₁, t₁, -, hFT, -⟩ := C.far_hub H hq' hWc hk' hpos'
  set m : ℕ → ℕ := fun p => Cat.pLen r'.program L₀ + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd' p
  rcases C.coverC q hO hpos L₀ w R₀ hWc kd' hk' with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
  · have hκ : κ ≠ K₀ := C.key_ne H (q := q) (hS 0 hpos)
    refine ⟨.side κ c sd.1 sd.2, hs, Relation.EqvGen.trans _ _ _ hFT
      (Relation.EqvGen.rel _ _ ⟨C.occ_fa H t₁.2.2.1, (C.sideB q hq κ c sd hκ).mpr hs, C.cupC_step H hq t₁ hS⟩)⟩
  · -- an old occurrence at the moved letters of `fW`
    have hmL : ∀ p < Record.itemLen Cat r q, m p < L := fun p hp => by
      have := (List.getElem?_eq_some_iff.mp (hT p hp)).1
      rw [H.length_movedT] at this; exact this
    have hlet : ∀ p < Record.itemLen Cat r q, f = fW ∧
        (Record.tgtF Cat K r fW).getD (u + m p) (0, 0) =
          blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X p := fun p hp => by
      have h := hT p hp
      rw [H.movedT_getElem? (hmL p hp)] at h
      simp only [Record.wLetter, Option.some.injEq, WPos.content.injEq] at h
      exact ⟨h.1.symm, h.2⟩
    obtain ⟨hf, -⟩ := hlet 0 hpos
    subst hf
    refine ⟨.content f X, hX, ?_⟩
    have hTW : ∀ p < Record.itemLen Cat r q, (Record.tgtF Cat K r f)[u + m p]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X p) := fun p hp => by
      have hl := H.uL
      have hj : u + m p < (Record.tgtF Cat K r f).length := by rw [H.lenTgtF H.hfW]; have := hmL p hp; omega
      rw [List.getElem?_eq_getElem hj, ← (hlet p hp).2, List.getD_eq_getElem _ _ hj]
    have hmF : ∀ p < Record.itemLen Cat r q,
        occPos (Record.itemLen Cat r' q) (Cat.pLen r'.program L₀ + kd'.1, kd'.2) p = m p := fun p hp => by
      simp only [m]; unfold occPos PlusCatalogue.occPos; rw [hnQ, C.itemLen q hq]; split <;> omega
    by_cases hW : f = fa
    · -- the moved letters are read in `fa`: through the target of the cups
      subst hW
      have hap := H.apart rfl
      have hadj : AdjPlaces (Cat.qLen r'.program (Cat.flatAddr r'.program q)) (fun p => u + m p) := by
        have := adjPlaces_occPos (Cat := Cat) (ws := r'.program) (Q := Cat.flatAddr r'.program q)
          (u + Cat.pLen r'.program L₀) kd'
        simpa [m, Nat.add_assoc] using this
      obtain ⟨L₁, w₁, R₁', kd₁, ht₁, hpos₁⟩ := C.tgtCov q hq X ((C.blockA q hq X).mpr hX.2) (by rw [hnQ]; exact hpos)
        (fun p => u + m p) hadj
        (fun p hp => by rw [C.tgtX, C.letterEq q hq]; exact hTW p (by rw [← hnQ]; exact hp))
      obtain ⟨TB, L', R', t, hch, hcase⟩ := C.old_tgt ht₁
      have hTB : Record.WBlockAt Cat K r' q (.content f TB) := C.occ_fa H t.2.2.1
      have hstep : Record.WStep Cat K r' q (.content f TB) (.side K₀ 1 (Cat.pLen r'.program L₀ + kd'.1) kd'.2) := by
        refine wStep_content_side H.hfa' fun p hp => ?_
        have hp' : p < Record.itemLen Cat r q := by rw [← C.itemLen q hq]; exact hp
        have hpQ : p < Cat.qLen r'.program (Cat.flatAddr r'.program q) := by rw [hnQ]; exact hp'
        obtain ⟨b, hb⟩ := C.tgt_fa (t.2.2.2 p hpQ)
        refine ⟨_, b, hb, ?_⟩
        have hpj := hpos₁ p hpQ
        have hml := hmL p hp'
        rw [hmF p hp']
        rcases hcase with ⟨⟨a, ha⟩, rfl⟩ | ⟨L₂, hL₂, rfl⟩
        · have hlt : u + m p < A := by
            have h1 := runOccPos_lt Cat r'.program _ ht₁.2.1 hpQ
            rw [← C.lenW₁, ha, pLen_append, pLen_cons]; omega
          rw [hpj, H.slot_lo hlt, H.base_far rfl (by omega) (by omega), Nat.add_sub_cancel_left]
        · have hge : A ≤ u + m p := by rw [← hpj, hL₂, pLen_append, C.lenW₁]; omega
          have e : Cat.pLen r'.program (W₁ ++ Wc ++ dualPorts Wc ++ L₂) +
              Cat.occPos r'.program (Cat.flatAddr r'.program q) kd₁ p = u + m p + (L + L) := by
            rw [← hpj, hL₂, pLen_append, pLen_append, pLen_append, pLen_append, pLen_dualPorts, C.lenWc]; omega
          rw [e, H.slot_hi hge, H.base_far rfl (by omega) (by omega), Nat.add_sub_cancel_left]
      refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hTB, hF, hstep⟩)) ?_
      exact C.chain_fa H (Relation.EqvGen.symm _ _ hch)
    · -- the moved letters are read in `fW`, at the far side of `K₀`
      have hf' : f < r'.faces.length := by rw [H.len]; exact H.hfW
      have hX' : Record.WBlockAt Cat K r' q (.content f X) := ⟨hf', (C.blockO f H.hfW hW q hq X).mpr hX.2⟩
      have hstep : Record.WStep Cat K r' q (.content f X) (.side K₀ 1 (Cat.pLen r'.program L₀ + kd'.1) kd'.2) := by
        refine wStep_content_side hf' fun p hp => ?_
        have hp' : p < Record.itemLen Cat r q := by rw [← C.itemLen q hq]; exact hp
        obtain ⟨b, hb⟩ := runTgt_of_tgtL (hTW p hp')
        refine ⟨u + m p, b, ?_, ?_⟩
        · rw [H.tgtO f H.hfW hW, C.letterEq q hq]; exact hb
        · rw [hmF p hp', H.slotW_far hW (hmL p hp')]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hX', hF, hstep⟩)

/-! ## The new target of `fa` against its reading -/

/-- **An occurrence at the new target of `fa` where an old side is read** is chained to that side: directly, or, when
the old letters there were moved, through the far side of `K₀`. -/
theorem Record.CupChain.tgtSide {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q)
    {TB : OccBlock} (hTB : Record.WBlockAt Cat K r' q (.content fa TB)) {J jo : ℕ → ℕ}
    (hlet : ∀ p < Record.itemLen Cat r q, ∃ b, (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[J p]? =
      some (blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) TB p, b))
    (hslot : ∀ p < Record.itemLen Cat r q,
      (Record.readingSlots Cat r' fa)[J p]? = (Record.baseSlots Cat r fa fW u L K₀)[jo p]?)
    {κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat r q κ c sd)
    (hS : ∀ p < Record.itemLen Cat r q,
      (Record.readingSlots Cat r fa)[jo p]? = some (κ, c, occPos (Record.itemLen Cat r q) sd p)) :
    Record.WChainLinked Cat K r' q (.content fa TB) (.side κ c sd.1 sd.2) := by
  have hκ : κ ≠ K₀ := H.freshS fa H.hfa _ (List.mem_of_getElem? (hS 0 hpos))
  have hS' : Record.WBlockAt Cat K r' q (.side κ c sd.1 sd.2) := (C.sideB q hq κ c sd hκ).mpr hs
  have hlen := C.itemLen q hq
  by_cases hmv : fa = fW ∧ u ≤ jo 0 ∧ jo 0 < u + L
  · obtain ⟨hW, h1, h2⟩ := hmv
    have hall : ∀ p < Record.itemLen Cat r q, u ≤ jo p ∧ jo p < u + L := fun p hp => by
      have a := hS 0 hpos; have b := hS p hp
      rw [hW] at a b
      exact C.movedWhole _ _ _ _ _ _ a b h1 h2
    obtain ⟨off, rev, hF, hmF, hFS⟩ := C.moved_route H hq hpos hs (m := fun p => jo p - u) fun p hp => by
      have := hall p hp
      rw [Record.CupSub.movedS_getElem? (by omega), show u + (jo p - u) = jo p by omega, ← hW]
      exact hS p hp
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hTB, hF, ?_⟩) hFS
    refine wStep_content_side H.hfa' fun p hp => ?_
    rw [hlen] at hp ⊢
    obtain ⟨b, hb⟩ := hlet p hp
    refine ⟨J p, b, hb, ?_⟩
    have := hall p hp
    rw [hslot p hp, H.base_far hW this.1 this.2, hmF p hp]
  · refine Relation.EqvGen.rel _ _ ⟨hTB, hS', wStep_content_side H.hfa' fun p hp => ?_⟩
    rw [hlen] at hp ⊢
    obtain ⟨b, hb⟩ := hlet p hp
    refine ⟨J p, b, hb, ?_⟩
    have hno : ¬ (fa = fW ∧ u ≤ jo p ∧ jo p < u + L) := by
      rintro ⟨hW, h1, h2⟩
      have a := hS 0 hpos; have b := hS p hp
      rw [hW] at a b
      exact hmv ⟨hW, C.movedWhole _ _ _ _ _ _ b a h1 h2⟩
    rw [hslot p hp, H.base_old hno, hS p hp]

omit H in
theorem Record.CupChain.tgt_inj {q : ℕ} (hq : q < r'.program.length) (hpos : 0 < Record.itemLen Cat r' q)
    {TB TB' : OccBlock} {L₁ L₂ R₁ R₂ : List (ℕ × Bool)} {w₁ w₂ : ℕ × Bool} {kd₁ kd₂ : ℕ × Bool}
    (t₁ : TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length))
      (seqPorts W₁ Wc W₂ Wc.length) (Cat.flatAddr r'.program q) TB L₁ w₁ R₁ kd₁)
    (t₂ : TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length))
      (seqPorts W₁ Wc W₂ Wc.length) (Cat.flatAddr r'.program q) TB' L₂ w₂ R₂ kd₂)
    (he : Cat.pLen r'.program L₁ + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd₁ 0 =
      Cat.pLen r'.program L₂ + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd₂ 0) : TB = TB' := by
  have hQ : 0 < Cat.qLen r'.program (Cat.flatAddr r'.program q) := by rw [itemLen_eq_qLen hq] at hpos; exact hpos
  have h1 := t₁.2.2.2 0 hQ
  rw [he, t₂.2.2.2 0 hQ] at h1
  exact (blockLetter_zero_inj (ws := Cat.plusProgram r'.program) hQ t₂.2.2.1 t₁.2.2.1 (Option.some.inj h1)).symm

/-! ## Every occurrence goes back to an old one -/

omit H C in
theorem Record.CupChain.seqPorts_full : seqPorts W₁ Wc W₂ Wc.length = W₁ ++ Wc ++ dualPorts Wc ++ W₂ := by
  simp [seqPorts]

/-- **Every occurrence of an old node in the new diagram is chained to an old occurrence.** -/
theorem Record.CupChain.block_back {q : ℕ} (hq : q < r.program.length) (hO : q + delay q < r.program.length)
    (hpos : 0 < Record.itemLen Cat r q)
    {B : WBlock} (hB : Record.WBlockAt Cat K r' q B) :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K r' q B B₀ := by
  have hq' : q < r'.program.length := by have := C.lenLe; omega
  have hpos' : 0 < Record.itemLen Cat r' q := by rw [C.itemLen q hq]; exact hpos
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r q := by
    rw [← C.itemLen q hq, itemLen_eq_qLen hq']
  cases B with
  | side κ c off rev =>
    by_cases hκ : κ = K₀
    · subst hκ
      obtain ⟨-, hc, -⟩ := H.side_K0 hB
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · obtain ⟨kd, -, hF, hNF⟩ := C.near_to_far H hq' hB
        obtain ⟨B₀, h₀, hl⟩ := C.far_back H hq hO hpos hF
        exact ⟨B₀, h₀, Relation.EqvGen.trans _ _ _ hNF hl⟩
      · exact C.far_back H hq hO hpos hB
    · exact ⟨WBlock.side κ c off rev, (C.sideB q hq κ c (off, rev) hκ).mp hB, Relation.EqvGen.refl _⟩
  | content f B =>
    obtain ⟨hf, hBo⟩ := hB
    have hf₀ : f < r.faces.length := by rw [← H.len]; exact hf
    by_cases hfa : f = fa
    swap
    · exact ⟨WBlock.content f B, ⟨hf₀, (C.blockO f hf₀ hfa q hq B).mp hBo⟩, Relation.EqvGen.refl _⟩
    subst hfa
    have hocc : OccAtO Cat r'.program (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)) 0
        (Cat.flatAddr r'.program q) B := by
      have e : Record.nodeTagged Cat K r' (Record.faceContent r' f) = _ := C.tagA
      rw [e] at hBo; exact hBo
    have hQ : 0 < Cat.qLen r'.program (Cat.flatAddr r'.program q) := by rw [hnQ]; exact hpos
    rcases FreshRep.cupSeq (Ys := Wc) (P2 := W₂) hQ (FreshRep.base X' (W₁ ++ W₂) _) Wc.length le_rfl B hocc with
      ⟨B', hB', hch⟩ | ⟨L', w, R', kd, TB, t, hch⟩
    · exact ⟨WBlock.content f B', ⟨hf₀, (C.blockA q hq B').mp hB'⟩, C.chain_fa H hch⟩
    have hBT := C.chain_fa H hch
    have hTB : Record.WBlockAt Cat K r' q (.content f TB) := C.occ_fa H t.2.2.1
    have hW := t.1
    have hk := t.2.1
    have hlet' : ∀ p < Record.itemLen Cat r q, ∃ b,
        (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0)[Cat.pLen r'.program L' +
          Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p]? =
          some (blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) TB p, b) :=
      fun p hp => C.tgt_fa (t.2.2.2 p (by rw [hnQ]; exact hp))
    rw [(Record.CupChain.seqPorts_full (W₁ := W₁) (Wc := Wc) (W₂ := W₂))] at hW
    have hposw : ∀ p < Record.itemLen Cat r q, Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p <
        Cat.plen r'.program w := fun p hp => runOccPos_lt Cat r'.program _ hk (by rw [hnQ]; exact hp)
    -- an occurrence at the old ports: the old cover of `fa`
    have oldPart : ∀ (L'' a : List (ℕ × Bool)), W₁ ++ W₂ = L'' ++ w :: a →
        (∀ p < Record.itemLen Cat r q, (Record.readingSlots Cat r' f)[Cat.pLen r'.program L' +
          Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p]? = (Record.baseSlots Cat r f fW u L K₀)[
          Cat.pLen r'.program L'' + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p]?) →
        (∀ L₃, (((∃ a, W₁ = L'' ++ w :: a) ∧ L₃ = L'') ∨
          ∃ L₂, L'' = W₁ ++ L₂ ∧ L₃ = W₁ ++ Wc ++ dualPorts Wc ++ L₂) → L₃ = L') →
        ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K r' q (.content f B) B₀ := by
      intro L'' a hW'' hslot hL3
      rcases C.coverA q hq hpos L'' w a hW'' kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f', X, hX, hT⟩
      · exact ⟨WBlock.side κ c sd.1 sd.2, hs, Relation.EqvGen.trans _ _ _ hBT (C.tgtSide H hq hpos hTB hlet' hslot hs hS)⟩
      · have hXl : ∀ p < Record.itemLen Cat r q, f' = f ∧ (Record.tgtF Cat K r f)[Cat.pLen r'.program L'' +
            Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p]? =
            some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X p) := fun p hp => by
          have h := hT p hp
          rw [List.getElem?_map] at h
          simp only [Record.wLetter, Option.map_eq_some_iff, WPos.content.injEq] at h
          obtain ⟨z, hz, h1, h2⟩ := h
          exact ⟨h1.symm, by rw [hz, h2]⟩
        obtain ⟨rfl, -⟩ := hXl 0 hpos
        have ht₀ : TgtBlockAt (Cat := Cat) (ws := r'.program) X' (W₁ ++ W₂) (Cat.flatAddr r'.program q) X L'' w a kd :=
          ⟨hW'', hk, (C.blockA q hq X).mpr hX.2, fun p hp => by
            rw [C.tgtX, C.letterEq q hq]; exact (hXl p (by rw [← hnQ]; exact hp)).2⟩
        obtain ⟨TB', L₃, R₃, t', hch', hcase⟩ := C.old_tgt ht₀
        have e : TB = TB' := C.tgt_inj hq' hpos' t t' (by rw [hL3 L₃ hcase])
        subst e
        exact ⟨WBlock.content _ X, hX, Relation.EqvGen.trans _ _ _ hBT (C.chain_fa H (Relation.EqvGen.symm _ _ hch'))⟩
    have hA := C.lenW₁
    have hc := C.lenWc
    rcases four_split hW with ⟨a, ha⟩ | ⟨L₀, a, hL, ha⟩ | ⟨L₃, a, hL, ha⟩ | ⟨L₄, hL, ha⟩
    · -- an old port before the cups
      refine oldPart L' (a ++ W₂) (by rw [ha]; simp) (fun p hp => ?_) ?_
      · have hlt : Cat.pLen r'.program L' + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p < A := by
          have := hposw p hp; rw [← hA, ha, pLen_append, pLen_cons]; omega
        rw [H.slot_lo hlt]
      · rintro L₃ (⟨-, h⟩ | ⟨L₂, hL₂, -⟩)
        · exact h
        · exfalso; have h1 := congrArg List.length ha; rw [hL₂] at h1; simp at h1 <;> omega
    · -- the first half of a cup
      subst hL
      obtain ⟨TB₁, R₁, t₁, hF, hFT, -⟩ := C.far_hub H hq' ha hk hpos'
      have e : TB = TB₁ := C.tgt_inj hq' hpos' t t₁ rfl
      subst e
      obtain ⟨B₀, h₀, hl⟩ := C.far_back H hq hO hpos hF
      exact ⟨B₀, h₀, Relation.EqvGen.trans _ _ _ hBT (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hFT) hl)⟩
    · -- the second half of a cup
      subst hL
      obtain ⟨L₀, w₀, R₀, hWc, rfl, rfl⟩ := dualPorts_split ha
      have hk₀ : Cat.flipK r'.program (Cat.flatAddr r'.program q) (dualP w₀) kd ∈
          portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w₀ := by
        have := flipK_mem Cat r'.program hk; rwa [dualP_dualP] at this
      obtain ⟨TB₁, R₁, -, hF, -, TB₂, R₂, t₂, hFT⟩ := C.far_hub H hq' hWc hk₀ hpos'
      have hfl : Cat.flipK r'.program (Cat.flatAddr r'.program q) w₀
          (Cat.flipK r'.program (Cat.flatAddr r'.program q) (dualP w₀) kd) = kd := by
        have := flipK_flipK Cat r'.program hk; rwa [dualP_dualP] at this
      rw [hfl] at t₂
      have e : TB = TB₂ := C.tgt_inj hq' hpos' t t₂ rfl
      subst e
      obtain ⟨B₀, h₀, hl⟩ := C.far_back H hq hO hpos hF
      exact ⟨B₀, h₀, Relation.EqvGen.trans _ _ _ hBT (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hFT) hl)⟩
    · -- an old port after the cups
      refine oldPart (W₁ ++ L₄) R' (by rw [ha]; simp) (fun p _ => ?_) ?_
      · have e : Cat.pLen r'.program L' + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p =
            Cat.pLen r'.program (W₁ ++ L₄) + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p + (L + L) := by
          rw [hL, pLen_append, pLen_append, pLen_append, pLen_append, pLen_dualPorts, hc]; omega
        have hge : A ≤ Cat.pLen r'.program (W₁ ++ L₄) + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p := by
          rw [pLen_append, hA]; omega
        rw [e, H.slot_hi hge]
      · rintro L₃ (⟨⟨a, ha'⟩, -⟩ | ⟨L₂, hL₂, rfl⟩)
        · exfalso; have h1 := congrArg List.length ha'; simp at h1 <;> omega
        · rw [hL, List.append_cancel_left hL₂.symm]

/-! ## Every old step goes into a chain -/

/-- **An old occurrence is an occurrence of the new diagram.** -/
theorem Record.CupChain.block_fwd {q : ℕ} (hq : q < r.program.length) {B : WBlock}
    (hB : Record.WBlockAt Cat K r q B) : Record.WBlockAt Cat K r' q B := by
  cases B with
  | side κ c off rev =>
    have hκ : κ ≠ K₀ := by
      rintro rfl
      obtain ⟨-, p', h2, -⟩ := hB
      rcases h2 with h2 | ⟨d, hd⟩
      · exact H.freshC p' h2
      · exact H.freshR p' d hd
    exact (C.sideB q hq κ c (off, rev) hκ).mpr hB
  | content f B =>
    obtain ⟨hf, ho⟩ := hB
    by_cases hfa : f = fa
    · subst hfa; exact C.occ_fa H (occAtO_chainE_lift _ _ ((C.blockA q hq B).mpr ho))
    · exact ⟨by rw [H.len]; exact hf, (C.blockO f hf hfa q hq B).mpr ho⟩

/-- **A step of a chain of the old diagram goes into a chain of the new one.** -/
theorem Record.CupChain.step_fwd {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q)
    {B B' : WBlock} (hB : Record.WBlockAt Cat K r q B) (hB' : Record.WBlockAt Cat K r q B')
    (hst : Record.WStep Cat K r q B B') : Record.WChainLinked Cat K r' q B B' := by
  have hvB := C.block_fwd H hq hB
  have hvB' := C.block_fwd H hq hB'
  have hq' : q < r'.program.length := by have := C.lenLe; omega
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r q := by
    rw [← C.itemLen q hq, itemLen_eq_qLen hq']
  have hlen := C.itemLen q hq
  cases B with
  | side κ c off rev =>
    cases B' with
    | content _ _ => exact hst.elim
    | side κ' c' off' rev' =>
      refine Relation.EqvGen.rel _ _ ⟨hvB, hvB', fun p hp => ?_⟩
      rw [hlen] at hp
      have := hst p hp
      simp only [Record.wLetter, hlen] at this ⊢
      exact H.joinSS this
  | content f B₀ =>
    have hf : f < r.faces.length := hB.1
    have hf' : f < r'.faces.length := by rw [H.len]; exact hf
    cases B' with
    | content f' B₀' =>
      obtain ⟨rfl, hcs⟩ := hst
      refine Relation.EqvGen.rel _ _ ⟨hvB, hvB', rfl, ?_⟩
      by_cases hfa : f = fa
      · subst hfa
        have e : Record.nodeTagged Cat K r' (Record.faceContent r' f) = _ := C.tagA
        rw [e]; exact chainStep_chainE_lift _ _ (C.stepA q hq _ _ hcs)
      · exact C.stepO f hf hfa q hq _ _ hcs
    | side κ c off rev =>
      have hS' : Record.SideOcc Cat r q κ c (off, rev) := hB'
      obtain ⟨b₀, hb₀⟩ := C.keyed f hf κ c
      set jf : ℕ → ℕ := fun p => b₀ + occPos (Record.itemLen Cat r q) (off, rev) p with hjf
      have hj : ∀ p < Record.itemLen Cat r q, (∃ b, (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[jf p]? =
          some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B₀ p, b)) ∧
          (Record.readingSlots Cat r f)[jf p]? = some (κ, c, occPos (Record.itemLen Cat r q) (off, rev) p) := by
        intro p hp
        obtain ⟨-, j, b, h1, h2⟩ := hst p hp
        have e := hb₀ j _ h2
        have e' : j = jf p := e
        subst e'
        exact ⟨⟨b, h1⟩, h2⟩
      have hS : ∀ p < Record.itemLen Cat r q,
          (Record.readingSlots Cat r f)[jf p]? = some (κ, c, occPos (Record.itemLen Cat r q) (off, rev) p) :=
        fun p hp => (hj p hp).2
      by_cases hfa : f = fa
      · subst hfa
        have hadj : AdjPlaces (Cat.qLen r'.program (Cat.flatAddr r'.program q)) jf := by
          have := adjPlaces_occPos (Cat := Cat) (ws := r'.program) (Q := Cat.flatAddr r'.program q) b₀ (off, rev)
          intro p hp
          have h := this p hp
          simp only [hjf]
          rw [occPos_eq_cat' hnQ.symm, occPos_eq_cat' hnQ.symm]
          exact h
        have hQ : 0 < Cat.qLen r'.program (Cat.flatAddr r'.program q) := by rw [hnQ]; exact hpos
        obtain ⟨L₁, w₁, R₁, kd₁, ht₁, hpos₁⟩ := C.tgtCov q hq B₀ ((C.blockA q hq B₀).mpr hB.2) hQ jf hadj
          (fun p hp => by
            have hp' : p < Record.itemLen Cat r q := by rw [← hnQ]; exact hp
            obtain ⟨b, hb⟩ := (hj p hp').1
            rw [C.tgtX, C.letterEq q hq]
            unfold Record.tgtF; rw [List.getElem?_map, hb]; rfl)
        obtain ⟨TB, L', R', t, hch, hcase⟩ := C.old_tgt ht₁
        have hlet' : ∀ p < Record.itemLen Cat r q, ∃ b,
            (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0)[Cat.pLen r'.program L' +
              Cat.occPos r'.program (Cat.flatAddr r'.program q) kd₁ p]? =
              some (blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) TB p, b) :=
          fun p hp => C.tgt_fa (t.2.2.2 p (by rw [hnQ]; exact hp))
        have hslot : ∀ p < Record.itemLen Cat r q, (Record.readingSlots Cat r' f)[Cat.pLen r'.program L' +
            Cat.occPos r'.program (Cat.flatAddr r'.program q) kd₁ p]? = (Record.baseSlots Cat r f fW u L K₀)[jf p]? := by
          intro p hp
          have hpQ : p < Cat.qLen r'.program (Cat.flatAddr r'.program q) := by rw [hnQ]; exact hp
          have hpj := hpos₁ p hpQ
          have hposw := runOccPos_lt Cat r'.program _ ht₁.2.1 hpQ
          rcases hcase with ⟨⟨a, ha⟩, rfl⟩ | ⟨L₂, hL₂, rfl⟩
          · have hlt : jf p < A := by rw [← hpj, ← C.lenW₁, ha, pLen_append, pLen_cons]; omega
            rw [hpj, H.slot_lo hlt]
          · have hge : A ≤ jf p := by rw [← hpj, hL₂, pLen_append, C.lenW₁]; omega
            have e : Cat.pLen r'.program (W₁ ++ Wc ++ dualPorts Wc ++ L₂) +
                Cat.occPos r'.program (Cat.flatAddr r'.program q) kd₁ p = jf p + (L + L) := by
              rw [← hpj, hL₂, pLen_append, pLen_append, pLen_append, pLen_append, pLen_dualPorts, C.lenWc]; omega
            rw [e, H.slot_hi hge]
        exact Relation.EqvGen.trans _ _ _ (C.chain_fa H hch)
          (C.tgtSide H hq hpos (C.occ_fa H t.2.2.1) hlet' hslot hS' hS)
      · have htgt : ∀ p < Record.itemLen Cat r q, ∃ b,
            (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0)[jf p]? =
              some (blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) B₀ p, b) := by
          intro p hp
          obtain ⟨b, hb⟩ := (hj p hp).1
          exact ⟨b, by rw [H.tgtO f hf hfa, C.letterEq q hq]; exact hb⟩
        by_cases hmv : f = fW ∧ u ≤ jf 0 ∧ jf 0 < u + L
        · obtain ⟨hW, h1, h2⟩ := hmv
          subst hW
          have hall : ∀ p < Record.itemLen Cat r q, u ≤ jf p ∧ jf p < u + L := fun p hp =>
            C.movedWhole _ _ _ _ _ _ (hS 0 hpos) (hS p hp) h1 h2
          obtain ⟨off', rev', hF, hmF, hFS⟩ := C.moved_route H hq hpos hS' (m := fun p => jf p - u) fun p hp => by
            have := hall p hp
            rw [Record.CupSub.movedS_getElem? (by omega), show u + (jf p - u) = jf p by omega]
            exact hS p hp
          refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hvB, hF, ?_⟩) hFS
          refine wStep_content_side hf' fun p hp => ?_
          rw [hlen] at hp ⊢
          obtain ⟨b, hb⟩ := htgt p hp
          refine ⟨jf p, b, hb, ?_⟩
          have := hall p hp
          rw [show jf p = u + (jf p - u) by omega, H.slotW_far (Ne.symm (Ne.symm hfa)) (by omega), hmF p hp]
        · refine Relation.EqvGen.rel _ _ ⟨hvB, hvB', wStep_content_side hf' fun p hp => ?_⟩
          rw [hlen] at hp ⊢
          obtain ⟨b, hb⟩ := htgt p hp
          refine ⟨jf p, b, hb, ?_⟩
          by_cases hW : f = fW
          · subst hW
            have hno : ¬ (u ≤ jf p ∧ jf p < u + L) := fun ⟨h1, h2⟩ =>
              hmv ⟨rfl, C.movedWhole _ _ _ _ _ _ (hS p hp) (hS 0 hpos) h1 h2⟩
            rw [H.slotW_old hfa hno, hS p hp]
          · rw [H.slotsO f hf hfa hW, hS p hp]

/-! ## The new nodes -/

/-- **Every occurrence of a new node is chained to its occurrence at the far side of `K₀`.** -/
theorem Record.CupChain.new_far {q : ℕ} (hnew : r.program.length ≤ q + delay q) (hq : q < r'.program.length)
    (hpos : 0 < Record.itemLen Cat r' q) {B : WBlock} (hB : Record.WBlockAt Cat K r' q B) :
    ∃ kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Cat.flatAddr r'.program Y, false),
      Record.WChainLinked Cat K r' q B (.side K₀ 1 kd.1 kd.2) := by
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r' q := (itemLen_eq_qLen hq).symm
  cases B with
  | side κ c off rev =>
    have hκ : κ = K₀ := C.newSide q hnew hq κ c (off, rev) hB
    subst hκ
    obtain ⟨-, hc, hk⟩ := H.side_K0 hB
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · obtain ⟨kd, hkd, -, hl⟩ := C.near_to_far H hq hB
      exact ⟨kd, hkd, hl⟩
    · rw [C.dualFar] at hk
      exact ⟨(off, rev), hk, Relation.EqvGen.refl _⟩
  | content f B =>
    obtain ⟨hf, hBo⟩ := hB
    have hf₀ : f < r.faces.length := by rw [← H.len]; exact hf
    by_cases hfa : f = fa
    swap
    · exact absurd hBo (C.newO f hf₀ hfa q hnew hq hpos B)
    subst hfa
    have hocc : OccAtO Cat r'.program (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)) 0
        (Cat.flatAddr r'.program q) B := by
      have e : Record.nodeTagged Cat K r' (Record.faceContent r' f) = _ := C.tagA
      rw [e] at hBo; exact hBo
    have hQ : 0 < Cat.qLen r'.program (Cat.flatAddr r'.program q) := by rw [hnQ]; exact hpos
    rcases FreshRep.cupSeq (Ys := Wc) (P2 := W₂) hQ (FreshRep.base X' (W₁ ++ W₂) _) Wc.length le_rfl B hocc with
      ⟨B', hB', -⟩ | ⟨L', w, R', kd, TB, t, hch⟩
    · exact absurd hB' (C.newX q hnew hq hpos B')
    have hBT := C.chain_fa H hch
    have hW := t.1
    have hk := t.2.1
    rw [(Record.CupChain.seqPorts_full (W₁ := W₁) (Wc := Wc) (W₂ := W₂))] at hW
    have hnil : ∀ w', w' ∈ W₁ ++ W₂ → w' = w → False := by
      rintro w' hw' rfl
      rw [C.newW q hnew hq w' hw'] at hk; exact List.not_mem_nil hk
    rcases four_split hW with ⟨a, ha⟩ | ⟨L₀, a, hL, ha⟩ | ⟨L₃, a, hL, ha⟩ | ⟨L₄, hL, ha⟩
    · exact (hnil w (by rw [ha]; simp) rfl).elim
    · subst hL
      obtain ⟨TB₁, R₁, t₁, -, hFT, -⟩ := C.far_hub H hq ha hk hpos
      have e : TB = TB₁ := C.tgt_inj hq hpos t t₁ rfl
      subst e
      exact ⟨_, C.ycatL q hq L₀ w a kd ha hk, Relation.EqvGen.trans _ _ _ hBT (Relation.EqvGen.symm _ _ hFT)⟩
    · subst hL
      obtain ⟨L₀, w₀, R₀, hWc, rfl, rfl⟩ := dualPorts_split ha
      have hk₀ : Cat.flipK r'.program (Cat.flatAddr r'.program q) (dualP w₀) kd ∈
          portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w₀ := by
        have := flipK_mem Cat r'.program hk; rwa [dualP_dualP] at this
      obtain ⟨-, -, -, -, -, TB₂, R₂, t₂, hFT⟩ := C.far_hub H hq hWc hk₀ hpos
      have hfl : Cat.flipK r'.program (Cat.flatAddr r'.program q) w₀
          (Cat.flipK r'.program (Cat.flatAddr r'.program q) (dualP w₀) kd) = kd := by
        have := flipK_flipK Cat r'.program hk; rwa [dualP_dualP] at this
      rw [hfl] at t₂
      have e : TB = TB₂ := C.tgt_inj hq hpos t t₂ rfl
      subst e
      exact ⟨_, C.ycatL q hq L₀ w₀ R₀ _ hWc hk₀,
        Relation.EqvGen.trans _ _ _ hBT (Relation.EqvGen.symm _ _ hFT)⟩
    · exact (hnil w (by rw [ha]; simp) rfl).elim

/-! ## The chains -/

/-- **The chains of a subdivision by cups and a crossing.** -/
theorem Record.CupChain.chains {Wd : List (ℕ × Bool)}
    (O : Record.CupOcc Cat K r r' fa fW u L K₀ Y A tr W₁ Wc Wd W₂ delay) (hr : PlusRunInvW Cat K r) :
    Record.WRibbonsChain Cat K r' := by
  intro q hq hsh hex B B' hB hB'
  obtain ⟨p, x, hx⟩ := hex
  have hpos' : 0 < Record.itemLen Cat r' q := by
    cases x with
    | side κ c k => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hx.1
    | content f z =>
      obtain ⟨hp, -⟩ := hx.2
      rw [itemLen_eq_qLen hq]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  by_cases hO : q + delay q < r.program.length
  · have hold : q < r.program.length := by omega
    have hpos : 0 < Record.itemLen Cat r q := by rw [← C.itemLen q hold]; exact hpos'
    obtain ⟨y, hy, -⟩ := O.leafOcc H q hold hO p x hx
    rw [C.shared q hold] at hsh
    obtain ⟨B₀, hB₀, h1⟩ := C.block_back H hold hO hpos hB
    obtain ⟨B₀', hB₀', h2⟩ := C.block_back H hold hO hpos hB'
    have hs := hr.chains q hold hsh ⟨p, y, hy⟩ B₀ B₀' hB₀ hB₀'
    have hm : Record.WChainLinked Cat K r' q B₀ B₀' := by
      clear h1 h2 hB₀ hB₀'
      induction hs with
      | rel a b hab => exact C.step_fwd H hold hpos hab.1 hab.2.1 hab.2.2
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.symm _ _ h2))
  · have hnew : r.program.length ≤ q + delay q := by omega
    obtain ⟨kd, hkd, h1⟩ := C.new_far H hnew hq hpos' hB
    obtain ⟨kd', hkd', h2⟩ := C.new_far H hnew hq hpos' hB'
    have e := C.newY q hnew hq kd hkd kd' hkd'
    subst e
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)

/-- **A subdivision by cups and a crossing keeps the runs of the diagram**, from its occurrence and chain data: the
old nodes are those with `q + delay q < r.program.length`, the letter nodes of `r'` among them, kept by `r'`. -/
theorem Record.CupChain.plusRunInvW {Wd : List (ℕ × Bool)}
    (O : Record.CupOcc Cat K r r' fa fW u L K₀ Y A tr W₁ Wc Wd W₂ delay) (hr : PlusRunInvW Cat K r)
    (oldLeaf : ∀ q, (∃ c o, r'.program.getD q .empty = .letter c o) → q + delay q < r.program.length)
    (oldNode : ∀ q, q < r.program.length → r'.program.getD q .empty = r.program.getD q .empty) :
    PlusRunInvW Cat K r' :=
  H.plusRunInvW hr (Old := fun q => q + delay q < r.program.length) (C.chains H O hr) oldLeaf
    (fun q hq _ => by omega) (fun q hq => oldNode q (by omega)) (fun q hq => C.shared q (by omega))
    (fun q hq => O.leafOcc H q (by omega) hq)

end Hyp

end SymPlGH.Paper.Section14Record
