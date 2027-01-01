module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapMeets
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover

/-!
# A subdivision by cups and a crossing keeps the cover of the faces (Lemma 14.8, Lemma 14.40)

At a subdivision by cups and a crossing (`Record.CupSub`, `Record.CupChain`) every face keeps the cover of its ports
by the sides of its reading or by occurrences at its target (`FaceCover`):

* away from the face `fa` of the cups the target and the occurrences are the old ones; an occurrence read at a side of
  the moved letters of `fW` is read, after the subdivision, at the far side of the new crossing `K₀`, at the place of
  its piece (`Record.CupChain.farSide`);
* at the face `fa`, an occurrence in an old port is read as before, the places after the cut moved by the two halves
  of the cups, or stands at the target, moved alike (`tgtBlock_cupSeq`); an occurrence in a port of a cup stands at the
  target, at either half of the cup (`mirror_cupSeq`).

So the subdivision covers its faces when the old record does (`Record.CupSub.face_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Lists -/

theorem dualPorts_split_at {l L' a : List (ℕ × Bool)} {w : ℕ × Bool} (h : dualPorts l = L' ++ w :: a) :
    ∃ i, i < l.length ∧ w = dualP (l.getD i (0, false)) ∧ L' = dualPorts (l.drop (i + 1)) := by
  unfold dualPorts at h
  obtain ⟨l₁, l₂, e, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨y, l₃, rfl, hy, -⟩ := List.map_eq_cons_iff.mp h2
  have hl : l = l₃.reverse ++ y :: l₁.reverse := by
    have := congrArg List.reverse e; simpa using this
  subst hl
  refine ⟨l₃.length, by simp, ?_, ?_⟩
  · rw [← hy]; simp [dualP, List.getD_eq_getElem?_getD]
  · rw [← h1]
    have : (l₃.reverse ++ y :: l₁.reverse).drop (l₃.length + 1) = l₁.reverse := by
      rw [show l₃.length + 1 = (l₃.reverse ++ [y]).length by simp,
        show l₃.reverse ++ y :: l₁.reverse = (l₃.reverse ++ [y]) ++ l₁.reverse by simp, List.drop_left]
    rw [this]; simp [dualPorts]

section Hyp

variable {r r' : Record} {fa fW u L K₀ Y A : ℕ} {tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)} {CF : List (ℕ × ℕ)}
  {X' : CExpr P.R.signature} {W₁ Wc W₂ : List (ℕ × Bool)} {delay : ℕ → ℕ}
  (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A tr CF)
  (C : Record.CupChain Cat K r r' fa fW u L K₀ Y A X' W₁ Wc W₂ delay)
include H C

/-! ## Old occurrences -/

omit H in
theorem Record.CupChain.qlt {q : ℕ} (hq : q < r.program.length) : q < r'.program.length :=
  lt_of_lt_of_le hq C.lenLe

omit H in
theorem Record.CupChain.occPos_old {q : ℕ} (hq : q < r.program.length) (kd : ℕ × Bool) (p : ℕ) :
    Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p = occPos (Record.itemLen Cat r q) kd p := by
  rw [← occPos_itemLen (C.qlt hq), C.itemLen q hq]

/-- **An old content block away from `fa` stays a block.** -/
theorem Record.CupChain.block_old {f : ℕ} (hf : f < r.faces.length) (hne : f ≠ fa) {q : ℕ} (hq : q < r.program.length)
    {X : OccBlock} (h : Record.WBlockAt Cat K r q (.content f X)) : Record.WBlockAt Cat K r' q (.content f X) :=
  ⟨by rw [H.len]; exact hf, (C.blockO f hf hne q hq X).mpr h.2⟩

omit H in
theorem Record.CupChain.wLetter_content {q : ℕ} (hq : q < r.program.length) (f : ℕ) (X : OccBlock) (p : ℕ) :
    Record.wLetter Cat r' q (.content f X) p = Record.wLetter Cat r q (.content f X) p := by
  simp only [Record.wLetter, C.letterEq q hq]

/-- **An old side occurrence away from `K₀` stays one.** -/
theorem Record.CupChain.side_old {q : ℕ} (hq : q < r.program.length) {κ c : ℕ} {sd : ℕ × Bool} (hκ : κ ≠ K₀)
    (h : Record.SideOcc Cat r q κ c sd) : Record.SideOcc Cat r' q κ c sd :=
  (C.sideB q hq κ c sd hκ).mpr h

/-- **An occurrence read at sides of the moved letters is read at the far side of `K₀`**, at the place of the moved
letter. -/
theorem Record.CupChain.farSide {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q)
    {κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat r q κ c sd) (m : ℕ → ℕ)
    (hm : ∀ p < Record.itemLen Cat r q, (Record.movedS Cat r fW u L)[m p]? =
      some (κ, c, occPos (Record.itemLen Cat r q) sd p)) :
    ∃ sd', Record.SideOcc Cat r' q K₀ 1 sd' ∧ ∀ p < Record.itemLen Cat r q,
      occPos (Record.itemLen Cat r q) sd' p = m p := by
  obtain ⟨L₀, w, R₀, kd', hWc, hk, hpm⟩ := C.movedCup q hq hpos κ c sd m hs hm
  have hL0 : 0 < L := by
    have h0 := hm 0 hpos
    have hlt : m 0 < (Record.movedS Cat r fW u L).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at h0; cases h0
    unfold Record.movedS at hlt; simp at hlt; omega
  have hY := C.ycatL q (C.qlt hq) L₀ w R₀ kd' hWc hk
  refine ⟨(Cat.pLen r'.program L₀ + kd'.1, kd'.2), ⟨.inl ⟨Y, H.memY hL0, by decide⟩, Y, .inl (H.memY hL0), ?_⟩,
    fun p hp => ?_⟩
  · rw [C.dualFar]; exact hY
  · rw [← hpm p hp, C.occPos_old hq]
    unfold occPos
    cases kd'.2 <;> simp <;> omega

omit C in
theorem Record.CupSub.length_replFar : (replL u (farSlots K₀ L) (Record.readingSlots Cat r fW)).length =
    (Record.readingSlots Cat r fW).length := by
  have hl := H.uL
  unfold replL; simp; omega

omit C in
/-- The slots of a face away from `fa`. -/
theorem Record.CupSub.slots_off {f : ℕ} (hf : f < r.faces.length) (hne : f ≠ fa) :
    Record.readingSlots Cat r' f =
      if f = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r f) else Record.readingSlots Cat r f := by
  split_ifs with h
  · subst h; exact H.slotsW hne
  · exact H.slotsO f hf hne h

/-- **A face away from `fa` covers its ports after the subdivision**, from the cover of its ports by the old reading
and the old target, read in the new program, where the new nodes do not occur in its ports. -/
theorem Record.CupChain.slotOcc_off {f : ℕ} (hf : f < r.faces.length) (hne : f ≠ fa) {W : List (ℕ × Bool)}
    (hlen : Cat.pLen r'.program W = (Record.readingSlots Cat r f).length)
    (hcov : ∀ q < r.program.length, Record.PortCoverB Cat K r r'.program q W (Record.readingSlots Cat r f)
      ((Record.tgtF Cat K r f).map (WPos.content f)))
    (hnew : ∀ q, r.program.length ≤ q → q < r'.program.length → ∀ w ∈ W,
      portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w = []) :
    Record.SlotOcc Cat K r' W (Record.readingSlots Cat r' f)
      ((tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0).map (WPos.content f)) := by
  have hT : tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0 = Record.tgtF Cat K r f := by
    unfold tgtL Record.tgtF; rw [H.tgtO f hf hne]
  have hSl : (Record.readingSlots Cat r' f).length = (Record.readingSlots Cat r f).length := by
    rw [H.slots_off hf hne]; split_ifs with h
    · subst h; exact H.length_replFar
    · rfl
  refine ⟨by rw [hSl, hlen], by rw [hT, List.length_map, H.lenTgtF hf, hSl], ?_⟩
  intro q hq hpos L₁ w R₁ hW kd hk
  by_cases hq' : q < r.program.length
  swap
  · exfalso
    have := hnew q (by omega) hq w (by rw [hW]; simp)
    rw [this] at hk; cases hk
  have hpos' : 0 < Record.itemLen Cat r q := by rwa [C.itemLen q hq'] at hpos
  have hn := C.itemLen q hq'
  have hop : ∀ p, occPos (Record.itemLen Cat r q) kd p = Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p :=
    fun p => by rw [← hn]; exact occPos_itemLen hq kd p
  rcases hcov q hq' hpos' L₁ w R₁ hW kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f₁, X, hX, hT'⟩
  · -- a side occurrence
    set j : ℕ → ℕ := fun p => Cat.pLen r'.program L₁ + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p with hj
    have hκ : κ ≠ K₀ := by
      have h0 := hS 0 hpos'
      exact H.freshS f hf _ (List.mem_of_getElem? h0)
    by_cases hin : f = fW ∧ u ≤ j 0 ∧ j 0 < u + L
    · obtain ⟨rfl, hin₁, hin₂⟩ := hin
      have hall : ∀ p < Record.itemLen Cat r q, u ≤ j p ∧ j p < u + L := fun p hp =>
        C.movedWhole (j 0) (j p) κ c _ _ (hS 0 hpos') (hS p hp) hin₁ hin₂
      obtain ⟨sd', hs', hm⟩ := C.farSide H hq' hpos' hs (fun p => j p - u) (fun p hp => by
        rw [Record.CupSub.movedS_getElem? (by have := hall p hp; omega),
          show u + (j p - u) = j p by have := hall p hp; omega]
        exact hS p hp)
      refine .inl ⟨K₀, 1, sd', hs', fun p hp => ?_⟩
      rw [hn] at hp ⊢
      have hjp := hall p hp
      have hmp := hm p hp
      simp only [hj] at hjp hmp
      rw [H.slots_off hf hne, if_pos rfl, replL_getElem? (by simpa using H.uL), hop p, if_neg (by omega),
        if_pos (by simp; omega), farSlots_getElem?, if_pos (by omega), hmp]
    · have hnot : ∀ p < Record.itemLen Cat r q, ¬ (f = fW ∧ u ≤ j p ∧ j p < u + L) := by
        rintro p hp ⟨rfl, h1, h2⟩
        exact hin ⟨rfl, C.movedWhole (j p) (j 0) κ c _ _ (hS p hp) (hS 0 hpos') h1 h2⟩
      refine .inl ⟨κ, c, sd, C.side_old H hq' hκ hs, fun p hp => ?_⟩
      rw [hn] at hp ⊢
      rw [H.slots_off hf hne, hop p]
      split_ifs with hfW
      · subst hfW
        rw [replL_getElem? (by simpa using H.uL)]
        have := hnot p hp
        simp only [hj] at this
        split_ifs with h1 h2
        · exact hS p hp
        · exfalso
          simp only [length_farSlots] at h2
          simp only [true_and, not_and, not_lt] at this
          have := this (by omega)
          omega
        · exact hS p hp
      · exact hS p hp
  · -- a content occurrence
    have hf₁ : f₁ = f := by
      have h0 := hT' 0 hpos'
      rw [List.getElem?_map] at h0
      simp only [Record.wLetter, Option.map_eq_some_iff, WPos.content.injEq] at h0
      obtain ⟨_, -, h⟩ := h0
      exact h.1.symm
    subst hf₁
    refine .inr ⟨f₁, X, C.block_old H hf hne hq' hX, fun p hp => ?_⟩
    rw [hn] at hp ⊢
    rw [hT, hop p, C.wLetter_content hq']
    exact hT' p hp

/-! ## The face of the cups -/

/-- **An old side occurrence at the reading of `fa` stands at the reading before the cups**, at the far side of `K₀`
when it was read at the moved letters. -/
theorem Record.CupChain.base_side {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q)
    {κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat r q κ c sd) (j : ℕ → ℕ)
    (hS : ∀ p < Record.itemLen Cat r q, (Record.readingSlots Cat r fa)[j p]? =
      some (κ, c, occPos (Record.itemLen Cat r q) sd p)) :
    ∃ κ' c' sd', Record.SideOcc Cat r' q κ' c' sd' ∧ ∀ p < Record.itemLen Cat r q,
      (Record.baseSlots Cat r fa fW u L K₀)[j p]? = some (κ', c', occPos (Record.itemLen Cat r q) sd' p) := by
  have hκ : κ ≠ K₀ := H.freshS fa H.hfa _ (List.mem_of_getElem? (hS 0 hpos))
  by_cases hin : fa = fW ∧ u ≤ j 0 ∧ j 0 < u + L
  · obtain ⟨hW, hin₁, hin₂⟩ := hin
    have hS' : ∀ p < Record.itemLen Cat r q, (Record.readingSlots Cat r fW)[j p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) sd p) := fun p hp => by rw [← hW]; exact hS p hp
    have hall : ∀ p < Record.itemLen Cat r q, u ≤ j p ∧ j p < u + L := fun p hp =>
      C.movedWhole (j 0) (j p) κ c _ _ (hS' 0 hpos) (hS' p hp) hin₁ hin₂
    obtain ⟨sd', hs', hm⟩ := C.farSide H hq hpos hs (fun p => j p - u) (fun p hp => by
      rw [Record.CupSub.movedS_getElem? (by have := hall p hp; omega),
        show u + (j p - u) = j p by have := hall p hp; omega]
      exact hS' p hp)
    refine ⟨K₀, 1, sd', hs', fun p hp => ?_⟩
    have hjp := hall p hp
    rw [H.base_far hW hjp.1 hjp.2, hm p hp]
  · refine ⟨κ, c, sd, C.side_old H hq hκ hs, fun p hp => ?_⟩
    rw [H.base_old ?_]
    · exact hS p hp
    · rintro ⟨hW, h1, h2⟩
      have hS' : ∀ p < Record.itemLen Cat r q, (Record.readingSlots Cat r fW)[j p]? =
          some (κ, c, occPos (Record.itemLen Cat r q) sd p) := fun p hp => by rw [← hW]; exact hS p hp
      exact hin ⟨hW, C.movedWhole (j p) (j 0) κ c _ _ (hS' p hp) (hS' 0 hpos) h1 h2⟩

omit H in
/-- **An old occurrence at the target of `fa` stands at the target after the cups**, at the same port. -/
theorem Record.CupChain.tgtBlock_old {q : ℕ} (hq : q < r.program.length) {X : OccBlock}
    (hX : Record.WBlockAt Cat K r q (.content fa X)) {L₀ : List (ℕ × Bool)} {w : ℕ × Bool} {R₀ : List (ℕ × Bool)}
    (hW : W₁ ++ W₂ = L₀ ++ w :: R₀) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w)
    (hT : ∀ p < Record.itemLen Cat r q, ((Record.tgtF Cat K r fa).map (WPos.content fa))[Cat.pLen r'.program L₀ +
      Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p]? = some (Record.wLetter Cat r q (.content fa X) p)) :
    TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ 0)) (seqPorts W₁ Wc W₂ 0)
      (Cat.flatAddr r'.program q) X L₀ w R₀ kd := by
  rw [seqPorts_zero]
  refine ⟨hW, hk, (C.blockA q hq X).mpr hX.2, fun p hp => ?_⟩
  have hp' : p < Record.itemLen Cat r q := by rw [← C.itemLen q hq, itemLen_eq_qLen (C.qlt hq)]; exact hp
  have h := hT p hp'
  rw [List.getElem?_map] at h
  show (tgtL (Cat.plusProgram r'.program) X' 0)[_]? = _
  rw [C.tgtX, C.letterEq q hq]
  simp only [Record.wLetter, Option.map_eq_some_iff, WPos.content.injEq] at h
  obtain ⟨z, hz, -, rfl⟩ := h
  exact hz

/-- **The face of the cups covers its ports after the subdivision**: the old ports by the old reading or the old
target, moved by the cups after the cut, and the ports of the cups by the two halves of the cups at the target. -/
theorem Record.CupChain.slotOcc_fa (hlenA : Cat.pLen r'.program (W₁ ++ W₂) = (Record.readingSlots Cat r fa).length) :
    Record.SlotOcc Cat K r' (seqPorts W₁ Wc W₂ Wc.length) (Record.readingSlots Cat r' fa)
      ((tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0).map (WPos.content fa)) := by
  obtain ⟨hl₀, hlb, hmin⟩ := H.lens
  have hseq : seqPorts W₁ Wc W₂ Wc.length = W₁ ++ Wc ++ dualPorts Wc ++ W₂ := by simp [seqPorts]
  have hSlen : (Record.readingSlots Cat r' fa).length = (Record.readingSlots Cat r fa).length + L + L := by
    rw [H.slotsA, length_insL (by rw [hlb]; exact H.hA), hlb]
    simp only [List.length_append, List.length_take, List.length_drop, length_nearSlots, hmin]
    omega
  have hTlen : (tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0).length =
      (Record.readingSlots Cat r fa).length + L + L := by
    have h := congrArg List.length H.tgtA
    rw [List.length_map, length_insL (by rw [hl₀]; exact H.hA), hl₀] at h
    simp only [List.length_append, List.length_map, List.length_reverse, H.cfLen] at h
    unfold tgtL; rw [List.length_map, h]; omega
  have hlW := C.lenWc
  have hA₁ := C.lenW₁
  refine ⟨?_, by rw [List.length_map, hTlen, hSlen], ?_⟩
  · rw [hSlen, hseq, pLen_append, pLen_append, pLen_append, pLen_dualPorts, hlW, ← hlenA, pLen_append]; omega
  intro q hq hpos L₁ w R₁ hW kd hk
  rw [hseq] at hW
  have hop : ∀ p, occPos (Record.itemLen Cat r' q) kd p = Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p :=
    fun p => occPos_itemLen hq kd p
  have hT' : tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0 =
      tgtL (Cat.plusProgram r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)) 0 := by rw [C.tagA]
  have hqQ : ∀ p, p < Record.itemLen Cat r' q → p < Cat.qLen r'.program (Cat.flatAddr r'.program q) := fun p hp => by
    show p < ((Cat.plusProgram r'.program).word (Cat.flatAddr r'.program q)).length
    rw [← itemLen_eq_qLen hq]; exact hp
  rcases four_split hW with ⟨a, ha⟩ | ⟨L', a, hL, hc⟩ | ⟨L', a, hL, hd⟩ | ⟨L', hL, h2⟩
  · -- an old port before the cut
    have hW₀ : W₁ ++ W₂ = L₁ ++ w :: (a ++ W₂) := by rw [ha]; simp
    by_cases hq' : q < r.program.length
    swap
    · exfalso
      have := C.newW q (by omega) hq w (by rw [ha]; simp)
      rw [this] at hk; cases hk
    have hpos' : 0 < Record.itemLen Cat r q := by rwa [C.itemLen q hq'] at hpos
    have hlt : ∀ p < Record.itemLen Cat r' q, Cat.pLen r'.program L₁ +
        Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p < A := fun p hp => by
      have h1 := occPos_lt_plen hq hk hp
      rw [hop p] at h1
      have h2 : Cat.pLen r'.program W₁ = Cat.pLen r'.program L₁ + Cat.plen r'.program w + Cat.pLen r'.program a := by
        rw [ha, pLen_append, pLen_cons]; omega
      omega
    rcases C.coverA q hq' hpos' L₁ w (a ++ W₂) hW₀ kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f₁, X, hX, hT⟩
    · obtain ⟨κ', c', sd', hs', hb⟩ := C.base_side H hq' hpos' hs _ hS
      refine .inl ⟨κ', c', sd', hs', fun p hp => ?_⟩
      rw [hop p, H.slot_lo (hlt p hp), C.itemLen q hq']
      rw [C.itemLen q hq'] at hp
      exact hb p hp
    · have hf₁ : f₁ = fa := by
        have h0 := hT 0 hpos'
        rw [List.getElem?_map] at h0
        simp only [Record.wLetter, Option.map_eq_some_iff, WPos.content.injEq] at h0
        obtain ⟨_, -, h⟩ := h0
        exact h.1.symm
      subst hf₁
      have ht0 := C.tgtBlock_old hq' hX hW₀ hk hT
      obtain ⟨TB', L'', R'', ht'', -, hA', -⟩ := tgtBlock_cupSeq ht0 Wc.length (Nat.zero_le _) le_rfl
      have hL'' : L'' = L₁ := hA' a (by simp [ha])
      subst hL''
      refine .inr ⟨f₁, TB', C.occ_fa H ht''.2.2.1, fun p hp => ?_⟩
      rw [List.getElem?_map, hT', hop p, ht''.2.2.2 p (hqQ p hp)]
      rfl
  · -- a port of the first half of a cup
    obtain ⟨hi, htake, hget, -, -⟩ := C.split_Wc hc
    have hk' : kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Wc.getD L'.length (0, false)) := by
      rw [hget]; exact hk
    obtain ⟨TB₁, TB₂, R₁', R₂', t₁, -, -⟩ := mirror_cupSeq (x := X') (P1 := W₁) (P2 := W₂) hi hk'
    rw [htake] at t₁
    refine .inr ⟨fa, TB₁, C.occ_fa H t₁.2.2.1, fun p hp => ?_⟩
    rw [List.getElem?_map, hT', hop p, hL, t₁.2.2.2 p (hqQ p hp)]
    rfl
  · -- a port of the second half of a cup
    obtain ⟨i, hi, hw, hL'⟩ := dualPorts_split_at hd
    have hk₀ := flipK_mem Cat r'.program hk
    have hy : dualP w = Wc.getD i (0, false) := by rw [hw]; simp [dualP]
    rw [hy] at hk₀
    obtain ⟨TB₁, TB₂, R₁', R₂', -, t₂, -⟩ := mirror_cupSeq (x := X') (P1 := W₁) (P2 := W₂) hi hk₀
    rw [← hy, flipK_flipK Cat r'.program hk, ← hL'] at t₂
    refine .inr ⟨fa, TB₂, C.occ_fa H t₂.2.2.1, fun p hp => ?_⟩
    rw [List.getElem?_map, hT', hop p, hL, t₂.2.2.2 p (hqQ p hp)]
    rfl
  · -- an old port after the cut
    have hW₀ : W₁ ++ W₂ = (W₁ ++ L') ++ w :: R₁ := by rw [h2]; simp
    by_cases hq' : q < r.program.length
    swap
    · exfalso
      have := C.newW q (by omega) hq w (by rw [h2]; simp)
      rw [this] at hk; cases hk
    have hpos' : 0 < Record.itemLen Cat r q := by rwa [C.itemLen q hq'] at hpos
    have hshift : Cat.pLen r'.program L₁ = Cat.pLen r'.program (W₁ ++ L') + (L + L) := by
      rw [hL, pLen_append, pLen_append, pLen_append, pLen_append, pLen_dualPorts, hlW]; omega
    have hge : ∀ p, A ≤ Cat.pLen r'.program (W₁ ++ L') + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p :=
      fun p => by rw [pLen_append]; omega
    rcases C.coverA q hq' hpos' (W₁ ++ L') w R₁ hW₀ kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f₁, X, hX, hT⟩
    · obtain ⟨κ', c', sd', hs', hb⟩ := C.base_side H hq' hpos' hs _ hS
      refine .inl ⟨κ', c', sd', hs', fun p hp => ?_⟩
      rw [hop p, hshift, show Cat.pLen r'.program (W₁ ++ L') + (L + L) +
          Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p = Cat.pLen r'.program (W₁ ++ L') +
          Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p + (L + L) by omega, H.slot_hi (hge p),
        C.itemLen q hq']
      rw [C.itemLen q hq'] at hp
      exact hb p hp
    · have hf₁ : f₁ = fa := by
        have h0 := hT 0 hpos'
        rw [List.getElem?_map] at h0
        simp only [Record.wLetter, Option.map_eq_some_iff, WPos.content.injEq] at h0
        obtain ⟨_, -, h⟩ := h0
        exact h.1.symm
      subst hf₁
      have ht0 := C.tgtBlock_old hq' hX hW₀ hk hT
      obtain ⟨TB', L'', R'', ht'', -, -, hB'⟩ := tgtBlock_cupSeq ht0 Wc.length (Nat.zero_le _) le_rfl
      have hL'' : L'' = L₁ := by
        rw [hB' L' (by simp), hL]; simp
      subst hL''
      refine .inr ⟨f₁, TB', C.occ_fa H ht''.2.2.1, fun p hp => ?_⟩
      rw [List.getElem?_map, hT', hop p, ht''.2.2.2 p (hqQ p hp)]
      rfl

/-- **A subdivision by cups and a crossing covers its faces** (Lemma 14.8, Lemma 14.40): the face of the cups by
`Record.CupChain.slotOcc_fa`, every other face by `Record.CupChain.slotOcc_off`, from the cover of its ports by the old
reading and target read in the new program, where the new nodes do not occur in its ports. -/
theorem Record.CupChain.face_cover
    (hA : ∀ t, r'.exprLegs K (Record.faceContent r' fa) = some ([], t) →
      Cat.ports r'.program t = seqPorts W₁ Wc W₂ Wc.length)
    (hlenA : Cat.pLen r'.program (W₁ ++ W₂) = (Record.readingSlots Cat r fa).length)
    (hO : ∀ f < r.faces.length, f ≠ fa → ∀ t, r'.exprLegs K (Record.faceContent r' f) = some ([], t) →
      Cat.pLen r'.program (Cat.ports r'.program t) = (Record.readingSlots Cat r f).length ∧
      (∀ q < r.program.length, Record.PortCoverB Cat K r r'.program q (Cat.ports r'.program t)
        (Record.readingSlots Cat r f) ((Record.tgtF Cat K r f).map (WPos.content f))) ∧
      ∀ q, r.program.length ≤ q → q < r'.program.length → ∀ w ∈ Cat.ports r'.program t,
        portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w = []) :
    FaceCover Cat K r' := by
  intro f hf t ht
  rw [H.len] at hf
  by_cases hfa : f = fa
  · subst hfa
    rw [hA t ht]
    exact C.slotOcc_fa H hlenA
  · obtain ⟨h1, h2, h3⟩ := hO f hf hfa t ht
    exact C.slotOcc_off H hf hfa h1 h2 h3

end Hyp

end SymPlGH.Paper.Section14Record
