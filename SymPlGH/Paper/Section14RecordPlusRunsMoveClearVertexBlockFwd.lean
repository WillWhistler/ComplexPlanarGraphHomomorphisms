module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBlockSeg

/-!
# The occurrences at the sides before the clearing, forward (Theorem 14.10, Lemma 14.23)

An occurrence at an item of the other trees is an occurrence at the same item before and after the clearing
(`other_block_iff`); an occurrence at an item of the tree of the vertex goes forward to the occurrence at the place
of its atom (`grown_block_fwd`). The steps between the two sides of a crossing of the tree of the vertex and the bends
of its readout leaves go forward to chains (`hub_cross_blk`, `hub_read_blk`): below a stack, an occurrence in its near
sides and the mirrored occurrence in the far sides after it go forward to one chain (`RTree.blk_fwd`), at a chain end by
the new crossing or the bends of the absorbing readout leaf, the occurrences at the chains lying on chains with the
images of their occurrences back (`cvBlk_seg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

/-- **The mirrored occurrence in the port read the other way.** -/
theorem portOccs_flip_mem {W : WordProgram} {Q a : ℕ} {b : Bool} {kd : ℕ × Bool} (h : kd ∈ portOccs W Q (a, b)) :
    ((W.word a).length - kd.1 - (W.word Q).length, !kd.2) ∈ portOccs W Q (a, !b) := by
  cases b
  · rw [Bool.not_false, portOccs_true_eq]; exact List.mem_map.mpr ⟨kd, h, rfl⟩
  · rw [Bool.not_true]
    rw [portOccs_true_eq] at h
    obtain ⟨kd₀, h₀, rfl⟩ := List.mem_map.mp h
    have hb := portOccs_inside Q (a, false) kd₀ h₀
    simp only at hb ⊢
    have e : (W.word a).length - ((W.word a).length - kd₀.1 - (W.word Q).length) - (W.word Q).length = kd₀.1 := by
      omega
    rw [e, Bool.not_not]; exact h₀

/-- An old readout leaf of the tree of the vertex, as an old item of the re-rooted tree. -/
theorem oldBlk_readout {b key z : ℕ} (hκ : key < b) (kd : ℕ × Bool) :
    oldBlk b ⟨key, none, z⟩ kd = .side key 2 kd.1 kd.2 := by
  simp [oldBlk, RItem.unren, Nat.not_le.mpr hκ, RItem.sideCode, readSide]

mutual
theorem RTree.oatoms_near_far : ∀ (t : RTree) {key p : ℕ} {inv : Bool},
    CAtom.old ⟨key, some false, p⟩ inv ∈ t.oatoms → CAtom.old ⟨key, some true, p⟩ inv ∈ t.oatoms
  | .equality cs, _, _, _, h => RForest.oatoms_near_far cs h
  | .crossing key' p' inv' c, key, p, inv, h => by
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at h ⊢
    rcases h with h | h | h
    · simp only [CAtom.old.injEq, RItem.mk.injEq] at h
      obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
      exact .inr (.inr rfl)
    · exact .inr (.inl (RTree.oatoms_near_far c h))
    · simp at h
  | .readout _ _ _ _, _, _, _, h => by simp [RTree.oatoms] at h
  | .corner _, _, _, _, h => by simp [RTree.oatoms] at h

theorem RForest.oatoms_near_far : ∀ (cs : RForest) {key p : ℕ} {inv : Bool},
    CAtom.old ⟨key, some false, p⟩ inv ∈ cs.oatoms → CAtom.old ⟨key, some true, p⟩ inv ∈ cs.oatoms
  | .nil, _, _, _, h => by simp [RForest.oatoms] at h
  | .cons t rest, _, _, _, h => by
    simp only [RForest.oatoms, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (RTree.oatoms_near_far t h)
    · exact .inr (RForest.oatoms_near_far rest h)
end

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The occurrence `kd` of the near sides `S` of a stack reads, letter by letter, the old letters of `T`.** -/
def Record.BlkLetS (r : Record) (x : ℕ) (ws : WordProgram) (q : ℕ) (S : List CAtom) (kd : ℕ × Bool) (T : WBlock) :
    Prop :=
  T.IsSide ∧ Record.WBlockAt Cat K (r.clearGrown x) q T ∧ ∀ p < Record.itemLen Cat (r.clearGrown x) q,
    ∃ a, locateA Cat ws S (occPos (Record.itemLen Cat (r.clearGrown x) q) kd p) = some a ∧
      Record.wLetter Cat (r.clearGrown x) q T p = oldPos r.freshKey a

/-- **The mirror of the occurrence `kd` in the far sides `R` after a stack of `n` letters reads the old letters of
`T`.** -/
def Record.BlkLetR (r : Record) (x : ℕ) (ws : WordProgram) (q n : ℕ) (R : List PAtom) (kd : ℕ × Bool) (T : WBlock) :
    Prop :=
  T.IsSide ∧ Record.WBlockAt Cat K (r.clearGrown x) q T ∧ ∀ p < Record.itemLen Cat (r.clearGrown x) q,
    ∃ a, backL Cat ws R (n - 1 - occPos (Record.itemLen Cat (r.clearGrown x) q) kd p) = some a ∧
      Record.wLetter Cat (r.clearGrown x) q T p = oldPos r.freshKey a

/-- **The occurrences of a stack pair off on the cleared diagram**: an occurrence in the near sides `S` and its mirror
in the far sides `R` go forward to one chain. -/
def Record.BlkStackLk (r : Record) (x : ℕ) (ws : WordProgram) (q : ℕ) (S : List CAtom) (R : List PAtom) : Prop :=
  ∀ kd ∈ catomOccs Cat ws q S 0, ∀ T₁ T₂, r.BlkLetS Cat K x ws q S kd T₁ →
    r.BlkLetR Cat K x ws q (atomsFlen Cat ws S) R kd T₂ →
    Record.WChainLinked Cat K (r.clearVertex x) q (r.cvBlkFwd Cat x ws T₁) (r.cvBlkFwd Cat x ws T₂)

/-- **The two sides of every crossing of a list of atoms go forward to one chain.** -/
def Record.BlkCrossLk (r : Record) (x : ℕ) (ws : WordProgram) (q : ℕ) (A : List CAtom) : Prop :=
  ∀ key p inv, CAtom.old ⟨key, some false, p⟩ inv ∈ A →
    ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, !inv),
      Record.WChainLinked Cat K (r.clearVertex x) q (r.cvBlkFwd Cat x ws (oldBlk r.freshKey ⟨key, some false, p⟩ kd))
        (r.cvBlkFwd Cat x ws (oldBlk r.freshKey ⟨key, some true, p⟩
          (plusLen Cat ws p - kd.1 - plusLen Cat ws q, !kd.2)))

/-- **The bends of every readout leaf of a list go forward to chains.** -/
def Record.BlkReadLk (r : Record) (x : ℕ) (ws : WordProgram) (q : ℕ) (es : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ key p d, (key, p, d) ∈ es → ∀ kd₁ kd₂ : ℕ × Bool,
    Record.WBlockAt Cat K (r.clearGrown x) q (.side key 2 kd₁.1 kd₁.2) →
    Record.WBlockAt Cat K (r.clearGrown x) q (.side key 2 kd₂.1 kd₂.2) →
    (∀ i < Record.itemLen Cat (r.clearGrown x) q,
      (occPos (Record.itemLen Cat (r.clearGrown x) q) kd₁ i, occPos (Record.itemLen Cat (r.clearGrown x) q) kd₂ i) ∈
        Record.readoutPairs Cat (r.clearGrown x) p d 0) →
    Record.WChainLinked Cat K (r.clearVertex x) q (r.cvBlkFwd Cat x ws (.side key 2 kd₁.1 kd₁.2))
      (r.cvBlkFwd Cat x ws (.side key 2 kd₂.1 kd₂.2))

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  (hS' : StageInv K letters (r.clearVertex x))
include hs hS hd hS'

/-- An item of an other tree is read the same way before and after the clearing. -/
theorem other_item_facts {T₀ : RTree} (hT₀ : T₀ ∈ r.otherTrees x) {it : RItem} (hit : it ∈ T₀.ritems) :
    Record.sideDual (r.clearGrown x) it.key it.sideCode = Record.sideDual (r.clearVertex x) it.key it.sideCode ∧
      T₀ ∈ (r.clearGrown x).rtrees ∧ T₀ ∈ (r.clearVertex x).rtrees := by
  have hTg : T₀ ∈ (r.clearGrown x).rtrees := otherTrees_sub K hs hS hd hT₀
  have hTv : T₀ ∈ (r.clearVertex x).rtrees := by
    rw [Record.clearVertex_rtrees hd]
    exact (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).mem_iff.mpr
      (List.mem_append_left _ hT₀)
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  refine ⟨?_, hTg, hTv⟩
  have hit' := hit
  rw [RTree.ritems_oatoms] at hit'
  obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hit'
  cases a₀ with
  | old it₀ inv₀ =>
    simp only [oldItem, Option.some.injEq] at e₀
    subst e₀
    rw [sideDual_of_atom hnd₀ hTg ha₀, sideDual_of_atom hS'.keysNodup hTv ha₀]
  | _ => simp [oldItem] at e₀

/-- **An occurrence at an item of an other tree is the same occurrence before and after the clearing.** -/
theorem other_block_iff {q κ c off : ℕ} {rev : Bool} (hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys) :
    Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev) ↔
      Record.WBlockAt Cat K (r.clearGrown x) q (.side κ c off rev) := by
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  have hws : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  -- the item of the occurrence is an item of an other tree
  have key : ∀ (r₁ r₂ : Record), (r₁.rtrees.flatMap RTree.keys).Nodup → r₁.program = r₂.program →
      (∀ it, it ∈ r₁.rtrees.flatMap RTree.ritems → it.key = κ → ∃ T₀ ∈ r.otherTrees x, it ∈ T₀.ritems) →
      (∀ T₀ ∈ r.otherTrees x, T₀ ∈ r₂.rtrees) →
      (∀ T₀ ∈ r.otherTrees x, ∀ it ∈ T₀.ritems, Record.sideDual r₁ it.key it.sideCode = Record.sideDual r₂ it.key it.sideCode) →
      Record.WBlockAt Cat K r₁ q (.side κ c off rev) → Record.WBlockAt Cat K r₂ q (.side κ c off rev) := by
    intro r₁ r₂ hnd₁ hp₁ hitems hsub hsd h
    obtain ⟨hkc, p', hp', hk⟩ := h
    obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hnd₁ hkc hp'
    obtain ⟨T₀, hT₀, hi₀⟩ := hitems _ (List.mem_flatMap.mpr ⟨T, hT, hiT⟩) rfl
    obtain ⟨h1, h2⟩ := tree_item_facts (hsub T₀ hT₀) hi₀
    have hsc : (⟨κ, codeSide c, p'⟩ : RItem).sideCode = c := sideCode_codeSide κ p' hc2
    rw [hsc] at h1
    refine ⟨h1, p', h2, ?_⟩
    have := hsd T₀ hT₀ _ hi₀
    simp only [hsc] at this
    rw [← this, ← hp₁]
    exact hk
  constructor
  · refine key _ _ hS'.keysNodup hws (fun it hit hk => ?_) (fun T₀ h => otherTrees_sub K hs hS hd h)
      (fun T₀ h it hit => ((other_item_facts K hs hS hd hS' h hit).1).symm)
    rcases (clearVertex_ritems hs hS hd).mp hit with h | h
    · obtain ⟨T₀, hT₀, hi₀⟩ := List.mem_flatMap.mp h
      exact ⟨T₀, hT₀, hi₀⟩
    · exfalso
      obtain ⟨c₀, hc₀, hi₀⟩ := List.mem_flatMap.mp h
      exact other_chain_keys K hs hS hd hκ (List.mem_flatMap.mpr ⟨c₀, hc₀, hk ▸ RTree.ritems_keys c₀ _ hi₀⟩)
  · refine key _ _ hnd₀ hws.symm (fun it hit hk => ?_) (fun T₀ h => ?_)
      (fun T₀ h it hit => (other_item_facts K hs hS hd hS' h hit).1)
    · obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
      rcases grown_tree_cases hs hT with rfl | hT'
      · exact (other_hub_keys K hs hS hκ (hk ▸ RTree.ritems_keys _ _ hiT)).elim
      · exact ⟨T, hT', hiT⟩
    · rw [Record.clearVertex_rtrees hd]
      exact (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).mem_iff.mpr
        (List.mem_append_left _ h)

omit hd hS' in
theorem grown_side_key {q κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K (r.clearGrown x) q (.side κ c off rev)) :
    κ ∈ (r.hubTree x).keys ∨ κ ∈ (r.otherTrees x).flatMap RTree.keys := by
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  obtain ⟨hkc, p', hp', -⟩ := hB
  obtain ⟨-, T, hT, hiT⟩ := occ_side_item hnd₀ hkc hp'
  rcases grown_tree_cases hs hT with rfl | hT'
  · exact .inl (RTree.ritems_keys _ _ hiT)
  · exact .inr (List.mem_flatMap.mpr ⟨T, hT', RTree.ritems_keys _ _ hiT⟩)

/-- **An occurrence at a side before the clearing goes forward to an occurrence.** -/
theorem grown_block_fwd (hF : Cat.FlatCat) {q : ℕ} (hq : q < r.program.length) {T : WBlock} (hTs : T.IsSide)
    (hT : Record.WBlockAt Cat K (r.clearGrown x) q T) :
    Record.WBlockAt Cat K (r.clearVertex x) q (r.cvBlkFwd Cat x ws T) := by
  cases T with
  | content => exact hTs.elim
  | side κ c off rev =>
    rcases grown_side_key Cat K hs hS hT with hκ | hκ
    · obtain ⟨itN, A₁, it, inv, A₂, htok, hk1, hk2, hkd⟩ := grown_hub_block Cat K hs hS hd hT hκ
      have e : (WBlock.side κ c off rev) = oldBlk r.freshKey it (off, rev) := by simp [oldBlk, hk1, hk2]
      rw [e, cvBlkFwd_atom Cat K hs hS hd htok]
      have := mem_atomOccs_of (Cat := Cat) ws q (a := PAtom.old it inv) (pb := (it.node, itemFlag it inv)) rfl hkd
        A₂ A₁ 0
      exact chain_block_of Cat K hs hS hd hF hS' htok hq (kd := (patomsFlen Cat ws A₁ + off, rev))
        (by simpa using this)
    · rw [cvBlkFwd_other Cat K hs hS hd hκ]
      exact (other_block_iff Cat K hs hS hd hS' hκ).mpr hT

theorem blk_seg' (hF : Cat.FlatCat) (hCup : ClearCupChains Cat K r x ws) {q : ℕ} (hq : q < r.program.length)
    (hpos : 0 < Record.itemLen Cat (r.clearGrown x) q) {itN : RItem} {Ch : List PAtom}
    (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev)) :
    Record.WChainLinked Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev)
      (r.cvBlkFwd Cat x ws (r.cvBlkBackS Cat K x ws q (.side itN.key itN.sideCode off rev))) := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem htok
  exact cvBlk_seg Cat K hs hS hd hF hS' hCup hq hpos pre.length pre itN Ch post e rfl off rev hB

/-- **At a new crossing of the chains the occurrences of its stack pair off.** -/
theorem blk_stack_end (hF : Cat.FlatCat) (hCup : ClearCupChains Cat K r x ws) {q : ℕ} (hq : q < r.program.length)
    (hpos : 0 < Record.itemLen Cat (r.clearGrown x) q) {k P : ℕ} {S : List CAtom} {L R : List PAtom}
    (hLt : (CTok.item ⟨k, some false, P⟩, L) ∈ r.hubTok x) (hRt : (CTok.item ⟨k, some true, P⟩, R) ∈ r.hubTok x)
    (hc : StackCtx Cat ws S L R) (hSO : StackOccs Cat ws q (some P) S) :
    r.BlkStackLk Cat K x ws q S R := by
  intro kd hkd T₁ T₂ ⟨hs1, hb1, hl1⟩ ⟨hs2, hb2, hl2⟩
  set Lq := Record.itemLen Cat (r.clearGrown x) q with hLq
  have hL0 : plusLen Cat ws q = Lq := grown_plusWord Cat K hS hd hq
  obtain ⟨hnS, hiff⟩ := hSO P rfl
  have hP : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) := (hiff kd).mpr hkd
  have hbd : kd.1 + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hP
  have hql : q < (r.clearVertex x).program.length := by
    rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
  have hBL := chain_block_of Cat K hs hS hd hF hS' hLt hq ((hubTok_occs Cat K hF hs hS hd hLt hq kd).mp hP)
  have hfl := portOccs_flip_mem hP
  simp only [Bool.not_true] at hfl
  set kdR : ℕ × Bool := (plusLen Cat ws P - kd.1 - plusLen Cat ws q, !kd.2) with hkdR
  have hBR := chain_block_of Cat K hs hS hd hF hS' hRt hq ((hubTok_occs Cat K hF hs hS hd hRt hq kdR).mp hfl)
  obtain ⟨hLl, hRl, hLb, hRb⟩ := hc
  have hIP : Record.itemLen Cat (r.clearVertex x) P = atomsFlen Cat ws S := by
    rw [← hubTok_flen Cat K hs hS hd hLt, hLl]
  have e₁ : r.cvBlkBackS Cat K x ws q
      (.side (⟨k, some false, P⟩ : RItem).key (⟨k, some false, P⟩ : RItem).sideCode kd.1 kd.2) = T₁ := by
    refine cvBlkBackS_eq Cat K hS hd hq hpos hs1 hb1 (fun p hp => ?_)
    obtain ⟨a, ha, hla⟩ := hl1 p hp
    have hr := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hBL (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
    rw [wLetter_side, cv_itemLen Cat hd] at hr ⊢
    have hm : occPos Lq kd p < atomsFlen Cat ws S := by rw [hnS]; unfold occPos; split <;> omega
    rw [hla, cvBack_chain_letter Cat K hs hS hd hS' hLt (by rw [hLb _ hm]; exact ha) (.inl hr)]
  have e₂ : r.cvBlkBackS Cat K x ws q
      (.side (⟨k, some true, P⟩ : RItem).key (⟨k, some true, P⟩ : RItem).sideCode kdR.1 kdR.2) = T₂ := by
    refine cvBlkBackS_eq Cat K hS hd hq hpos hs2 hb2 (fun p hp => ?_)
    obtain ⟨a, ha, hla⟩ := hl2 p hp
    have hr := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hBR (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
    rw [wLetter_side, cv_itemLen Cat hd] at hr ⊢
    have hm : occPos Lq kdR p = atomsFlen Cat ws S - 1 - occPos Lq kd p := by
      rw [hkdR, hnS]; unfold occPos; cases kd.2 <;> simp <;> omega
    rw [hm] at hr ⊢
    rw [hla, cvBack_chain_letter Cat K hs hS hd hS' hRt ha (.inl hr)]
  have hstep : Record.WStep Cat K (r.clearVertex x) q
      (.side (⟨k, some false, P⟩ : RItem).key (⟨k, some false, P⟩ : RItem).sideCode kd.1 kd.2)
      (.side (⟨k, some true, P⟩ : RItem).key (⟨k, some true, P⟩ : RItem).sideCode kdR.1 kdR.2) := by
    show ∀ p < Record.itemLen Cat (r.clearVertex x) q, Record.WJoin Cat K (r.clearVertex x)
      (Record.wLetter Cat (r.clearVertex x) q (.side k 0 kd.1 kd.2) p)
      (Record.wLetter Cat (r.clearVertex x) q (.side k 1 kdR.1 kdR.2) p)
    intro p hp
    rw [cv_itemLen Cat hd] at hp
    rw [wLetter_side, wLetter_side, cv_itemLen Cat hd]
    have hk' : occPos Lq kd p < Record.itemLen Cat (r.clearVertex x) P := by
      rw [hIP, hnS]; unfold occPos; split <;> omega
    have j := cvNew_cross_join Cat K hs hS hd hLt hk'
    have ha : Record.itemLen Cat (r.clearVertex x) P - 1 - occPos Lq kd p = occPos Lq kdR p := by
      rw [hIP, hnS, hkdR]; unfold occPos; cases kd.2 <;> simp <;> omega
    rw [ha] at j
    exact j
  have s1 := blk_seg' Cat K hs hS hd hS' hF hCup hq hpos hLt hBL
  have s2 := blk_seg' Cat K hs hS hd hS' hF hCup hq hpos hRt hBR
  rw [e₁] at s1
  rw [e₂] at s2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ s1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hBL, hBR, hstep⟩) s2)

/-- **At a readout leaf that absorbed a stack the occurrences of the stack pair off**, by its bends. -/
theorem blk_stack_absorb (hF : Cat.FlatCat) (hCup : ClearCupChains Cat K r x ws) {q : ℕ} (hq : q < r.program.length)
    (hpos : 0 < Record.itemLen Cat (r.clearGrown x) q) {k zN P z key d : ℕ} {S : List CAtom} {L R : List PAtom}
    (htok : (CTok.item ⟨k, none, zN⟩, L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R) ∈ r.hubTok x)
    (hmem : (k, zN, d + 1) ∈ Record.readoutItems (r.clearVertex x))
    (hqz : q + 2 < zN) (hzN : zN < ws.length) (hPz : P < zN - 2) (hzz : z < zN - 1)
    (h₁ : ws.getD zN .empty = .cat (zN - 1) P) (h₂ : ws.getD (zN - 1) .empty = .cat (zN - 2) z)
    (h₃ : ws.getD (zN - 2) .empty = .dual P)
    (hc : StackCtx Cat ws S L R) (hSO : StackOccs Cat ws q (some P) S) :
    r.BlkStackLk Cat K x ws q S R := by
  intro kd hkd T₁ T₂ ⟨hs1, hb1, hl1⟩ ⟨hs2, hb2, hl2⟩
  set Lq := Record.itemLen Cat (r.clearGrown x) q with hLq
  have hL0 : plusLen Cat ws q = Lq := grown_plusWord Cat K hS hd hq
  have hBw : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
  obtain ⟨hnS, hiff⟩ := hSO P rfl
  have hP : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) := (hiff kd).mpr hkd
  have hbd : kd.1 + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hP
  have hql : q < (r.clearVertex x).program.length := by
    rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
  have hqw : q < ws.length := by omega
  obtain ⟨l₁, l₂, l₃⟩ := readout_plusLens (Cat := Cat) hzN hPz hzz h₁ h₂ h₃
  have hz : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws zN, false) := by
    rw [occ_cat_false hF hBw hzN hqw (by omega) h₁]
    refine .inl ?_
    rw [occ_cat_false hF hBw (by omega) hqw (by omega) h₂]
    refine .inl ?_
    rw [occ_dual_false hF hBw (by omega) hqw (by omega) h₃]
    exact hP
  have hLq0 : 0 < plusLen Cat ws q := by rw [hL0]; exact hpos
  obtain ⟨hzR, hbR⟩ := readout_mirror_near hF hBw hqz hzN hPz hzz h₁ h₂ h₃ hLq0 hz (by omega)
  set kdR : ℕ × Bool := (plusLen Cat ws (zN - 1) + plusLen Cat ws P - kd.1 - plusLen Cat ws q, !kd.2) with hkdR
  have hBL := chain_block_of Cat K hs hS hd hF hS' htok hq ((hubTok_occs Cat K hF hs hS hd htok hq kd).mp hz)
  have hBR := chain_block_of Cat K hs hS hd hF hS' htok hq ((hubTok_occs Cat K hF hs hS hd htok hq kdR).mp hzR)
  obtain ⟨hLl, hRl, hLb, hRb⟩ := hc
  have hzw : z < ws.length := by omega
  have hPw : P < ws.length := by omega
  have hmz : (PAtom.old ⟨key, none, z⟩ false).flen Cat ws = plusLen Cat ws z := flen_old_read Cat ws key z hzw
  have e₁ : r.cvBlkBackS Cat K x ws q
      (.side (⟨k, none, zN⟩ : RItem).key (⟨k, none, zN⟩ : RItem).sideCode kd.1 kd.2) = T₁ := by
    refine cvBlkBackS_eq Cat K hS hd hq hpos hs1 hb1 (fun p hp => ?_)
    obtain ⟨a, ha, hla⟩ := hl1 p hp
    have hr := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hBL (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
    rw [wLetter_side, cv_itemLen Cat hd] at hr ⊢
    have hm : occPos Lq kd p < atomsFlen Cat ws S := by rw [hnS]; unfold occPos; split <;> omega
    have hb : backL Cat ws (L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R) (occPos Lq kd p) = some a := by
      rw [List.append_assoc, backL_append, hLl, if_pos hm, hLb _ hm, ha]
    rw [hla, cvBack_chain_letter Cat K hs hS hd hS' htok hb (.inl hr)]
  have e₂ : r.cvBlkBackS Cat K x ws q
      (.side (⟨k, none, zN⟩ : RItem).key (⟨k, none, zN⟩ : RItem).sideCode kdR.1 kdR.2) = T₂ := by
    refine cvBlkBackS_eq Cat K hS hd hq hpos hs2 hb2 (fun p hp => ?_)
    obtain ⟨a, ha, hla⟩ := hl2 p hp
    have hr := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hBR (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
    rw [wLetter_side, cv_itemLen Cat hd] at hr ⊢
    have hb : backL Cat ws (L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R) (occPos Lq kdR p) = some a := by
      rw [backL_append, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hLl, hmz,
        if_neg (by rw [hkdR]; unfold occPos; cases kd.2 <;> simp <;> omega), ← ha]
      congr 1
      rw [hkdR]; unfold occPos; cases kd.2 <;> simp <;> omega
    rw [hla, cvBack_chain_letter Cat K hs hS hd hS' htok hb (.inl hr)]
  have hprog := Record.clearVertex_program hd
  have hIl : ∀ X, X < ws.length → Record.itemLen Cat (r.clearVertex x) X = plusLen Cat ws X := by
    intro X hX; rw [Record.itemLen, hprog, flatW_word_length Cat ws hX]
  have hn₁' : nodeAt (r.clearVertex x).program zN = .cat (zN - 1) P := by rw [hprog]; exact h₁
  have hn₂' : nodeAt (r.clearVertex x).program (zN - 1) = .cat (zN - 2) z := by rw [hprog]; exact h₂
  have hstep : Record.WStep Cat K (r.clearVertex x) q
      (.side (⟨k, none, zN⟩ : RItem).key (⟨k, none, zN⟩ : RItem).sideCode kd.1 kd.2)
      (.side (⟨k, none, zN⟩ : RItem).key (⟨k, none, zN⟩ : RItem).sideCode kdR.1 kdR.2) := by
    show ∀ p < Record.itemLen Cat (r.clearVertex x) q, Record.WJoin Cat K (r.clearVertex x)
      (Record.wLetter Cat (r.clearVertex x) q (.side k 2 kd.1 kd.2) p)
      (Record.wLetter Cat (r.clearVertex x) q (.side k 2 kdR.1 kdR.2) p)
    intro p hp
    rw [cv_itemLen Cat hd] at hp
    rw [wLetter_side, wLetter_side, cv_itemLen Cat hd]
    refine ⟨rfl, .inr ⟨zN, d + 1, hmem, rfl, rfl, ?_⟩⟩
    rw [readoutPairs_absorb Cat _ hn₁' hn₂', hIl P hPw, hIl (zN - 2) (by omega), hIl z hzw]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨occPos Lq kd p, List.mem_range.mpr ?_, ?_⟩)
    · unfold occPos; split <;> omega
    · rw [hkdR, Prod.mk.injEq]; refine ⟨rfl, ?_⟩; unfold occPos; cases kd.2 <;> simp <;> omega
  have s1 := blk_seg' Cat K hs hS hd hS' hF hCup hq hpos htok hBL
  have s2 := blk_seg' Cat K hs hS hd hS' hF hCup hq hpos htok hBR
  rw [e₁] at s1
  rw [e₂] at s2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ s1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hBL, hBR, hstep⟩) s2)

/-- **The bends of a readout leaf of no stack go forward to steps.** -/
theorem blk_read_plain (hF : Cat.FlatCat) {q : ℕ} (hq : q < r.program.length) {key z d : ℕ}
    (htok : (CTok.item ⟨key, none, z⟩, [PAtom.old ⟨key, none, z⟩ false]) ∈ r.hubTok x)
    (hmem : (key, z, d) ∈ Record.readoutItems (r.clearVertex x)) (hκ : key < r.freshKey) :
    r.BlkReadLk Cat K x ws q [(key, z, d)] := by
  intro key' p' d' he kd₁ kd₂ hb1 hb2 hpairs
  simp only [List.mem_singleton, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have htok' : (CTok.item ⟨key', none, p'⟩, [] ++ PAtom.old ⟨key', none, p'⟩ false :: []) ∈ r.hubTok x := htok
  have f₁ := cvBlkFwd_atom Cat K hs hS hd htok' kd₁
  have f₂ := cvBlkFwd_atom Cat K hs hS hd htok' kd₂
  rw [oldBlk_readout hκ] at f₁ f₂
  have hB1 := grown_block_fwd Cat K hs hS hd hS' hF hq (T := WBlock.side key' 2 kd₁.1 kd₁.2) trivial hb1
  have hB2 := grown_block_fwd Cat K hs hS hd hS' hF hq (T := WBlock.side key' 2 kd₂.1 kd₂.2) trivial hb2
  rw [f₁] at hB1 ⊢
  rw [f₂] at hB2 ⊢
  simp only [patomsFlen_nil, Nat.zero_add] at hB1 hB2 ⊢
  refine Relation.EqvGen.rel _ _ ⟨hB1, hB2, ?_⟩
  show ∀ i < Record.itemLen Cat (r.clearVertex x) q, Record.WJoin Cat K (r.clearVertex x)
    (Record.wLetter Cat (r.clearVertex x) q (.side key' 2 kd₁.1 kd₁.2) i)
    (Record.wLetter Cat (r.clearVertex x) q (.side key' 2 kd₂.1 kd₂.2) i)
  intro i hi
  rw [cv_itemLen Cat hd] at hi
  rw [wLetter_side, wLetter_side, cv_itemLen Cat hd]
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  exact ⟨rfl, .inr ⟨p', d', hmem, rfl, rfl, by rw [readoutPairs_congr Cat hprog]; exact hpairs i hi⟩⟩

/-- **The bends of a readout leaf that absorbed a stack go forward to steps.** -/
theorem blk_read_absorb (hF : Cat.FlatCat) {q : ℕ} (hq : q < r.program.length) {k zN P key z d : ℕ}
    {L R : List PAtom} (htok : (CTok.item ⟨k, none, zN⟩, L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R) ∈ r.hubTok x)
    (hmem : (k, zN, d + 1) ∈ Record.readoutItems (r.clearVertex x)) (hκ : key < r.freshKey)
    (h₁ : nodeAt (r.clearVertex x).program zN = .cat (zN - 1) P)
    (h₂ : nodeAt (r.clearVertex x).program (zN - 1) = .cat (zN - 2) z)
    (hlen : Record.itemLen Cat (r.clearVertex x) (zN - 2) = patomsFlen Cat ws L) :
    r.BlkReadLk Cat K x ws q [(key, z, d)] := by
  intro key' p' d' he kd₁ kd₂ hb1 hb2 hpairs
  simp only [List.mem_singleton, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have htok' : (CTok.item ⟨k, none, zN⟩, L ++ PAtom.old ⟨key', none, p'⟩ false :: R) ∈ r.hubTok x := by
    simpa using htok
  have f₁ := cvBlkFwd_atom Cat K hs hS hd htok' kd₁
  have f₂ := cvBlkFwd_atom Cat K hs hS hd htok' kd₂
  rw [oldBlk_readout hκ] at f₁ f₂
  have hB1 := grown_block_fwd Cat K hs hS hd hS' hF hq (T := WBlock.side key' 2 kd₁.1 kd₁.2) trivial hb1
  have hB2 := grown_block_fwd Cat K hs hS hd hS' hF hq (T := WBlock.side key' 2 kd₂.1 kd₂.2) trivial hb2
  rw [f₁] at hB1 ⊢
  rw [f₂] at hB2 ⊢
  refine Relation.EqvGen.rel _ _ ⟨hB1, hB2, ?_⟩
  show ∀ i < Record.itemLen Cat (r.clearVertex x) q, Record.WJoin Cat K (r.clearVertex x)
    (Record.wLetter Cat (r.clearVertex x) q (.side k 2 (patomsFlen Cat ws L + kd₁.1) kd₁.2) i)
    (Record.wLetter Cat (r.clearVertex x) q (.side k 2 (patomsFlen Cat ws L + kd₂.1) kd₂.2) i)
  intro i hi
  rw [cv_itemLen Cat hd] at hi
  rw [wLetter_side, wLetter_side, cv_itemLen Cat hd]
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  refine ⟨rfl, .inr ⟨zN, d' + 1, hmem, rfl, rfl, ?_⟩⟩
  rw [readoutPairs_absorb Cat _ h₁ h₂, hlen]
  refine List.mem_append_right _ (List.mem_map.mpr ⟨_, by rw [readoutPairs_congr Cat hprog]; exact hpairs i hi, ?_⟩)
  simp only [Prod.mk.injEq]
  unfold occPos; constructor <;> split <;> omega

section Induction

variable (hF : Cat.FlatCat) (hCup : ClearCupChains Cat K r x ws) {q : ℕ} (hq : q < r.program.length)
  (hpos : 0 < Record.itemLen Cat (r.clearGrown x) q)
include hF hCup hq hpos

mutual
/-- **The occurrences below a stack, forward** (see the head of the file). -/
theorem RTree.blk_fwd : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, ws = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) → (acc = none → S = []) →
    q < s.1.length → StackOccs Cat ws q acc S →
    atomsWord ws S = WordNode.dualWord (accWord ws acc) → StackCtx Cat ws S L R →
    (∀ tk ∈ t.ptoks S L R acc s, tk ∈ r.hubTok x) → (∀ c ∈ (t.bare acc s).1, c ∈ ch) →
    (∀ b ∈ t.oatoms, b ∈ (r.cvTree x).oatoms) → (∀ e ∈ t.readoutsKND, e.1 < r.freshKey) →
    r.BlkStackLk Cat K x ws q S R ∧ r.BlkCrossLk Cat K x ws q t.oatoms ∧ r.BlkReadLk Cat K x ws q t.readoutsKND
  | .equality .nil, none, s, S, L, R, _, _, _, _, _, hS0, _, _, _, _, _, _, _, _ => by
    obtain rfl := hS0 rfl
    refine ⟨fun kd hkd => by simp [catomOccs] at hkd, ?_, ?_⟩
    · intro _ _ _ h; simp [RTree.oatoms, RForest.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND, RForest.readoutsKND] at h
  | .equality .nil, some P, s, S, L, R, _, _, _, _, _, _, _, hSO, _, hc, hT, _, _, _ => by
    have hL : (CTok.item ⟨s.2, some false, P⟩, L) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    have hR : (CTok.item ⟨s.2, some true, P⟩, R) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    refine ⟨blk_stack_end Cat K hs hS hd hS' hF hCup hq hpos hL hR hc hSO, ?_, ?_⟩
    · intro _ _ _ h; simp [RTree.oatoms, RForest.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND, RForest.readoutsKND] at h
  | .equality (.cons t rest), acc, s, S, L, R, hB, hn, hacc, hW, hLR, hS0, hqs, hSO, wS, hc, hT, hch, hoa, hro => by
    rw [RTree.bare_equality_cons] at hW hch
    rw [RTree.ptoks] at hT
    exact RForest.blk_fwd (.cons t rest) acc s S L R (fun h => by cases h) hB hn hacc hW hLR hS0 hqs hSO wS hc hT
      hch (fun b hb => hoa b (by rw [RTree.oatoms]; exact hb)) (fun e he => hro e (by rw [RTree.readoutsKND]; exact he))
  | .crossing key p inv c, acc, s, S, L, R, hB, hn, hacc, hW, _, hS0, hqs, hSO, wS, hc, hT, hch, hoa, hro => by
    have hBw : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
    obtain ⟨hpe, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW hch
    have hcx := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, ws = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hcx.2.1
    have hW₀ : ∃ more, ws = s.1 ++ more := ext_trans hW₁ hpe
    have ePn : ws.word (pushNode s.1 acc p inv).1 = crossWord ws p inv ++ accWord ws acc := by
      rw [word_ext hW₁ hlt, hw, accWord_ext hW₀ hacc]
      simp [crossWord, word_ext hW₀ hn.1]
    have wS' : atomsWord ws (S ++ [.old ⟨key, some false, p⟩ inv]) =
        WordNode.dualWord (accWord ws (some (pushNode s.1 acc p inv).1)) := by
      rw [atomsWord_append, wS]
      simp only [accWord, ePn, WordNode.dualWord_append, atomsWord, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, CAtom.word, itemWordS_near]
    have hSO' := stackOccs_cross hF hBw key p inv hqs hn.1 hacc hW₁ hS0 hSO
    rw [RTree.ptoks] at hT
    obtain ⟨h₁, h₂, h₃⟩ := RTree.blk_fwd c _ _ _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2)
      (fun P hP => by cases hP; exact hlt) hW (fun h => by cases h) (fun h => by cases h) (by simp only; omega) hSO' wS'
      (hc.cross key p inv) hT hch (fun b hb => hoa b (by simp [RTree.oatoms, hb]))
      (fun e he => hro e (by simpa [RTree.readoutsKND] using he))
    set n := atomsFlen Cat ws S with hndef
    set c₀ := (Cat.flatW (ws.word p)).length with hc₀def
    have hc₀ : (CAtom.old ⟨key, some false, p⟩ inv).flen Cat ws = c₀ := flen_old_side Cat ws key p false inv
    have pf₁ : (PAtom.old ⟨key, some true, p⟩ inv).flen Cat ws = c₀ := flen_old_side Cat ws key p true inv
    have hS'n : atomsFlen Cat ws (S ++ [.old ⟨key, some false, p⟩ inv]) = n + c₀ := by
      rw [atomsFlen_append, atomsFlen_cons, atomsFlen_nil, hc₀, Nat.add_zero]
    have hloc : ∀ m, locateA Cat ws (S ++ [.old ⟨key, some false, p⟩ inv]) m =
        if m < n then locateA Cat ws S m else
          (if m - n < c₀ then some (⟨key, some false, p⟩, inv, m - n) else none) := by
      intro m
      rw [locateA_append]
      by_cases hm : m < n
      · simp [hm, n]
      · simp only [hm, ↓reduceIte, n, locateA, hc₀]
    have hRb : ∀ k, backL Cat ws ([.old ⟨key, some true, p⟩ inv] ++ R) k =
        if k < c₀ then some (⟨key, some true, p⟩, inv, k) else backL Cat ws R (k - c₀) := by
      intro k
      rw [backL_append, patomsFlen_cons, patomsFlen_nil, pf₁, Nat.add_zero]
      by_cases hk : k < c₀
      · rw [if_pos hk, if_pos hk, backL_single Cat ws _ (by rw [pf₁]; exact hk)]; rfl
      · rw [if_neg hk, if_neg hk]
    have hpw : p < ws.length := by obtain ⟨m, hm⟩ := hW₀; rw [hm, List.length_append]; have := hn.1; omega
    have hc₀' : c₀ = plusLen Cat ws p := flatW_word_length Cat ws hpw
    set Lq := Record.itemLen Cat (r.clearGrown x) q with hLqdef
    have hL0 : plusLen Cat ws q = Lq := grown_plusWord Cat K hS hd hq
    refine ⟨?_, ?_, h₃⟩
    · intro kd hkd T₁ T₂ ⟨hs1, hb1, hl1⟩ ⟨hs2, hb2, hl2⟩
      have hbd : kd.1 + Lq ≤ n := by
        cases acc with
        | none => rw [hS0 rfl] at hkd; simp [catomOccs] at hkd
        | some P₀ =>
          obtain ⟨hnS, hiff⟩ := hSO P₀ rfl
          have h' : kd.1 + plusLen Cat ws q ≤ plusLen Cat ws P₀ := plusOcc_bound Cat ((hiff kd).mpr hkd)
          omega
      refine h₁ kd ((mem_catomOccs_append Cat ws q S _ kd).mpr (.inl hkd)) T₁ T₂ ⟨hs1, hb1, fun pp hp => ?_⟩
        ⟨hs2, hb2, fun pp hp => ?_⟩
      · obtain ⟨a, ha, hla⟩ := hl1 pp hp
        refine ⟨a, ?_, hla⟩
        rw [hloc, if_pos (by unfold occPos; split <;> omega)]; exact ha
      · obtain ⟨a, ha, hla⟩ := hl2 pp hp
        refine ⟨a, ?_, hla⟩
        rw [hS'n, hRb, if_neg (by unfold occPos; split <;> omega)]
        rw [show n + c₀ - 1 - occPos Lq kd pp - c₀ = n - 1 - occPos Lq kd pp by unfold occPos; split <;> omega]
        exact ha
    · intro key' p' inv' hmem kd' hkd'
      simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with h | h | h
      · simp only [CAtom.old.injEq, RItem.mk.injEq] at h
        obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
        have hb' : kd'.1 + plusLen Cat ws q ≤ plusLen Cat ws p' := plusOcc_bound Cat hkd'
        have hfl := portOccs_flip_mem hkd'
        rw [Bool.not_not] at hfl
        refine h₁ (n + kd'.1, kd'.2) ?_ _ _ ⟨trivial, ?_, fun pp hp => ?_⟩ ⟨trivial, ?_, fun pp hp => ?_⟩
        · rw [mem_catomOccs_append Cat ws q S _ _]
          refine .inr ⟨by simp only; omega, ?_⟩
          rw [mem_catomOccs_single Cat ws q p' (!inv') rfl, ← hndef, Nat.add_sub_cancel_left]
          exact hkd'
        · exact grown_old_block Cat K hs hS hd (hoa _ (by simp [RTree.oatoms])) hkd'
        · refine ⟨(⟨key', some false, p'⟩, inv', occPos Lq kd' pp), ?_, rfl⟩
          rw [hloc, if_neg (by unfold occPos; simp only; split <;> omega),
            if_pos (by unfold occPos; simp only; split <;> omega)]
          simp only [Option.some.injEq, Prod.mk.injEq, true_and]
          unfold occPos; simp only; split <;> omega
        · exact grown_old_block Cat K hs hS hd (hoa _ (by simp [RTree.oatoms])) hfl
        · refine ⟨(⟨key', some true, p'⟩, inv', occPos Lq (plusLen Cat ws p' - kd'.1 - plusLen Cat ws q, !kd'.2) pp),
            ?_, rfl⟩
          rw [hS'n, hRb, if_pos (by unfold occPos; simp only; split <;> omega)]
          simp only [Option.some.injEq, Prod.mk.injEq, true_and]
          unfold occPos; simp only; cases kd'.2 <;> simp <;> omega
      · exact h₂ key' p' inv' h kd' hkd'
      · simp at h
  | .readout key k z d, none, s, S, L, R, _, _, _, _, _, hS0, _, _, _, _, hT, hch, _, hro => by
    obtain rfl := hS0 rfl
    have htok : (CTok.item ⟨key, none, z⟩, [PAtom.old ⟨key, none, z⟩ false]) ∈ r.hubTok x :=
      hT _ (by simp [RTree.ptoks])
    have hmem : (key, z, d) ∈ Record.readoutItems (r.clearVertex x) :=
      clearVertex_readout_mem hd hs.hub_lt
        (List.mem_flatMap.mpr ⟨_, hch (.readout key k z d) (by simp [RTree.bare]), by simp [RTree.readoutsKND]⟩)
    refine ⟨fun kd hkd => by simp [catomOccs] at hkd, ?_,
      blk_read_plain Cat K hs hS hd hS' hF hq htok hmem (hro (key, z, d) (by simp [RTree.readoutsKND]))⟩
    intro _ _ _ h; simp [RTree.oatoms] at h
  | .readout key k z d, some P, s, S, L, R, hB, hn, hacc, hW, _, _, hqs, hSO, wS, hc, hT, hch, _, hro => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    simp only [RTree.bare] at hW hch
    have hprog := Record.clearVertex_program hd
    have hlen₀ : s.1.length + 2 < ws.length := by
      obtain ⟨m, hm⟩ := hW; rw [hm]; simp [absorbNodes]
    have g₁ : nodeAt ws (s.1.length + 2) = .cat (s.1.length + 2 - 1) P := by
      rw [nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
    have g₂ : nodeAt ws (s.1.length + 2 - 1) = .cat (s.1.length + 2 - 2) z := by
      rw [show s.1.length + 2 - 1 = s.1.length + 1 by omega, nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
    have g₃ : nodeAt ws (s.1.length + 2 - 2) = .dual P := by
      rw [show s.1.length + 2 - 2 = s.1.length by omega, nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
    have htok : (CTok.item ⟨s.2, none, s.1.length + 2⟩, L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R) ∈ r.hubTok x :=
      hT _ (by simp [RTree.ptoks])
    have hmem : (s.2, s.1.length + 2, d + 1) ∈ Record.readoutItems (r.clearVertex x) :=
      clearVertex_readout_mem hd hs.hub_lt
        (List.mem_flatMap.mpr ⟨_, hch _ (List.mem_singleton_self _), by simp [RTree.readoutsKND]⟩)
    refine ⟨blk_stack_absorb Cat K hs hS hd hS' hF hCup hq hpos htok hmem (by omega) hlen₀ (by omega) (by omega)
      g₁ g₂ g₃ hc hSO, ?_, ?_⟩
    · intro _ _ _ h; simp [RTree.oatoms] at h
    · refine blk_read_absorb Cat K hs hS hd hS' hF hq htok hmem (hro (key, z, d) (by simp [RTree.readoutsKND]))
        (by rw [hprog]; exact g₁) (by rw [hprog]; exact g₂) ?_
      have g₃' : nodeAt ws s.1.length = .dual P := by
        have := g₃; rw [show s.1.length + 2 - 2 = s.1.length by omega] at this; exact this
      rw [Record.itemLen, hprog, show s.1.length + 2 - 2 = s.1.length by omega, word_dual_of g₃' hP,
        flatW_dualWord_length, hc.1, atomsFlen, wS, accWord, flatW_dualWord_length]
  | .corner cn, none, s, S, L, R, _, _, _, _, _, hS0, _, _, _, _, _, _, _, _ => by
    obtain rfl := hS0 rfl
    refine ⟨fun kd hkd => by simp [catomOccs] at hkd, ?_, ?_⟩
    · intro _ _ _ h; simp [RTree.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND] at h
  | .corner cn, some P, s, S, L, R, _, _, _, _, _, _, _, hSO, _, hc, hT, _, _, _ => by
    have hL : (CTok.item ⟨s.2, some false, P⟩, L) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    have hR : (CTok.item ⟨s.2, some true, P⟩, R) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    refine ⟨blk_stack_end Cat K hs hS hd hS' hF hCup hq hpos hL hR hc hSO, ?_, ?_⟩
    · intro _ _ _ h; simp [RTree.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND] at h

theorem RForest.blk_fwd : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    cs ≠ .nil → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, ws = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) → (acc = none → S = []) →
    q < s.1.length → StackOccs Cat ws q acc S →
    atomsWord ws S = WordNode.dualWord (accWord ws acc) → StackCtx Cat ws S L R →
    (∀ tk ∈ cs.ptoks S L R acc s, tk ∈ r.hubTok x) → (∀ c ∈ (cs.bare acc s).1, c ∈ ch) →
    (∀ b ∈ cs.oatoms, b ∈ (r.cvTree x).oatoms) → (∀ e ∈ cs.readoutsKND, e.1 < r.freshKey) →
    r.BlkStackLk Cat K x ws q S R ∧ r.BlkCrossLk Cat K x ws q cs.oatoms ∧ r.BlkReadLk Cat K x ws q cs.readoutsKND
  | .nil, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, S, L, R, _, hB, hn, hacc, hW, hLR, hS0, hqs, hSO, wS, hc, hT, hch, hoa, hro => by
    rw [RForest.bare_cons] at hW hch
    simp only [RForest.bare, List.append_nil] at hW hch
    rw [RForest.ptoks] at hT
    obtain ⟨h₁, h₂, h₃⟩ := RTree.blk_fwd t acc s S L R hB hn.1 hacc hW hLR hS0 hqs hSO wS hc hT hch
      (fun b hb => hoa b (by simpa [RForest.oatoms] using hb))
      (fun e he => hro e (by simpa [RForest.readoutsKND] using he))
    refine ⟨h₁, ?_, ?_⟩
    · intro key p inv h; exact h₂ key p inv (by simpa [RForest.oatoms] using h)
    · intro key p d h; exact h₃ key p d (by simpa [RForest.readoutsKND] using h)
  | .cons t (.cons t' rest), acc, s, S, L, R, _, hB, hn, hacc, hW, hLR, hS0, hqs, hSO, wS, hc, hT, hch, hoa, hro => by
    rw [RForest.bare_cons] at hW hch
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, ws = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    have hW₀ : ∃ more, ws = s.1 ++ more := ext_trans hWt hm₁
    have hcA : StackCtx Cat ws S L (cupHalfA S acc) := by
      cases acc with
      | none =>
        have h0 : atomsFlen Cat ws S = 0 := by
          rw [atomsFlen, wS]; simp [accWord, WordNode.dualWord, PlusCatalogue.flatW]
        obtain ⟨rfl, rfl⟩ := hLR rfl
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, cupHalfA, patomsFlen_nil]
      | some Q => exact hc.halfA (by rw [wS, accWord, word_ext hW₀ (hacc Q rfl)])
    have hcB : StackCtx Cat ws S (cupHalfB S acc) R := by
      cases acc with
      | none =>
        have h0 : atomsFlen Cat ws S = 0 := by
          rw [atomsFlen, wS]; simp [accWord, WordNode.dualWord, PlusCatalogue.flatW]
        obtain ⟨rfl, rfl⟩ := hLR rfl
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, cupHalfB, patomsFlen_nil]
      | some Q => exact hc.halfB (by rw [wS, accWord, word_ext hW₀ (hacc Q rfl)])
    rw [RForest.ptoks] at hT
    obtain ⟨-, a₂, a₃⟩ := RTree.blk_fwd t acc s S L _ hB hn.1 hacc hWt (fun h => ⟨(hLR h).1, by subst h; rfl⟩)
      hS0 hqs hSO wS hcA (fun tk h => hT tk (List.mem_append_left _ h)) (fun c h => hch c (List.mem_append_left _ h))
      (fun b hb => hoa b (by rw [RForest.oatoms]; exact List.mem_append_left _ hb))
      (fun e he => hro e (by rw [RForest.readoutsKND]; exact List.mem_append_left _ he))
    obtain ⟨b₁, b₂, b₃⟩ := RForest.blk_fwd (.cons t' rest) acc (t.bare acc s).2 S _ R (fun h => by cases h) hB₁
      (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW
      (fun h => ⟨by subst h; rfl, (hLR h).2⟩) hS0 (by omega) hSO wS hcB
      (fun tk h => hT tk (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      (fun c h => hch c (List.mem_append_right _ h))
      (fun b hb => hoa b (by rw [RForest.oatoms]; exact List.mem_append_right _ hb))
      (fun e he => hro e (by rw [RForest.readoutsKND]; exact List.mem_append_right _ he))
    refine ⟨b₁, ?_, ?_⟩
    · intro key p inv h kd hkd
      rw [RForest.oatoms, List.mem_append] at h
      rcases h with h | h
      · exact a₂ key p inv h kd hkd
      · exact b₂ key p inv h kd hkd
    · intro key p d h
      rw [RForest.readoutsKND, List.mem_append] at h
      rcases h with h | h
      · exact a₃ key p d h
      · exact b₃ key p d h
end

/-- **The crossings and the readout leaves of the re-rooted tree, forward, as occurrences.** -/
theorem blk_cvTree :
    r.BlkCrossLk Cat K x ws q (r.cvTree x).oatoms ∧ r.BlkReadLk Cat K x ws q (r.cvTree x).readoutsKND := by
  obtain ⟨-, hch, -, hws⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  obtain ⟨-, h₂, h₃⟩ := RTree.blk_fwd Cat K hs hS hd hS' hF hCup hq hpos (r.cvTree x) none r.cvState [] [] []
    hS.backward hn (fun _ h => by cases h) ⟨[], by rw [hws]; simp⟩ (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) hq
    (fun _ h => by cases h) (by simp [atomsWord, accWord, WordNode.dualWord]) (StackCtx.nil Cat _) (fun tk h => h)
    (fun c h => by rw [hch]; exact h) (fun b hb => hb)
    (fun e he => (hub_readout_grown hs hS hd (cvTree_readout_hub hs hS hd he)).2)
  exact ⟨h₂, h₃⟩

/-- **The near side of a crossing of the re-rooted tree and the occurrence at its far side with the mirrored first
letter go forward to one chain.** -/
theorem hub_cross_near {itN : RItem} {A₁ A₂ : List PAtom} {k p : ℕ} {inv : Bool}
    (htok : (CTok.item itN, A₁ ++ PAtom.old ⟨k, some false, p⟩ inv :: A₂) ∈ r.hubTok x) {kd : ℕ × Bool}
    (hkd : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, !inv)) {o' : ℕ} {b' : Bool}
    (hT : Record.WBlockAt Cat K (r.clearGrown x) q
      (.side (RItem.unren r.freshKey ⟨k, some true, p⟩).key (RItem.unren r.freshKey ⟨k, some true, p⟩).sideCode o' b'))
    (hfirst : Record.wLetter Cat (r.clearGrown x) q
        (.side (RItem.unren r.freshKey ⟨k, some true, p⟩).key (RItem.unren r.freshKey ⟨k, some true, p⟩).sideCode o' b') 0 =
      Record.wLetter Cat (r.clearGrown x) q (oldBlk r.freshKey ⟨k, some true, p⟩
        (plusLen Cat ws p - kd.1 - plusLen Cat ws q, !kd.2)) 0) :
    Record.WChainLinked Cat K (r.clearVertex x) q (r.cvBlkFwd Cat x ws (oldBlk r.freshKey ⟨k, some false, p⟩ kd))
      (r.cvBlkFwd Cat x ws (.side (RItem.unren r.freshKey ⟨k, some true, p⟩).key
        (RItem.unren r.freshKey ⟨k, some true, p⟩).sideCode o' b')) := by
  have hmem := hub_old_mem K hs hS hd htok (it := ⟨k, some false, p⟩) (inv := inv) (by simp)
  have l := (blk_cvTree Cat K hs hS hd hS' hF hCup hq hpos).1 k p inv hmem kd hkd
  have hfl := portOccs_flip_mem hkd
  rw [Bool.not_not] at hfl
  have hfar := grown_old_block Cat K hs hS hd (RTree.oatoms_near_far _ hmem) (q := q) hfl
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  have hq0 : q < (r.clearGrown x).program.length := by
    rw [Record.clearGrown_program_eq hd]; exact cv_ws_len K hS hd hq
  obtain ⟨e1, e2⟩ := side_block_unique Cat K hnd₀ hq0 hpos hT hfar hfirst
  rw [e1, e2]
  exact l

/-- **A step between the two sides of a crossing of the tree of the vertex goes forward to a chain.** -/
theorem hub_cross_blk {κ o o' : ℕ} {b b' : Bool} (hκ : κ ∈ (r.hubTree x).keys)
    (h₁ : Record.WBlockAt Cat K (r.clearGrown x) q (.side κ 0 o b))
    (h₂ : Record.WBlockAt Cat K (r.clearGrown x) q (.side κ 1 o' b'))
    (hst : Record.WStep Cat K (r.clearGrown x) q (.side κ 0 o b) (.side κ 1 o' b')) :
    Record.WChainLinked Cat K (r.clearVertex x) q (r.cvBlkFwd Cat x ws (.side κ 0 o b))
      (r.cvBlkFwd Cat x ws (.side κ 1 o' b')) := by
  set Lq := Record.itemLen Cat (r.clearGrown x) q with hLqdef
  have hL0 : plusLen Cat ws q = Lq := grown_plusWord Cat K hS hd hq
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  have hext : r.program.length ≤ ws.length := by
    obtain ⟨-, m, hm⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
    rw [hm, List.length_append]; omega
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  -- the crossing of the step
  have j := hst 0 hpos
  rw [wLetter_side, wLetter_side] at j
  obtain ⟨-, ⟨p₁, hp₁, -, -, hk₁, hk₂⟩ | ⟨p₁, d₁, -, h0, -⟩⟩ := j
  swap; · cases h0
  -- the mirrored first letters
  have hmir : ∀ (p : ℕ), Record.itemLen Cat (r.clearGrown x) p₁ = plusLen Cat ws p →
      occPos Lq (o', b') 0 = plusLen Cat ws p - 1 - occPos Lq (o, b) 0 := by
    intro p hp
    rw [← hp]
    unfold occPos
    simp only at hk₁ hk₂ ⊢
    exact hk₂
  obtain ⟨itN, A₁, it, inv, A₂, htok, hk1, hk2, hkd⟩ := grown_hub_block Cat K hs hS hd h₁ hκ
  have hmem := hub_old_mem K hs hS hd htok (it := it) (inv := inv) (by simp)
  have hnode : (κ, it.node) ∈ Record.crossingItems (r.clearGrown x) := by
    have hu := cvTree_unren_mem hs hS hmem rfl (fun c h => by cases h)
    obtain ⟨inv₃, e₃⟩ : ∃ inv₃, CAtom.unren r.freshKey (.old it inv) = .old (it.unren r.freshKey) inv₃ := by
      by_cases hb : r.freshKey ≤ it.key
      · exact ⟨!inv, by simp [CAtom.unren, hb]⟩
      · exact ⟨inv, by simp [CAtom.unren, RItem.unren, hb]⟩
    rw [e₃] at hu
    have hT : r.hubTree x ∈ (r.clearGrown x).rtrees := by rw [Record.clearGrown_rtrees]; exact hubTree_mem hs
    have := (tree_item_facts hT (mem_oatoms_ritems hu)).2
    rw [hk1, RItem.unren_node] at this
    rcases this with h | ⟨d, h⟩
    · exact h
    · exact (( items_key_unique hnd₀).2 κ p₁ it.node d hp₁ h).elim
  have hp₁n : p₁ = it.node := (items_key_unique hnd₀).1 κ p₁ it.node hp₁ hnode
  have hnl : it.node < ws.length := lt_of_lt_of_le (RTree.oatoms_node_lt _ hn hmem) hext
  have hIt : Record.itemLen Cat (r.clearGrown x) p₁ = plusLen Cat ws it.node := by
    rw [hp₁n, Record.itemLen, Record.clearGrown_program_eq hd, flatW_word_length Cat ws hnl]
  have hbd : o + plusLen Cat ws q ≤ plusLen Cat ws it.node := plusOcc_bound Cat hkd
  obtain ⟨k₀, s₀, p₀⟩ := it
  simp only at hnl hIt hbd hkd hnode hp₁n
  by_cases hb : r.freshKey ≤ k₀
  · -- the near side before the clearing is the far side of the re-rooted crossing
    rcases s₀ with _ | _ | _
    · simp [RItem.unren, hb, RItem.sideCode, readSide] at hk2
    · simp [RItem.unren, hb, RItem.sideCode, farSide] at hk2
    have hk1' : k₀ - r.freshKey = κ := by simpa [RItem.unren, hb] using hk1
    have hnear := RTree.oatoms_far_near _ hmem
    obtain ⟨itN₂, A₁', inv₂, A₂', htok₂⟩ := hubTok_atom_exists hs hS hd (mem_oatoms_ritems hnear)
    have hmem₂ := hub_old_mem K hs hS hd htok₂ (it := ⟨k₀, some false, p₀⟩) (inv := inv₂) (by simp)
    obtain ⟨itN₃, A₁'', it₃, inv₃, A₂'', htok₃, hk13, hk23, hkd₃⟩ := grown_hub_block Cat K hs hS hd h₂ hκ
    have he3 : it₃ = ⟨k₀, some false, p₀⟩ :=
      cvTree_unren_inj hs hS hd (mem_cvTree_of_tok hs hS hd htok₃) (mem_oatoms_ritems hnear)
        (by rw [hk13]; simp [RItem.unren, hb, hk1']) (by rw [hk23]; simp [RItem.unren, hb, RItem.sideCode, farSide])
    subst he3
    obtain ⟨-, -, hinv, -⟩ := hubTok_atom_unique hs hS hd htok₃ htok₂
    subst hinv
    have hun : RItem.unren r.freshKey ⟨k₀, some true, p₀⟩ = ⟨κ, some false, p₀⟩ := by
      simp [RItem.unren, hb, hk1']
    have hun' : RItem.unren r.freshKey ⟨k₀, some false, p₀⟩ = ⟨κ, some true, p₀⟩ := by
      simp [RItem.unren, hb, hk1']
    have hbd₃ : o' + plusLen Cat ws q ≤ plusLen Cat ws p₀ := plusOcc_bound Cat hkd₃
    have l := hub_cross_near Cat K hs hS hd hS' hF hCup hq hpos htok₃ hkd₃ (o' := o) (b' := b)
      (by rw [hun]; exact h₁) (by
        rw [hun, wLetter_side, oldBlk, hun, wLetter_side]
        simp only [WPos.side.injEq, true_and]
        have := hmir p₀ hIt
        have hL0' : plusLen Cat ws q = Record.itemLen Cat (r.clearGrown x) q := hL0
        unfold occPos at this ⊢
        simp only at this ⊢
        cases b <;> cases b' <;> simp at this ⊢ <;> omega)
    have e₁ : oldBlk r.freshKey ⟨k₀, some false, p₀⟩ (o', b') = .side κ 1 o' b' := by
      simp [oldBlk, hun', RItem.sideCode, farSide]
    rw [hun] at l
    rw [e₁] at l
    exact Relation.EqvGen.symm _ _ l
  · -- the near side before the clearing is the near side of the re-rooted crossing
    rcases s₀ with _ | _ | _
    · simp [RItem.unren, hb, RItem.sideCode, readSide] at hk2
    swap
    · simp [RItem.unren, hb, RItem.sideCode, farSide] at hk2
    have hk1' : k₀ = κ := by simpa [RItem.unren, hb] using hk1
    subst hk1'
    have hun : RItem.unren r.freshKey ⟨k₀, some true, p₀⟩ = ⟨k₀, some true, p₀⟩ := by simp [RItem.unren, hb]
    have l := hub_cross_near Cat K hs hS hd hS' hF hCup hq hpos htok hkd (o' := o') (b' := b')
      (by rw [hun]; exact h₂) (by
        rw [hun, wLetter_side, oldBlk, hun, wLetter_side]
        simp only [WPos.side.injEq, true_and]
        have := hmir p₀ hIt
        have hL0' : plusLen Cat ws q = Record.itemLen Cat (r.clearGrown x) q := hL0
        unfold occPos at this ⊢
        simp only at this ⊢
        cases b <;> cases b' <;> simp at this ⊢ <;> omega)
    have e₀ : oldBlk r.freshKey ⟨k₀, some false, p₀⟩ (o, b) = .side k₀ 0 o b := by
      simp [oldBlk, RItem.unren, hb, RItem.sideCode, nearSide]
    rw [hun, e₀] at l
    exact l

/-- **A bend of a readout leaf of the tree of the vertex goes forward to a chain.** -/
theorem hub_read_blk {κ o o' : ℕ} {b b' : Bool} (hκ : κ ∈ (r.hubTree x).keys)
    (h₁ : Record.WBlockAt Cat K (r.clearGrown x) q (.side κ 2 o b))
    (h₂ : Record.WBlockAt Cat K (r.clearGrown x) q (.side κ 2 o' b'))
    (hst : Record.WStep Cat K (r.clearGrown x) q (.side κ 2 o b) (.side κ 2 o' b')) :
    Record.WChainLinked Cat K (r.clearVertex x) q (r.cvBlkFwd Cat x ws (.side κ 2 o b))
      (r.cvBlkFwd Cat x ws (.side κ 2 o' b')) := by
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  have j := hst 0 hpos
  rw [wLetter_side, wLetter_side] at j
  obtain ⟨-, ⟨p₁, -, h0, -⟩ | ⟨p₁, d₁, hp₁, -, -, -⟩⟩ := j
  · exact absurd h0 (by decide)
  have hhub : (κ, p₁, d₁) ∈ (r.hubTree x).readoutsKND := by
    unfold Record.readoutItems at hp₁
    obtain ⟨T, hT, hTr⟩ := List.mem_flatMap.mp hp₁
    rcases grown_tree_cases hs hT with rfl | hT'
    · exact hTr
    · exact (other_hub_keys K hs hS (List.mem_flatMap.mpr ⟨T, hT', readoutsKND_key hTr⟩) hκ).elim
  have hcv : (κ, p₁, d₁) ∈ (r.cvTree x).readoutsKND := by
    unfold Record.cvTree rerootAt
    split_ifs with hc
    · have hp := RTree.readoutsKND_rerootIn_perm r.freshKey (r.graph.cname x) (r.hubTree x)
        (.corner (r.graph.cname (r.hubRoot x))) hc.2
      exact hp.symm.subset (by simpa [RTree.readoutsKND] using hhub)
    · exact hhub
  refine (blk_cvTree Cat K hs hS hd hS' hF hCup hq hpos).2 κ p₁ d₁ hcv (o, b) (o', b') h₁ h₂ (fun i hi => ?_)
  have j := hst i hi
  rw [wLetter_side, wLetter_side] at j
  obtain ⟨-, ⟨p₂, -, h0, -⟩ | ⟨p₂, d₂, hp₂, -, -, hpr⟩⟩ := j
  · exact absurd h0 (by decide)
  obtain ⟨rfl, rfl⟩ := readout_key_unique hnd₀ hp₁ hp₂
  exact hpr

end Induction

end Hub

end SymPlGH.Paper.Section14Record
