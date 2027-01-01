module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccHub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccs
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# The occurrences of an old node at the sides of the cleared diagram, as blocks (Theorem 14.10, Lemma 14.23)

An occurrence of an old node `q` at a side of the cleared diagram is an occurrence of `q` in one atom of the item of
its token (`chain_block_occ`); at an old atom it is the occurrence in the old item, at a half of a cup the occurrence in
a near side of a crossing of its stack, read reversed for the first half (`chain_block_back`). An occurrence at a side
of positive length is fixed by its first letter (`side_block_unique`). The maps of the occurrences: back
(`Record.cvBlkBack`), the occurrence before the clearing whose letters are the letters back (`Record.cvBack`), in a
placed cup through a chain of steps to a side; forward (`Record.cvBlkFwd`), at the place of the atom of the old item.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

/-- An occurrence at a side. -/
def WBlock.IsSide : WBlock → Prop
  | .side _ _ _ _ => True
  | .content _ _ => False

/-- **The occurrence `kd` at the item `it` of the re-rooted tree, renamed back.** -/
def oldBlk (b : ℕ) (it : RItem) (kd : ℕ × Bool) : WBlock :=
  .side (it.unren b).key (it.unren b).sideCode kd.1 kd.2

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **An item of a tree of a record is a crossing or a readout leaf of it.** -/
theorem tree_item_facts {r : Record} {T : RTree} (hT : T ∈ r.rtrees) {it : RItem} (hit : it ∈ T.ritems) :
    ((∃ p', (it.key, p') ∈ Record.crossingItems r ∧ it.sideCode < 2) ∨
      (∃ p' d, (it.key, p', d) ∈ Record.readoutItems r ∧ it.sideCode = 2)) ∧
    ((it.key, it.node) ∈ Record.crossingItems r ∨ ∃ d, (it.key, it.node, d) ∈ Record.readoutItems r) := by
  obtain ⟨κ, s, p⟩ := it
  rcases s with _ | b
  · obtain ⟨d, hd⟩ := (RTree.readout_mem_ritems T κ p).mp hit
    have hm : (κ, p, d) ∈ Record.readoutItems r := List.mem_flatMap.mpr ⟨T, hT, hd⟩
    exact ⟨.inr ⟨p, d, hm, rfl⟩, .inr ⟨d, hm⟩⟩
  · have hc : (κ, p) ∈ T.crossingsKN := by
      cases b
      · exact (RTree.near_mem_ritems_iff T κ p).mp hit
      · exact (RTree.far_mem_ritems_iff T κ p).mp hit
    have hm : (κ, p) ∈ Record.crossingItems r := List.mem_flatMap.mpr ⟨T, hT, hc⟩
    refine ⟨.inl ⟨p, hm, ?_⟩, .inl hm⟩
    cases b <;> simp [RItem.sideCode, nearSide, farSide]

/-- **An occurrence at an atom of a tree is an occurrence at a side.** -/
theorem blockAt_of_atom {r : Record} {T : RTree} (hT : T ∈ r.rtrees) (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    {it : RItem} {inv : Bool} (hit : CAtom.old it inv ∈ T.oatoms) {q : ℕ} {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program it.node, itemFlag it inv)) :
    Record.WBlockAt Cat K r q (.side it.key it.sideCode kd.1 kd.2) := by
  obtain ⟨h1, h2⟩ := tree_item_facts hT (mem_oatoms_ritems hit)
  refine ⟨h1, it.node, h2, ?_⟩
  rw [sideDual_of_atom hnd hT hit]
  exact hk

/-- A key names one readout leaf. -/
theorem readout_key_unique {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {κ p p' d d' : ℕ}
    (h : (κ, p, d) ∈ Record.readoutItems r) (h' : (κ, p', d') ∈ Record.readoutItems r) : p = p' ∧ d = d' := by
  have hh := ((trees_keys_perm r.rtrees).nodup_iff).mp hnd
  rw [List.nodup_append] at hh
  unfold Record.readoutItems at h h'
  have := List.inj_on_of_nodup_map hh.2.1 h h' rfl
  simp only [Prod.mk.injEq, true_and] at this
  exact this

/-- The node of an occurrence at a side. -/
theorem side_block_node {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {κ p p' : ℕ}
    (hp : (κ, p) ∈ Record.crossingItems r ∨ ∃ d, (κ, p, d) ∈ Record.readoutItems r)
    (hp' : (κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) : p = p' := by
  obtain ⟨u₁, u₂⟩ := items_key_unique hnd
  rcases hp with hp | ⟨d, hp⟩ <;> rcases hp' with hp' | ⟨d', hp'⟩
  · exact u₁ κ p p' hp hp'
  · exact (u₂ κ p p' d' hp hp').elim
  · exact (u₂ κ p' p d hp' hp).elim
  · exact (readout_key_unique hnd hp hp').1

theorem itemLen_plusWord {r : Record} {q : ℕ} (hq : q < r.program.length) :
    Record.itemLen Cat r q = ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length := by
  unfold Record.itemLen PlusCatalogue.flatW
  rw [Cat.word_flatAddr r.program q hq]

/-- **Two occurrences of a node of positive length in one port with the same first letter are one.** -/
theorem portOccs_eq_first {ws : WordProgram} {Q : ℕ} (hL : 0 < (ws.word Q).length) {w : ℕ × Bool}
    {kd kd' : ℕ × Bool} (hk : kd ∈ portOccs ws Q w) (hk' : kd' ∈ portOccs ws Q w)
    (h0 : occPos (ws.word Q).length kd 0 = occPos (ws.word Q).length kd' 0) : kd = kd' := by
  unfold occPos at h0
  by_contra hne
  unfold portOccs at hk hk'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk
  obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hk'
  have hne' : u ≠ u' := fun h => hne (by rw [h])
  have hd := subOcc_disjoint (ws := ws) Q hL _ _ u u' hu hu' hne'
  have h1 := subOcc_inside (ws := ws) Q _ _ u hu
  have h2 := subOcc_inside (ws := ws) Q _ _ u' hu'
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  simp only at hd h1 h2
  by_cases hw : w.2 <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at h0 <;>
    cases b <;> cases b' <;> simp at h0 <;> omega

/-- **An occurrence at a side of a node of positive length is fixed by its first letter.** -/
theorem side_block_unique {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {q : ℕ}
    (hq : q < r.program.length) (hL : 0 < Record.itemLen Cat r q) {κ c o o' : ℕ} {b b' : Bool}
    (h : Record.WBlockAt Cat K r q (.side κ c o b)) (h' : Record.WBlockAt Cat K r q (.side κ c o' b'))
    (he : Record.wLetter Cat r q (.side κ c o b) 0 = Record.wLetter Cat r q (.side κ c o' b') 0) :
    o = o' ∧ b = b' := by
  obtain ⟨-, p, hp, hk⟩ := h
  obtain ⟨-, p', hp', hk'⟩ := h'
  obtain rfl := side_block_node hnd hp hp'
  have hlen := itemLen_plusWord Cat hq
  rw [wLetter_side, wLetter_side] at he
  simp only [WPos.side.injEq, true_and] at he
  have e := portOccs_eq_first (by rw [← hlen]; exact hL) hk hk' (by rw [← hlen]; exact he)
  simp only [Prod.mk.injEq] at e
  exact e

/-! ## The absorbed readout leaves are new nodes -/

mutual
/-- **The node of an absorbing readout leaf of a cleared contour is new.** -/
theorem RTree.ptoks_readout_new : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState)
    (n₀ : ℕ), n₀ ≤ s.1.length → ∀ κ z Ch, (CTok.item ⟨κ, none, z⟩, Ch) ∈ t.ptoks S L R acc s →
      Ch = [.old ⟨κ, none, z⟩ false] ∨ n₀ + 2 ≤ z
  | _, _, _, none, .equality .nil, _, _, _ => by intro κ z Ch h; simp [RTree.ptoks] at h
  | _, _, _, some _, .equality .nil, _, _, _ => by intro κ z Ch h; simp [RTree.ptoks] at h
  | S, L, R, acc, .equality (.cons t rest), s, n₀, hn => by
    rw [RTree.ptoks]; exact RForest.ptoks_readout_new _ _ _ _ _ _ n₀ hn
  | S, L, R, acc, .crossing key p inv c, s, n₀, hn => by
    rw [RTree.ptoks]
    refine RTree.ptoks_readout_new _ _ _ _ c _ n₀ ?_
    obtain ⟨m, hm, -⟩ := pushNode_cdExt s.1 acc p inv
    simp only [hm, List.length_append]; omega
  | _, _, _, none, .readout key _ z' _, _, _, _ => by
    intro κ z Ch h
    simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq, RItem.mk.injEq] at h
    obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
    exact .inl rfl
  | _, L, R, some _, .readout key _ z' _, s, n₀, hn => by
    intro κ z Ch h
    simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq, RItem.mk.injEq] at h
    obtain ⟨⟨-, -, rfl⟩, -⟩ := h
    exact .inr (by omega)
  | _, _, _, none, .corner _, _, _, _ => by intro κ z Ch h; simp [RTree.ptoks] at h
  | _, _, _, some _, .corner _, _, _, _ => by intro κ z Ch h; simp [RTree.ptoks] at h

theorem RForest.ptoks_readout_new : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest)
    (s : BState) (n₀ : ℕ), n₀ ≤ s.1.length → ∀ κ z Ch, (CTok.item ⟨κ, none, z⟩, Ch) ∈ cs.ptoks S L R acc s →
      Ch = [.old ⟨κ, none, z⟩ false] ∨ n₀ + 2 ≤ z
  | _, _, _, _, .nil, _, _, _ => by intro κ z Ch h; simp [RForest.ptoks] at h
  | S, L, R, acc, .cons t .nil, s, n₀, hn => by
    rw [RForest.ptoks]; exact RTree.ptoks_readout_new _ _ _ _ t s n₀ hn
  | S, L, R, acc, .cons t (.cons t' rest), s, n₀, hn => by
    intro κ z Ch h
    rw [RForest.ptoks] at h
    rcases List.mem_append.mp h with h | h
    · exact RTree.ptoks_readout_new _ _ _ _ t s n₀ hn κ z Ch h
    · rcases List.mem_cons.mp h with h | h
      · simp at h
      · refine RForest.ptoks_readout_new _ _ _ _ _ _ n₀ ?_ κ z Ch h
        obtain ⟨m, hm, -⟩ := RTree.bare_cdExt t acc s
        simp only [hm, List.length_append]; omega
end

theorem hubTok_readout_new {r : Record} {x κ z : ℕ} {Ch : List PAtom} (h : (CTok.item ⟨κ, none, z⟩, Ch) ∈ r.hubTok x) :
    Ch = [.old ⟨κ, none, z⟩ false] ∨ r.program.length + 2 ≤ z :=
  RTree.ptoks_readout_new [] [] [] none (r.cvTree x) r.cvState r.program.length (le_refl _) κ z Ch h

/-! ## The bends of an absorbing readout leaf on the occurrences -/

section Mirror

variable {Cat} {ws : WordProgram} (hF : Cat.FlatCat) (hB : Backward ws) {q z P z₀ : ℕ}
  (hq : q + 2 < z) (hz : z < ws.length) (hP : P < z - 2) (hz₀ : z₀ < z - 1)
  (h₁ : ws.getD z .empty = .cat (z - 1) P) (h₂ : ws.getD (z - 1) .empty = .cat (z - 2) z₀)
  (h₃ : ws.getD (z - 2) .empty = .dual P)
include hF hB hq hz hP hz₀ h₁ h₂ h₃

omit hF hB hq in
theorem readout_plusLens :
    plusLen Cat ws z = plusLen Cat ws (z - 1) + plusLen Cat ws P ∧
      plusLen Cat ws (z - 1) = plusLen Cat ws (z - 2) + plusLen Cat ws z₀ ∧
      plusLen Cat ws (z - 2) = plusLen Cat ws P := by
  refine ⟨plusLen_cat hz (by omega) (by omega) h₁, plusLen_cat (by omega) (by omega) (by omega) h₂,
    plusLen_dual (by omega) (by omega) h₃⟩

/-- **An occurrence in the far part of an absorbing readout leaf has its mirror in the near part.** -/
theorem readout_mirror_far (hL : 0 < plusLen Cat ws q) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, false))
    (hle : plusLen Cat ws (z - 1) ≤ kd.1) :
    (plusLen Cat ws (z - 1) + plusLen Cat ws P - kd.1 - plusLen Cat ws q, !kd.2) ∈
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, false) ∧
      plusLen Cat ws (z - 1) + plusLen Cat ws P - kd.1 - plusLen Cat ws q + plusLen Cat ws q ≤
        plusLen Cat ws (z - 2) := by
  obtain ⟨l₁, l₂, l₃⟩ := readout_plusLens (Cat := Cat) hz hP hz₀ h₁ h₂ h₃
  have hqw : q < ws.length := by omega
  rw [occ_cat_false hF hB hz hqw (by omega) h₁] at hk
  rcases hk with hk | ⟨-, hk⟩
  · have : kd.1 + plusLen Cat ws q ≤ plusLen Cat ws (z - 1) := plusOcc_bound Cat hk
    omega
  have hb : kd.1 - plusLen Cat ws (z - 1) + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hk
  have hk' : (plusLen Cat ws P - (kd.1 - plusLen Cat ws (z - 1)) - plusLen Cat ws q, !kd.2) ∈
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) := by
    rw [portOccs_true_eq]
    exact List.mem_map.mpr ⟨_, hk, rfl⟩
  rw [← occ_dual_false hF hB (by omega) hqw (by omega) h₃] at hk'
  have e : plusLen Cat ws (z - 1) + plusLen Cat ws P - kd.1 - plusLen Cat ws q =
      plusLen Cat ws P - (kd.1 - plusLen Cat ws (z - 1)) - plusLen Cat ws q := by
    omega
  refine ⟨?_, by omega⟩
  rw [e, occ_cat_false hF hB hz hqw (by omega) h₁]
  refine .inl ?_
  rw [occ_cat_false hF hB (by omega) hqw (by omega) h₂]
  exact .inl hk'

/-- **An occurrence in the near part of an absorbing readout leaf has its mirror in the far part.** -/
theorem readout_mirror_near (hL : 0 < plusLen Cat ws q) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, false))
    (hle : kd.1 + plusLen Cat ws q ≤ plusLen Cat ws (z - 2)) :
    (plusLen Cat ws (z - 1) + plusLen Cat ws P - kd.1 - plusLen Cat ws q, !kd.2) ∈
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, false) ∧
      plusLen Cat ws (z - 1) ≤ plusLen Cat ws (z - 1) + plusLen Cat ws P - kd.1 - plusLen Cat ws q := by
  obtain ⟨l₁, l₂, l₃⟩ := readout_plusLens (Cat := Cat) hz hP hz₀ h₁ h₂ h₃
  have hqw : q < ws.length := by omega
  rw [occ_cat_false hF hB hz hqw (by omega) h₁] at hk
  rcases hk with hk | ⟨h, -⟩
  · rw [occ_cat_false hF hB (by omega) hqw (by omega) h₂] at hk
    rcases hk with hk | ⟨h, -⟩
    · rw [occ_dual_false hF hB (by omega) hqw (by omega) h₃, portOccs_true_eq] at hk
      obtain ⟨kd₀, hk₀, e⟩ := List.mem_map.mp hk
      have hb : kd₀.1 + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hk₀
      have hlen : ((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length = plusLen Cat ws P := rfl
      have hlq : ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length = plusLen Cat ws q := rfl
      rw [hlen, hlq] at e
      obtain ⟨k₀, b₀⟩ := kd₀
      obtain ⟨k, b⟩ := kd
      simp only [Prod.mk.injEq] at e hle ⊢
      obtain ⟨e₁, e₂⟩ := e
      subst e₂
      have hk₀' : k₀ = plusLen Cat ws P - k - plusLen Cat ws q := by omega
      refine ⟨?_, by omega⟩
      rw [occ_cat_false hF hB hz hqw (by omega) h₁]
      refine .inr ⟨by omega, ?_⟩
      have e' : plusLen Cat ws (z - 1) + plusLen Cat ws P - k - plusLen Cat ws q - plusLen Cat ws (z - 1) = k₀ := by
        omega
      rw [e', Bool.not_not]
      exact hk₀
    · omega
  · omega

end Mirror

/-! ## The maps of the occurrences -/

/-- **An occurrence at a side of the cleared diagram, back**: the occurrence at a side before the clearing whose
letters are the letters back. -/
def Record.cvBlkBackS (r : Record) (x : ℕ) (ws : WordProgram) (q : ℕ) (B : WBlock) : WBlock :=
  if h : ∃ T : WBlock, T.IsSide ∧ Record.WBlockAt Cat K (r.clearGrown x) q T ∧
      ∀ p < Record.itemLen Cat (r.clearGrown x) q,
        Record.wLetter Cat (r.clearGrown x) q T p = r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q B p)
  then h.choose else B

/-- **An occurrence of the cleared diagram, back**: an occurrence in the old content stays; an occurrence in a placed
cup goes back through a chain of steps to a side, or to an occurrence in the old content; an occurrence at a side goes
back by its letters. -/
def Record.cvBlkBack (r : Record) (x : ℕ) (ws : WordProgram) (q : ℕ) : WBlock → WBlock
  | .content f X =>
    if X.leaf < leafCount (r.cvE₀ Cat K x f) then .content f X
    else if h : ∃ S : WBlock, S.IsSide ∧ Record.WBlockAt Cat K (r.clearVertex x) q S ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) S then r.cvBlkBackS Cat K x ws q h.choose
    else if h' : ∃ Y : OccBlock, Y.leaf < leafCount (r.cvE₀ Cat K x f) ∧
        Record.WBlockAt Cat K (r.clearVertex x) q (.content f Y) ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) (.content f Y) then .content f h'.choose
    else .content f X
  | .side κ c off rev => r.cvBlkBackS Cat K x ws q (.side κ c off rev)

/-- **An occurrence before the clearing, forward**: at an old item of the tree of the vertex, the occurrence at the
place of its atom in the item of its token; every other occurrence stays. -/
def Record.cvBlkFwd (r : Record) (x : ℕ) (ws : WordProgram) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev =>
    if h : ∃ d, CvAtomAt r x κ c d then
      .side h.choose.1.key h.choose.1.sideCode (patomsFlen Cat ws h.choose.2.1 + off) rev
    else .side κ c off rev

theorem Record.cvBlkBackS_spec {r : Record} {x : ℕ} {ws : WordProgram} {q : ℕ} {B : WBlock}
    (h : ∃ T : WBlock, T.IsSide ∧ Record.WBlockAt Cat K (r.clearGrown x) q T ∧
      ∀ p < Record.itemLen Cat (r.clearGrown x) q,
        Record.wLetter Cat (r.clearGrown x) q T p = r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q B p)) :
    (r.cvBlkBackS Cat K x ws q B).IsSide ∧ Record.WBlockAt Cat K (r.clearGrown x) q (r.cvBlkBackS Cat K x ws q B) ∧
      ∀ p < Record.itemLen Cat (r.clearGrown x) q,
        Record.wLetter Cat (r.clearGrown x) q (r.cvBlkBackS Cat K x ws q B) p =
          r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q B p) := by
  unfold Record.cvBlkBackS
  rw [dif_pos h]
  exact h.choose_spec

/-- **An occurrence on a side is a letter of the diagram.** -/
theorem block_letter {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    (hB : ∀ t ∈ r.trees, t.NodesBelow r.program.length) {q κ c off : ℕ} {rev : Bool} (hq : q < r.program.length)
    (h : Record.WBlockAt Cat K r q (.side κ c off rev)) {p : ℕ} (hp : p < Record.itemLen Cat r q) :
    Record.WLetter Cat K r (Record.wLetter Cat r q (.side κ c off rev) p) := by
  obtain ⟨h1, p', h2, h3⟩ := h
  exact (wLetter_of_wOcc_side Cat K hnd hB hq ⟨hp, h1, p', h2, (off, rev), h3, rfl⟩).1

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

omit hs in
theorem cv_ws_len {q : ℕ} (hq : q < r.program.length) : q < ws.length := by
  obtain ⟨-, m, hm⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
  rw [hm, List.length_append]; omega

omit hs hS in
theorem cv_itemLen (q : ℕ) : Record.itemLen Cat (r.clearVertex x) q = Record.itemLen Cat (r.clearGrown x) q := by
  simp [Record.itemLen, Record.clearVertex_program hd, Record.clearGrown_program_eq hd]

omit hs in
theorem grown_plusWord {q : ℕ} (hq : q < r.program.length) :
    ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length = Record.itemLen Cat (r.clearGrown x) q := by
  have h := itemLen_plusWord Cat (r := r.clearGrown x) (q := q)
    (by rw [Record.clearGrown_program_eq hd]; exact cv_ws_len K hS hd hq)
  rw [Record.clearGrown_program_eq hd] at h
  exact h.symm

/-- **An occurrence at an old atom of the re-rooted tree is an occurrence before the clearing.** -/
theorem grown_old_block {it : RItem} {inv : Bool} (hit : CAtom.old it inv ∈ (r.cvTree x).oatoms) {q : ℕ}
    {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws it.node, itemFlag it inv)) :
    Record.WBlockAt Cat K (r.clearGrown x) q (oldBlk r.freshKey it kd) := by
  have hu := cvTree_unren_mem hs hS hit rfl (fun c h => by cases h)
  obtain ⟨inv₃, e₃⟩ : ∃ inv₃, CAtom.unren r.freshKey (.old it inv) = .old (it.unren r.freshKey) inv₃ := by
    by_cases hb : r.freshKey ≤ it.key
    · exact ⟨!inv, by simp [CAtom.unren, hb]⟩
    · exact ⟨inv, by simp [CAtom.unren, RItem.unren, hb]⟩
  rw [e₃] at hu
  have hfl := itemFlag_unren r.freshKey e₃
  have hT : r.hubTree x ∈ (r.clearGrown x).rtrees := by rw [Record.clearGrown_rtrees]; exact hubTree_mem hs
  have hnd : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  exact blockAt_of_atom Cat K hT hnd hu (q := q) (kd := kd)
    (by rw [Record.clearGrown_program_eq hd, hfl, RItem.unren_node]; exact hk)

/-- **An occurrence at an item of the chains is an occurrence in one of its atoms.** -/
theorem chain_block_occ (hF : Cat.FlatCat) (hS' : StageInv K letters (r.clearVertex x)) {itN : RItem}
    {Ch : List PAtom} (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {q : ℕ} (hq : q < r.program.length) {off : ℕ}
    {rev : Bool} (h : Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev)) :
    (off, rev) ∈ atomOccs Cat ws q Ch 0 := by
  obtain ⟨-, p', hp', hk⟩ := h
  have hm := hub_item_mem K hs hS hd htok
  have hnode : p' = itN.node := side_block_node hS'.keysNodup hp'
    (hm.elim (fun h1 => .inl h1.1) (fun ⟨d, h1, _⟩ => .inr ⟨d, h1⟩))
  rw [hnode, chain_sideDual K hs hS hd hS' ((hubTok_item_iff K hs hS hd).mpr ⟨Ch, htok⟩),
    Record.clearVertex_program hd] at hk
  exact (hubTok_occs Cat K hF hs hS hd htok hq _).mp hk

/-- **An occurrence in an atom of an item of the chains is an occurrence at the item.** -/
theorem chain_block_of (hF : Cat.FlatCat) (hS' : StageInv K letters (r.clearVertex x)) {itN : RItem}
    {Ch : List PAtom} (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {q : ℕ} (hq : q < r.program.length)
    {kd : ℕ × Bool} (hk : kd ∈ atomOccs Cat ws q Ch 0) :
    Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode kd.1 kd.2) := by
  have hm := hub_item_mem K hs hS hd htok
  refine ⟨?_, itN.node, ?_, ?_⟩
  · rcases hm with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
    · exact .inl ⟨_, h1, h2⟩
    · exact .inr ⟨_, d, h1, h2⟩
  · rcases hm with ⟨h1, -⟩ | ⟨d, h1, -⟩
    · exact .inl h1
    · exact .inr ⟨d, h1⟩
  · rw [chain_sideDual K hs hS hd hS' ((hubTok_item_iff K hs hS hd).mpr ⟨Ch, htok⟩), Record.clearVertex_program hd]
    exact (hubTok_occs Cat K hF hs hS hd htok hq _).mpr hk

omit hs in
/-- **The occurrence back of an occurrence at a side, of a node of positive length**, is the occurrence before the
clearing whose letters are its letters back. -/
theorem cvBlkBackS_eq {q : ℕ} (hq : q < r.program.length) (hL : 0 < Record.itemLen Cat (r.clearGrown x) q)
    {B T : WBlock} (hTs : T.IsSide) (hT : Record.WBlockAt Cat K (r.clearGrown x) q T)
    (hlet : ∀ p < Record.itemLen Cat (r.clearGrown x) q,
      Record.wLetter Cat (r.clearGrown x) q T p = r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q B p)) :
    r.cvBlkBackS Cat K x ws q B = T := by
  obtain ⟨hs₁, hb₁, hl₁⟩ := Record.cvBlkBackS_spec Cat K ⟨T, hTs, hT, hlet⟩
  generalize r.cvBlkBackS Cat K x ws q B = T' at hs₁ hb₁ hl₁
  cases T' with
  | content => exact hs₁.elim
  | side κ' c' o' b' =>
    cases T with
    | content => exact hTs.elim
    | side κ c o b =>
      have e0 := (hl₁ 0 hL).trans (hlet 0 hL).symm
      have e1 := e0
      rw [wLetter_side, wLetter_side] at e1
      simp only [WPos.side.injEq] at e1
      obtain ⟨rfl, rfl, -⟩ := e1
      have hnd : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
        rw [Record.clearGrown_rtrees]; exact hS.keysNodup
      have hq0 : q < (r.clearGrown x).program.length := by
        rw [Record.clearGrown_program_eq hd]; exact cv_ws_len K hS hd hq
      obtain ⟨rfl, rfl⟩ := side_block_unique Cat K hnd hq0 hL hb₁ hT e0
      rfl

omit hs in
/-- **Two occurrences at sides with the same letters back go back to one occurrence.** -/
theorem cvBlkBackS_congr {q : ℕ} (hq : q < r.program.length) (hL : 0 < Record.itemLen Cat (r.clearGrown x) q)
    {B B' : WBlock}
    (hex : ∃ T : WBlock, T.IsSide ∧ Record.WBlockAt Cat K (r.clearGrown x) q T ∧
      ∀ p < Record.itemLen Cat (r.clearGrown x) q,
        Record.wLetter Cat (r.clearGrown x) q T p = r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q B p))
    (he : ∀ p < Record.itemLen Cat (r.clearGrown x) q,
      r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q B p) =
        r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q B' p)) :
    r.cvBlkBackS Cat K x ws q B' = r.cvBlkBackS Cat K x ws q B := by
  obtain ⟨h1, h2, h3⟩ := Record.cvBlkBackS_spec Cat K hex
  exact cvBlkBackS_eq Cat K hS hd hq hL h1 h2 (fun p hp => (h3 p hp).trans (he p hp))

/-- **A letter of an item of the chains goes back to the old letter of its atom.** -/
theorem cvBack_chain_letter (hS' : StageInv K letters (r.clearVertex x)) {itN : RItem} {Ch : List PAtom}
    (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {k : ℕ} {v : RItem × Bool × ℕ} (hv : backL Cat ws Ch k = some v)
    (hreg : Record.WRegular Cat K (r.clearVertex x) (.side itN.key itN.sideCode k)) :
    r.cvBack Cat K x ws (.side itN.key itN.sideCode k) = oldPos r.freshKey v := by
  rw [cvBack_side Cat K hs hS hd hS' hreg]
  unfold Record.cvBackSide
  rw [codeSide_sideCode, cvChunk_eq hs hS hd htok]
  simp only [hv]

/-- **The occurrence of the atom of an old item, forward.** -/
theorem cvBlkFwd_atom {itN it : RItem} {A₁ A₂ : List PAtom} {inv : Bool}
    (h : (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x) (kd : ℕ × Bool) :
    r.cvBlkFwd Cat x ws (oldBlk r.freshKey it kd) =
      .side itN.key itN.sideCode (patomsFlen Cat ws A₁ + kd.1) kd.2 := by
  have hex : ∃ d, CvAtomAt r x (it.unren r.freshKey).key (it.unren r.freshKey).sideCode d :=
    ⟨(itN, A₁, it, inv, A₂), h, rfl, rfl⟩
  simp only [oldBlk, Record.cvBlkFwd]
  rw [dif_pos hex]
  obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
  have hit := cvTree_unren_inj hs hS hd (mem_cvTree_of_tok hs hS hd h₁) (mem_cvTree_of_tok hs hS hd h) h₂ h₃
  rw [hit] at h₁
  obtain ⟨e₁, e₂, -, -⟩ := hubTok_atom_unique hs hS hd h₁ h
  rw [e₁, e₂]

/-- An occurrence at an item of the other trees goes forward to itself. -/
theorem cvBlkFwd_other {κ c off : ℕ} {rev : Bool} (hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys) :
    r.cvBlkFwd Cat x ws (.side κ c off rev) = .side κ c off rev := by
  simp only [Record.cvBlkFwd]
  rw [dif_neg]
  rintro ⟨d, hd₁, hd₂, -⟩
  obtain ⟨-, -, -, -, hkb⟩ := cvTree_facts hs hS
  have hT := mem_cvTree_of_tok hs hS hd hd₁
  have hkey := hkb _ (RTree.ritems_keys _ _ hT)
  rw [← unren_key_eq, hd₂] at hkey
  exact other_hub_keys K hs hS hκ hkey

/-- **An occurrence at an item of the tree of the vertex is the occurrence at an old atom of a token.** -/
theorem grown_hub_block {q κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K (r.clearGrown x) q (.side κ c off rev)) (hκ : κ ∈ (r.hubTree x).keys) :
    ∃ itN A₁ it inv A₂, (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x ∧
      (it.unren r.freshKey).key = κ ∧ (it.unren r.freshKey).sideCode = c ∧
      (off, rev) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws it.node, itemFlag it inv) := by
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  obtain ⟨hkc, p', hp', hk⟩ := hB
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hnd₀ hkc hp'
  have hTh : T = r.hubTree x := by
    rcases grown_tree_cases hs hT with h | h
    · exact h
    · exact (other_hub_keys K hs hS (List.mem_flatMap.mpr ⟨T, h, RTree.ritems_keys T _ hiT⟩) hκ).elim
  subst hTh
  have hiT' := hiT
  rw [RTree.ritems_oatoms] at hiT'
  obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT'
  cases a₀ with
  | old it₀ inv₀ =>
    simp only [oldItem, Option.some.injEq] at e₀
    subst e₀
    obtain ⟨a, ha, e⟩ := hub_atom_cv K hs hS ha₀
    cases a with
    | old it inv =>
      obtain ⟨itN, A₁, inv', A₂, htok⟩ := hubTok_atom_exists hs hS hd (mem_oatoms_ritems ha)
      have hm' := hub_old_mem K hs hS hd htok (it := it) (inv := inv') (by simp)
      have hu := cvTree_unren_mem hs hS hm' rfl (fun c h => by cases h)
      obtain ⟨inv₃, e₃⟩ : ∃ inv₃, CAtom.unren r.freshKey (.old it inv') = .old (it.unren r.freshKey) inv₃ := by
        by_cases hb : r.freshKey ≤ it.key
        · exact ⟨!inv', by simp [CAtom.unren, hb]⟩
        · exact ⟨inv', by simp [CAtom.unren, RItem.unren, hb]⟩
      rw [e₃] at hu
      have hsd := hub_sideDual K hs hS hu
      have hfl := itemFlag_unren r.freshKey e₃
      have hun : it.unren r.freshKey = ⟨κ, codeSide c, p'⟩ := by
        by_cases hb : r.freshKey ≤ it.key
        · simp only [CAtom.unren, if_pos hb, CAtom.old.injEq] at e
          exact e.1
        · simp only [CAtom.unren, if_neg hb, CAtom.old.injEq] at e
          rw [← e.1]; simp [RItem.unren, hb]
      have hnode : it.node = p' := by rw [← RItem.unren_node r.freshKey it, hun]
      have hsc : (it.unren r.freshKey).sideCode = c := by rw [hun]; exact sideCode_codeSide κ p' hc2
      refine ⟨itN, A₁, it, inv', A₂, htok, by rw [hun], hsc, ?_⟩
      have hsd' : Record.sideDual (r.clearGrown x) κ c = itemFlag it inv' := by
        rw [← hfl, ← hsd, hun]
        simp only
        rw [sideCode_codeSide κ p' hc2]
      rw [Record.clearGrown_program_eq hd] at hk
      rw [hnode, ← hsd']
      exact hk
    | _ => simp [CAtom.unren] at e
  | _ => simp [oldItem] at e₀

/-- **An occurrence at an item of the chains goes back to an occurrence at an old atom of the re-rooted tree**: the
occurrence in its atom; at a half of a cup, the occurrence in a near side of its stack, read reversed for the first
half. -/
theorem chain_block_back (hF : Cat.FlatCat) (hS' : StageInv K letters (r.clearVertex x)) {itN : RItem}
    {Ch : List PAtom} (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {q : ℕ} (hq : q < r.program.length) {off : ℕ}
    {rev : Bool} (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev)) :
    ∃ it inv kd, CAtom.old it inv ∈ (r.cvTree x).oatoms ∧
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws it.node, itemFlag it inv) ∧
      ∀ p < Record.itemLen Cat (r.clearGrown x) q,
        Record.wLetter Cat (r.clearGrown x) q (oldBlk r.freshKey it kd) p =
          r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q (.side itN.key itN.sideCode off rev) p) := by
  have hws' := Record.clearVertex_program hd
  have hqw : q < ws.length := cv_ws_len K hS hd hq
  have hql : q < (r.clearVertex x).program.length := by rw [hws']; exact hqw
  have hext : r.program.length ≤ ws.length := by
    obtain ⟨-, m, hm⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
    rw [hm, List.length_append]; omega
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have hk := chain_block_occ Cat K hs hS hd hF hS' htok hq hB
  obtain ⟨A₁, a, A₂, pb, rfl, hpb, hle, hkd'⟩ := mem_atomOccs_split Cat ws q _ 0 _ hk
  simp only [Nat.zero_add] at hle hkd'
  set L := Record.itemLen Cat (r.clearGrown x) q with hLdef
  have hL : plusLen Cat ws q = L := grown_plusWord Cat K hS hd hq
  set kd' : ℕ × Bool := (off - patomsFlen Cat ws A₁, rev) with hkd'def
  have hlet : ∀ p < L, Record.wLetter Cat (r.clearVertex x) q (.side itN.key itN.sideCode off rev) p =
      .side itN.key itN.sideCode (patomsFlen Cat ws A₁ + (if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p)) := by
    intro p hp
    rw [wLetter_side, cv_itemLen Cat hd]
    simp only [hkd'def, WPos.side.injEq, true_and, occPos]
    cases rev <;> simp <;> omega
  have hreg : ∀ p < L, Record.WRegular Cat K (r.clearVertex x)
      (.side itN.key itN.sideCode (patomsFlen Cat ws A₁ + (if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p))) := by
    intro p hp
    rw [← hlet p hp]
    exact .inl (block_letter Cat K hS'.keysNodup hS'.treesBelow hql hB (by rw [cv_itemLen Cat hd]; exact hp))
  have hnl : ∀ {it : RItem} {inv : Bool}, CAtom.old it inv ∈ (r.cvTree x).oatoms → it.node < ws.length :=
    fun hm => lt_of_lt_of_le (RTree.oatoms_node_lt _ hn hm) hext
  cases a with
  | old it inv =>
    simp only [PAtom.port, Option.some.injEq] at hpb
    subst hpb
    have hmem := hub_old_mem K hs hS hd htok (it := it) (inv := inv) (by simp)
    refine ⟨it, inv, kd', hmem, hkd', fun p hp => ?_⟩
    have hfl : (PAtom.old it inv).flen Cat ws = plusLen Cat ws it.node :=
      (flen_old_any Cat ws it inv).trans (flatW_word_length Cat ws (hnl hmem))
    have h1 : kd'.1 + plusLen Cat ws q ≤ plusLen Cat ws it.node := plusOcc_bound Cat hkd'
    have hoo : (if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p) < (PAtom.old it inv).flen Cat ws := by
      rw [hfl]; split <;> omega
    rw [hlet p hp, cvBack_chain_letter Cat K hs hS hd hS' htok (by rw [backL_at Cat ws A₁ A₂ _ hoo]; rfl)
      (hreg p hp)]
    rfl
  | cupB P S =>
    simp only [PAtom.port, Option.some.injEq] at hpb
    subst hpb
    have hPl : P < ws.length := hubTok_cup_lt K hs hS hd _ htok (PAtom.cupB P S) (by simp) P S rfl
    have hfl : (PAtom.cupB P S).flen Cat ws = plusLen Cat ws P := flen_cupB Cat ws P S hPl
    have h1 : kd'.1 + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hkd'
    have hS₁ := (hubTok_cup_occs Cat K hF hs hS hd htok (a := .cupB P S) (by simp) rfl hq kd').mp hkd'
    obtain ⟨S₁, it, inv, S₂, rfl, hle₂, hkd''⟩ := mem_catomOccs_split Cat ws q _ 0 kd' hS₁
    simp only [Nat.zero_add] at hle₂ hkd''
    have hmem := (hubTok_cup_stack hs hS hd htok (a := .cupB P (S₁ ++ CAtom.old it inv :: S₂)) (by simp) rfl
      (CAtom.old it inv) (by simp)).1
    refine ⟨it, inv, _, hmem, hkd'', fun p hp => ?_⟩
    have hfl' : (CAtom.old it inv).flen Cat ws = plusLen Cat ws it.node := by
      have := (flen_old_any Cat ws it inv).trans (flatW_word_length Cat ws (hnl hmem))
      simpa only [PAtom.flen, PAtom.erase] using this
    have h2 : kd'.1 - atomsFlen Cat ws S₁ + plusLen Cat ws q ≤ plusLen Cat ws it.node := plusOcc_bound Cat hkd''
    have hoo : (if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p) < (PAtom.cupB P (S₁ ++ CAtom.old it inv :: S₂)).flen Cat ws := by
      rw [hfl]; split <;> omega
    have hloc : locateA Cat ws (S₁ ++ CAtom.old it inv :: S₂) (if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p) =
        some (it, inv, if kd'.2 then (kd'.1 - atomsFlen Cat ws S₁) + L - 1 - p
          else (kd'.1 - atomsFlen Cat ws S₁) + p) := by
      rw [locateA_append, if_neg (by split <;> omega)]
      simp only [locateA]
      rw [if_pos (by rw [hfl']; split <;> omega)]
      congr 3
      split <;> omega
    rw [hlet p hp, cvBack_chain_letter Cat K hs hS hd hS' htok
      (by rw [backL_at Cat ws A₁ A₂ _ hoo]; simp only [PAtom.back]; exact hloc) (hreg p hp)]
    rfl
  | cupA P S =>
    simp only [PAtom.port, Option.some.injEq] at hpb
    subst hpb
    have hPl : P < ws.length := hubTok_cup_lt K hs hS hd _ htok (PAtom.cupA P S) (by simp) P S rfl
    have hfl : (PAtom.cupA P S).flen Cat ws = plusLen Cat ws P := flen_cupA Cat ws P S hPl
    have h1 : kd'.1 + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hkd'
    set kdm : ℕ × Bool := (plusLen Cat ws P - kd'.1 - L, !kd'.2) with hkdm
    have hkm : kdm ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) := by
      rw [portOccs_true_eq]
      exact List.mem_map.mpr ⟨kd', hkd', by rw [hkdm, ← hL]⟩
    have hS₁ := (hubTok_cup_occs Cat K hF hs hS hd htok (a := .cupA P S) (by simp) rfl hq kdm).mp hkm
    obtain ⟨S₁, it, inv, S₂, rfl, hle₂, hkd''⟩ := mem_catomOccs_split Cat ws q _ 0 kdm hS₁
    simp only [Nat.zero_add] at hle₂ hkd''
    have hmem := (hubTok_cup_stack hs hS hd htok (a := .cupA P (S₁ ++ CAtom.old it inv :: S₂)) (by simp) rfl
      (CAtom.old it inv) (by simp)).1
    refine ⟨it, inv, _, hmem, hkd'', fun p hp => ?_⟩
    have hfl' : (CAtom.old it inv).flen Cat ws = plusLen Cat ws it.node := by
      have := (flen_old_any Cat ws it inv).trans (flatW_word_length Cat ws (hnl hmem))
      simpa only [PAtom.flen, PAtom.erase] using this
    have h2 : kdm.1 - atomsFlen Cat ws S₁ + plusLen Cat ws q ≤ plusLen Cat ws it.node := plusOcc_bound Cat hkd''
    have hnP : (Cat.flatW (ws.word P)).length = plusLen Cat ws P := flatW_word_length Cat ws hPl
    simp only [hkdm] at hle₂ h2 ⊢
    have hoo : (if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p) < (PAtom.cupA P (S₁ ++ CAtom.old it inv :: S₂)).flen Cat ws := by
      rw [hfl]; split <;> omega
    have hloc : locateA Cat ws (S₁ ++ CAtom.old it inv :: S₂)
        ((Cat.flatW (ws.word P)).length - 1 - (if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p)) =
        some (it, inv, if (!kd'.2) then (plusLen Cat ws P - kd'.1 - L - atomsFlen Cat ws S₁) + L - 1 - p
          else (plusLen Cat ws P - kd'.1 - L - atomsFlen Cat ws S₁) + p) := by
      rw [hnP, locateA_append, if_neg (by rw [hkd'def] at hle₂ h2 h1 ⊢; cases rev <;> simp at hle₂ h2 h1 ⊢ <;> omega)]
      simp only [locateA]
      rw [if_pos (by rw [hfl']; rw [hkd'def] at hle₂ h2 h1 ⊢; cases rev <;> simp at hle₂ h2 h1 ⊢ <;> omega)]
      congr 3
      rw [hkd'def] at hle₂ h2 h1 ⊢; cases rev <;> simp at hle₂ h2 h1 ⊢ <;> omega
    rw [hlet p hp, cvBack_chain_letter Cat K hs hS hd hS' htok
      (by rw [backL_at Cat ws A₁ A₂ _ hoo]; simp only [PAtom.back]; exact hloc) (hreg p hp)]
    rfl
  | gapM g => simp [PAtom.port] at hpb
  | corner cn => simp [PAtom.port] at hpb

end Hub

end SymPlGH.Paper.Section14Record
