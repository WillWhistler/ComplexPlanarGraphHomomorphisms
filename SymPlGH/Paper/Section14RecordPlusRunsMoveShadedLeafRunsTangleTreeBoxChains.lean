module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveChainRibbons
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots

/-!
# The chains of a tree put into a box (Lemma 14.40, (R3); Lemma 14.39(d), Lemma 14.22)

For a tree `t` put into a box (`Record.TreeBox`) the occurrences of the nodes of the program are chained in the new
diagram as in the old one, given the chains through the box (`Record.TreeBoxBlocks`): for a node below `n₀` every
occurrence in the box is chained to one at the far side of a fresh crossing, and two occurrences at items of `t` one
step apart in the old diagram are chained at the near sides of their fresh crossings; any two occurrences of a node
from `n₀` on are chained. The fresh crossing of an item reads at its near side the string as the item reads it
(`sideDual`). The old occurrences go forward to themselves, an occurrence at an item of `t` to the near side of its
fresh crossing (`tbFwdB`); the new ones go back to themselves, an occurrence at a side of a fresh crossing to the item,
an occurrence in the box to the item of the far side it is chained to. Then the new diagram has its chains
(`Record.TreeBox.chains`), and the occurrences of the nodes below `n₀` stand on the runs of old ones
(`Record.TreeBox.leafOcc_of`, `Record.TreeBox.newOcc_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The node of a key of a tree -/

mutual
/-- **Two items of a tree with the same key have the same node**, when its keys are distinct. -/
theorem RTree.ritems_key_node : ∀ t : RTree, t.keys.Nodup → ∀ it ∈ t.ritems, ∀ it' ∈ t.ritems,
    it.key = it'.key → it.node = it'.node
  | .equality cs, h => RForest.ritems_key_node cs h
  | .crossing κ p inv c, h => by
    have hnd : κ ∉ c.keys ∧ c.keys.Nodup := by simpa [RTree.keys] using h
    have ih := RTree.ritems_key_node c hnd.2
    have hno : ∀ it ∈ c.ritems, it.key ≠ κ := fun it hit he => hnd.1 (he ▸ RTree.ritems_key_mem c it hit)
    intro it hit it' hit' he
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit hit'
    rcases hit with rfl | hit | rfl <;> rcases hit' with rfl | hit' | rfl
    all_goals first
      | rfl
      | exact ih _ hit _ hit' he
      | exact absurd he.symm (hno _ hit')
      | exact absurd he (hno _ hit)
  | .readout _ _ _ _, _ => by
    intro it hit it' hit' _
    simp only [RTree.ritems, List.mem_singleton] at hit hit'
    rw [hit, hit']
  | .corner _, _ => by intro it hit; simp [RTree.ritems] at hit

theorem RForest.ritems_key_node : ∀ cs : RForest, cs.keys.Nodup → ∀ it ∈ (RTree.equality cs).ritems,
    ∀ it' ∈ (RTree.equality cs).ritems, it.key = it'.key → it.node = it'.node
  | .nil, _ => by intro it hit; simp [RTree.ritems, RForest.ritems] at hit
  | .cons t rest, h => by
    have hnd : t.keys.Nodup ∧ rest.keys.Nodup ∧ ∀ a ∈ t.keys, ∀ b ∈ rest.keys, a ≠ b := by
      simpa [RForest.keys, List.nodup_append] using h
    have h1 := RTree.ritems_key_node t hnd.1
    have h2 := RForest.ritems_key_node rest hnd.2.1
    have kr : ∀ it ∈ (RTree.equality rest).ritems, it.key ∈ rest.keys := fun it hit => by
      have := RTree.ritems_key_mem (.equality rest) it hit
      simpa [RTree.keys] using this
    intro it hit it' hit' he
    simp only [RTree.ritems, RForest.ritems, List.mem_append] at hit hit'
    have hit2 : ∀ x, x ∈ rest.ritems → x ∈ (RTree.equality rest).ritems := fun x hx => by
      simpa [RTree.ritems] using hx
    rcases hit with hit | hit <;> rcases hit' with hit' | hit'
    · exact h1 _ hit _ hit' he
    · exact absurd he (hnd.2.2 _ (RTree.ritems_key_mem t _ hit) _ (kr _ (hit2 _ hit')))
    · exact absurd he.symm (hnd.2.2 _ (RTree.ritems_key_mem t _ hit') _ (kr _ (hit2 _ hit)))
    · exact h2 _ (hit2 _ hit) _ (hit2 _ hit') he
end

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Occurrences read from the other end -/

/-- **An occurrence of `q` in the string of the node `p`, read from the other end of the string.** -/
theorem portOccs_flip_flat {ws : WordProgram} {q p : ℕ} (hq : q < ws.length) (hp : p < ws.length) {b : Bool}
    {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, b)) :
    kd.1 + (Cat.flatW (ws.word q)).length ≤ (Cat.flatW (ws.word p)).length ∧
    ((Cat.flatW (ws.word p)).length - kd.1 - (Cat.flatW (ws.word q)).length, !kd.2) ∈
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, !b) := by
  have e1 : ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length = (Cat.flatW (ws.word q)).length := by
    rw [Cat.word_flatAddr _ _ hq]; rfl
  have e2 : Cat.plen ws (Cat.flatAddr ws p, b) = (Cat.flatW (ws.word p)).length := by
    rw [plen_eq, Cat.word_flatAddr _ _ hp]; rfl
  have hle := occ_le Cat ws h
  have hm := portOccs_dualP Cat ws h
  simp only [PlusCatalogue.qLen] at hle hm
  rw [e1, e2] at hle hm
  exact ⟨hle, hm⟩

/-! ## The chains through the box -/

variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

/-- **The chains through the box** (see the head of the file). -/
structure Record.TreeBoxBlocks (Cat : PlusCatalogue P) (K : RecordKit) (r r' : Record) (t : RTree) (kf : ℕ → ℕ)
    (n₀ : ℕ) : Prop where
  boxOld : ∀ q, q < n₀ → 0 < Record.itemLen Cat r q → ∀ B, Record.WBlockAt Cat K r' q (.content r.faces.length B) →
    ∃ i off rev, i < t.ritems.length ∧ Record.WBlockAt Cat K r' q (.side (kf i) 1 off rev) ∧
      Record.WChainLinked Cat K r' q (.content r.faces.length B) (.side (kf i) 1 off rev)
  pairOld : ∀ q, q < n₀ → 0 < Record.itemLen Cat r q → ∀ κ c off rev κ' c' off' rev', κ ∈ t.keys → κ' ∈ t.keys →
    Record.WBlockAt Cat K r q (.side κ c off rev) → Record.WBlockAt Cat K r q (.side κ' c' off' rev') →
    Record.WStep Cat K r q (.side κ c off rev) (.side κ' c' off' rev') →
    Record.WChainLinked Cat K r' q (.side (kf (tIdx t κ c)) 0 off rev) (.side (kf (tIdx t κ' c')) 0 off' rev')
  newNode : ∀ q, n₀ ≤ q → q < r'.program.length → ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' →
    Record.WChainLinked Cat K r' q B B'

/-- **The old occurrences, forward**: an occurrence at an item of `t` to the near side of its fresh crossing. -/
def tbFwdB (t : RTree) (kf : ℕ → ℕ) : WBlock → WBlock
  | .content f B => .content f B
  | .side κ c off rev => if κ ∈ t.keys then .side (kf (tIdx t κ c)) 0 off rev else .side κ c off rev

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

/-- The node of the item `i` of `t`. -/
abbrev nd (i : ℕ) : ℕ := (tItem t i).node

theorem fresh_mem {i : ℕ} (hi : i < t.ritems.length) : (kf i, (tItem t i).node) ∈ Record.crossingItems r' :=
  (H.crossNew _ _).mpr (Or.inr ⟨i, hi, rfl, rfl⟩)

theorem fresh_node {i p : ℕ} (hi : i < t.ritems.length) (h : (kf i, p) ∈ Record.crossingItems r') :
    p = (tItem t i).node := by
  rcases (H.crossNew _ _).mp h with ⟨hc, -⟩ | ⟨j, hj, hk, rfl⟩
  · exact absurd hc (H.freshC i p hi)
  · rw [H.freshInj i j hi hj hk]

theorem fresh_noRead {i p d : ℕ} (hi : i < t.ritems.length) : (kf i, p, d) ∉ Record.readoutItems r' := fun h =>
  H.freshR i p d hi ((H.readNew _ _ _).mp h).1

/-- A key of `t` other than the fresh ones has no item in the new record. -/
theorem tkey_gone {κ p : ℕ} (hκ : κ ∈ t.keys) (hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ) :
    (κ, p) ∉ Record.crossingItems r' ∧ ∀ d, (κ, p, d) ∉ Record.readoutItems r' := by
  refine ⟨fun h => ?_, fun d h => ((H.readNew _ _ _).mp h).2 hκ⟩
  rcases (H.crossNew _ _).mp h with ⟨-, h2⟩ | ⟨i, hi, hk, -⟩
  · exact h2 hκ
  · exact hnf ⟨i, hi, hk.symm⟩

/-- **The node of a key of `t` in the old record is the node of its items.** -/
theorem tkey_node {i p : ℕ} (hi : i < t.ritems.length)
    (h : (tItem t i).key ∈ t.keys → ((tItem t i).key, p) ∈ Record.crossingItems r ∨
      ∃ d, ((tItem t i).key, p, d) ∈ Record.readoutItems r) : p = (tItem t i).node := by
  have hk : (tItem t i).key ∈ t.keys := RTree.ritems_key_mem t _ (tItem_mem hi)
  rcases h hk with hc | ⟨d, hc⟩
  · have := ((RTree.items_of_kn t).1 _ _ (H.ownC _ _ hc hk)).1
    exact RTree.ritems_key_node t H.tkeys _ this _ (tItem_mem hi) rfl
  · have := (RTree.items_of_kn t).2 _ _ _ (H.ownR _ _ _ hc hk)
    exact RTree.ritems_key_node t H.tkeys _ this _ (tItem_mem hi) rfl

/-- The item `i` of `t` is an item of the old record: a side of a crossing or a readout leaf. -/
theorem item_old {i : ℕ} (hi : i < t.ritems.length) :
    ((∃ p', ((tItem t i).key, p') ∈ Record.crossingItems r ∧ (tItem t i).sideCode < 2) ∨
      (∃ p' d, ((tItem t i).key, p', d) ∈ Record.readoutItems r ∧ (tItem t i).sideCode = 2)) ∧
    (((tItem t i).key, (tItem t i).node) ∈ Record.crossingItems r ∨
      ∃ d, ((tItem t i).key, (tItem t i).node, d) ∈ Record.readoutItems r) := by
  have hit := tItem_mem hi
  obtain ⟨h1, h2⟩ := RTree.ritems_itemKN t _ hit
  have ht : t ∈ r.trees := H.tmem
  cases hs : (tItem t i).side with
  | some b =>
    have hc : ((tItem t i).key, (tItem t i).node) ∈ Record.crossingItems r :=
      List.mem_flatMap.mpr ⟨t, ht, h1 b hs⟩
    refine ⟨.inl ⟨_, hc, ?_⟩, .inl hc⟩
    unfold RItem.sideCode; rw [hs]; cases b <;> simp [nearSide, farSide]
  | none =>
    obtain ⟨e, he⟩ := h2 hs
    have hc : ((tItem t i).key, (tItem t i).node, e) ∈ Record.readoutItems r :=
      List.mem_flatMap.mpr ⟨t, ht, he⟩
    refine ⟨.inr ⟨_, _, hc, ?_⟩, .inr ⟨e, hc⟩⟩
    unfold RItem.sideCode; rw [hs]; rfl

variable (hsdF : ∀ i, i < t.ritems.length →
  (Record.crossingInvs r').lookup (kf i) = some (!Record.sideDual r (tItem t i).key (tItem t i).sideCode))
include hsdF

theorem sd_near {i : ℕ} (hi : i < t.ritems.length) :
    Record.sideDual r' (kf i) 0 = Record.sideDual r (tItem t i).key (tItem t i).sideCode := by
  have h := hsdF i hi
  generalize Record.sideDual r (tItem t i).key (tItem t i).sideCode = b at h ⊢
  unfold Record.sideDual; rw [h]; simp

theorem sd_far {i : ℕ} (hi : i < t.ritems.length) :
    Record.sideDual r' (kf i) 1 = !Record.sideDual r (tItem t i).key (tItem t i).sideCode := by
  have h := hsdF i hi
  generalize Record.sideDual r (tItem t i).key (tItem t i).sideCode = b at h ⊢
  unfold Record.sideDual; rw [h]; rfl

omit hsdF in
/-- **A block at a side of a fresh crossing.** -/
theorem fresh_block {q i c off : ℕ} {rev : Bool} (hi : i < t.ritems.length)
    (h : Record.WBlockAt Cat K r' q (.side (kf i) c off rev)) :
    c < 2 ∧ (off, rev) ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program (tItem t i).node, Record.sideDual r' (kf i) c) := by
  obtain ⟨⟨p', hp', hc⟩ | ⟨p', d, hp', -⟩, p'', hp'', ho⟩ := h
  · refine ⟨hc, ?_⟩
    rcases hp'' with hp'' | ⟨d, hp''⟩
    · rw [H.fresh_node hi hp'', H.prog] at ho; exact ho
    · exact absurd hp'' (H.fresh_noRead hi)
  · exact absurd hp' (H.fresh_noRead hi)

theorem near_block {q i off : ℕ} {rev : Bool} (hi : i < t.ritems.length)
    (ho : (off, rev) ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program (tItem t i).node, Record.sideDual r (tItem t i).key (tItem t i).sideCode)) :
    Record.WBlockAt Cat K r' q (.side (kf i) 0 off rev) :=
  ⟨.inl ⟨_, H.fresh_mem hi, by omega⟩, _, .inl (H.fresh_mem hi), by rw [H.prog, H.sd_near hsdF hi]; exact ho⟩

theorem far_block {q i off : ℕ} {rev : Bool} (hi : i < t.ritems.length)
    (ho : (off, rev) ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program (tItem t i).node, !Record.sideDual r (tItem t i).key (tItem t i).sideCode)) :
    Record.WBlockAt Cat K r' q (.side (kf i) 1 off rev) :=
  ⟨.inl ⟨_, H.fresh_mem hi, by omega⟩, _, .inl (H.fresh_mem hi), by rw [H.prog, H.sd_far hsdF hi]; exact ho⟩

omit hsdF in
theorem item_block {q i off : ℕ} {rev : Bool} (hi : i < t.ritems.length)
    (ho : (off, rev) ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program (tItem t i).node, Record.sideDual r (tItem t i).key (tItem t i).sideCode)) :
    Record.WBlockAt Cat K r q (.side (tItem t i).key (tItem t i).sideCode off rev) :=
  ⟨(H.item_old hi).1, _, (H.item_old hi).2, ho⟩

omit hsdF in
/-- **The step across a fresh crossing**, from an occurrence at its near side to the same one at its far side. -/
theorem fresh_step {q i off : ℕ} {rev : Bool} (hi : i < t.ritems.length)
    (hle : off + Record.itemLen Cat r q ≤ Record.itemLen Cat r (tItem t i).node) :
    Record.WStep Cat K r' q
      (.side (kf i) 0 (Record.itemLen Cat r (tItem t i).node - off - Record.itemLen Cat r q) (!rev))
      (.side (kf i) 1 off rev) := by
  intro p hp
  rw [H.tbItemLen_eq] at hp
  simp only [Record.wLetter, H.tbItemLen_eq]
  refine ⟨rfl, .inl ⟨_, H.fresh_mem hi, rfl, rfl, ?_, ?_⟩⟩ <;> rw [H.tbItemLen_eq] <;> cases rev <;> simp <;> omega

end Record.TreeBox

/-- **An occurrence at a far side read back at its item**: the occurrence `(off, rev)` at the far side of the fresh
crossing of the item `i` is the occurrence read from the other end at the item. -/
def itemFlipB (Cat : PlusCatalogue P) (r : Record) (t : RTree) (q i off : ℕ) (rev : Bool) : WBlock :=
  .side (tItem t i).key (tItem t i).sideCode
    (Record.itemLen Cat r (tItem t i).node - off - Record.itemLen Cat r q) (!rev)

open Classical in
/-- **The new occurrences, back** (see the head of the file). -/
def tbBackB (Cat : PlusCatalogue P) (K : RecordKit) (r r' : Record) (t : RTree) (kf : ℕ → ℕ) (q : ℕ) :
    WBlock → WBlock
  | .content f B => if f < r.faces.length then .content f B else
      if h : ∃ x : ℕ × ℕ × Bool, x.1 < t.ritems.length ∧ Record.WBlockAt Cat K r' q (.side (kf x.1) 1 x.2.1 x.2.2) ∧
          Record.WChainLinked Cat K r' q (.content f B) (.side (kf x.1) 1 x.2.1 x.2.2) then
        itemFlipB Cat r t q (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2
      else .content f B
  | .side κ c off rev => if ∃ i, i < t.ritems.length ∧ kf i = κ then
      (if c = 0 then .side (tItem t (freshIdx t kf κ)).key (tItem t (freshIdx t kf κ)).sideCode off rev
        else itemFlipB Cat r t q (freshIdx t kf κ) off rev)
      else .side κ c off rev

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem block_old_iff {q f : ℕ} (hf : f < r.faces.length) (X : OccBlock) :
    Record.WBlockAt Cat K r' q (.content f X) ↔ Record.WBlockAt Cat K r q (.content f X) := by
  simp only [Record.WBlockAt, H.prog, H.nodeTagged_eq, H.content f hf, H.flen]
  constructor
  · rintro ⟨-, h⟩; exact ⟨hf, h⟩
  · rintro ⟨-, h⟩; exact ⟨by omega, h⟩

theorem wLetter_eq (q : ℕ) (B : WBlock) (p : ℕ) : Record.wLetter Cat r' q B p = Record.wLetter Cat r q B p := by
  cases B <;> simp only [Record.wLetter, H.prog, H.tbItemLen_eq]

theorem wLetter_fwd (q : ℕ) (B : WBlock) (p : ℕ) :
    Record.wLetter Cat r' q (tbFwdB t kf B) p = tbFwd t kf (Record.wLetter Cat r q B p) := by
  cases B with
  | content f X => simp only [tbFwdB, H.wLetter_eq]; rfl
  | side κ c off rev =>
    by_cases hκ : κ ∈ t.keys <;> simp [tbFwdB, tbFwd, hκ, Record.wLetter, H.tbItemLen_eq]

/-- A join of an old face with its reading goes to the join with the near side of the fresh crossing. -/
theorem joinFwd_cs {f κ c k : ℕ} {x : ℕ × ℕ} (h : Record.WJoin Cat K r (.content f x) (.side κ c k)) :
    Record.WJoin Cat K r' (.content f x) (tbFwd t kf (.side κ c k)) := by
  obtain ⟨hf, j, b, htg, hsl⟩ := h
  have hsl' : (Record.readingSlots Cat r' f)[j]? = some (nearSlot t kf (κ, c, k)) := by
    rw [H.slotsOld f hf, List.getElem?_map, hsl]; rfl
  have he : tbFwd t kf (.side κ c k) =
      .side (nearSlot t kf (κ, c, k)).1 (nearSlot t kf (κ, c, k)).2.1 (nearSlot t kf (κ, c, k)).2.2 := by
    simp only [tbFwd, nearSlot]; split <;> rfl
  rw [he]
  refine ⟨by rw [H.flen]; omega, j, b, ?_, hsl'⟩
  rw [H.prog, H.nodeTagged_eq, H.content f hf]; exact htg

/-- A join of two sides of a key off `t` is a join of the new record. -/
theorem joinFwd_ss {κ c k c' k' : ℕ} (hκ : κ ∉ t.keys) (h : Record.WJoin Cat K r (.side κ c k) (.side κ c' k')) :
    Record.WJoin Cat K r' (.side κ c k) (.side κ c' k') := by
  obtain ⟨-, hor⟩ := h
  rcases hor with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩
  · exact ⟨rfl, Or.inl ⟨p, (H.crossNew κ p).mpr (Or.inl ⟨hp, hκ⟩), rfl, rfl,
      by rw [H.tbItemLen_eq]; exact hk, by rw [H.tbItemLen_eq]⟩⟩
  · exact ⟨rfl, Or.inr ⟨p, d, (H.readNew κ p d).mpr ⟨hp, hκ⟩, rfl, rfl, by rw [H.tbReadoutPairs_eq]; exact hpr⟩⟩

variable (hsdF : ∀ i, i < t.ritems.length →
    (Record.crossingInvs r').lookup (kf i) = some (!Record.sideDual r (tItem t i).key (tItem t i).sideCode))
  (hsdO : ∀ κ, κ ∉ t.keys → (∀ i, i < t.ritems.length → κ ≠ kf i) →
    (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ)
  (hnd : ∀ i, i < t.ritems.length → (tItem t i).node < r.program.length)
include hsdF hsdO hnd

theorem sd_old {κ c : ℕ} (hκ : κ ∉ t.keys) (hf : ∀ i, i < t.ritems.length → κ ≠ kf i) :
    Record.sideDual r' κ c = Record.sideDual r κ c := by
  unfold Record.sideDual; rw [hsdO κ hκ hf]

/-- A key of the old record is no fresh key. -/
theorem old_not_fresh {κ : ℕ} (h : (∃ p, (κ, p) ∈ Record.crossingItems r) ∨ ∃ p d, (κ, p, d) ∈ Record.readoutItems r) :
    ∀ i, i < t.ritems.length → κ ≠ kf i := by
  rintro i hi rfl
  rcases h with ⟨p, hp⟩ | ⟨p, d, hp⟩
  · exact H.freshC i p hi hp
  · exact H.freshR i p d hi hp

/-- **A block of the old record at a key off `t` is a block of the new one.** -/
theorem side_old_block {q κ c off : ℕ} {rev : Bool} (hκ : κ ∉ t.keys)
    (h : Record.WBlockAt Cat K r q (.side κ c off rev)) : Record.WBlockAt Cat K r' q (.side κ c off rev) := by
  obtain ⟨hm, p', hp', ho⟩ := h
  have hnf : ∀ i, i < t.ritems.length → κ ≠ kf i := H.old_not_fresh hsdF hsdO hnd (by
    rcases hp' with hp' | ⟨d, hp'⟩
    · exact .inl ⟨p', hp'⟩
    · exact .inr ⟨p', d, hp'⟩)
  refine ⟨?_, p', ?_, by rw [H.prog, H.sd_old hsdF hsdO hnd hκ hnf]; exact ho⟩
  · rcases hm with ⟨p, hp, hc⟩ | ⟨p, d, hp, hc⟩
    · exact .inl ⟨p, (H.crossNew κ p).mpr (.inl ⟨hp, hκ⟩), hc⟩
    · exact .inr ⟨p, d, (H.readNew κ p d).mpr ⟨hp, hκ⟩, hc⟩
  · rcases hp' with hp' | ⟨d, hp'⟩
    · exact .inl ((H.crossNew κ p').mpr (.inl ⟨hp', hκ⟩))
    · exact .inr ⟨d, (H.readNew κ p' d).mpr ⟨hp', hκ⟩⟩

/-- **A block of the new record at a key off the fresh ones is a block of the old one.** -/
theorem side_new_block {q κ c off : ℕ} {rev : Bool} (hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ)
    (h : Record.WBlockAt Cat K r' q (.side κ c off rev)) :
    κ ∉ t.keys ∧ Record.WBlockAt Cat K r q (.side κ c off rev) := by
  obtain ⟨hm, p', hp', ho⟩ := h
  have hκ : κ ∉ t.keys := by
    intro hκ
    rcases hp' with hp' | ⟨d, hp'⟩
    · exact (H.tkey_gone hκ hnf).1 hp'
    · exact (H.tkey_gone hκ hnf).2 d hp'
  have hcr : ∀ p, (κ, p) ∈ Record.crossingItems r' → (κ, p) ∈ Record.crossingItems r := fun p hp => by
    rcases (H.crossNew κ p).mp hp with ⟨h1, -⟩ | ⟨i, hi, hk, -⟩
    · exact h1
    · exact absurd ⟨i, hi, hk.symm⟩ hnf
  have hrd : ∀ p d, (κ, p, d) ∈ Record.readoutItems r' → (κ, p, d) ∈ Record.readoutItems r := fun p d hp =>
    ((H.readNew κ p d).mp hp).1
  have hp'' : (κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r := by
    rcases hp' with hp' | ⟨d, hp'⟩
    · exact .inl (hcr _ hp')
    · exact .inr ⟨d, hrd _ _ hp'⟩
  have hnf' := H.old_not_fresh hsdF hsdO hnd (by
    rcases hp'' with hp'' | ⟨d, hp''⟩
    · exact .inl ⟨p', hp''⟩
    · exact .inr ⟨p', d, hp''⟩)
  refine ⟨hκ, ?_, p', hp'', by rw [← H.prog, ← H.sd_old hsdF hsdO hnd hκ hnf']; exact ho⟩
  rcases hm with ⟨p, hp, hc⟩ | ⟨p, d, hp, hc⟩
  · exact .inl ⟨p, hcr _ hp, hc⟩
  · exact .inr ⟨p, d, hrd _ _ hp, hc⟩

/-- **The far occurrence read back at its item**: a block of the old record, and the near occurrence of the fresh
crossing, one step before the far one. -/
theorem far_back {q i off : ℕ} {rev : Bool} (hq : q < r.program.length) (hi : i < t.ritems.length)
    (h : Record.WBlockAt Cat K r' q (.side (kf i) 1 off rev)) :
    Record.WBlockAt Cat K r q (itemFlipB Cat r t q i off rev) ∧
      Record.WBlockAt Cat K r' q (tbFwdB t kf (itemFlipB Cat r t q i off rev)) ∧
      Record.WChainLinked Cat K r' q (tbFwdB t kf (itemFlipB Cat r t q i off rev)) (.side (kf i) 1 off rev) := by
  obtain ⟨-, ho⟩ := H.fresh_block hi h
  rw [H.sd_far hsdF hi] at ho
  obtain ⟨hle, hfl⟩ := portOccs_flip_flat (Cat := Cat) hq (hnd i hi) ho
  simp only [Bool.not_not] at hfl
  have hfw : tbFwdB t kf (itemFlipB Cat r t q i off rev) =
      .side (kf i) 0 (Record.itemLen Cat r (tItem t i).node - off - Record.itemLen Cat r q) (!rev) := by
    simp only [itemFlipB, tbFwdB, if_pos (RTree.ritems_key_mem t _ (tItem_mem hi)), H.tIdx_item hi]
  have hnb := H.near_block hsdF hi hfl
  refine ⟨H.item_block hi hfl, by rw [hfw]; exact hnb, ?_⟩
  rw [hfw]
  exact Relation.EqvGen.rel _ _ ⟨hnb, h, H.fresh_step hi hle⟩

/-- **Every new occurrence is chained to the image of its image**, and goes back to an old occurrence. -/
theorem back_fwd {n₀ : ℕ} (hB : Record.TreeBoxBlocks Cat K r r' t kf n₀) {q : ℕ} (hq : q < n₀)
    (hn : 0 < Record.itemLen Cat r q) (hqr : q < r.program.length) {B : WBlock} (h : Record.WBlockAt Cat K r' q B) :
    Record.WBlockAt Cat K r q (tbBackB Cat K r r' t kf q B) ∧
      Record.WChainLinked Cat K r' q B (tbFwdB t kf (tbBackB Cat K r r' t kf q B)) := by
  cases B with
  | content f X =>
    by_cases hf : f < r.faces.length
    · simp only [tbBackB, if_pos hf, tbFwdB]
      exact ⟨(H.block_old_iff hf X).mp h, Relation.EqvGen.refl _⟩
    · have hfe : f = r.faces.length := by have := h.1; rw [H.flen] at this; omega
      subst hfe
      obtain ⟨i, off, rev, hi, hfar, hch⟩ := hB.boxOld q hq hn X h
      have hex : ∃ x : ℕ × ℕ × Bool, x.1 < t.ritems.length ∧
          Record.WBlockAt Cat K r' q (.side (kf x.1) 1 x.2.1 x.2.2) ∧
          Record.WChainLinked Cat K r' q (.content r.faces.length X) (.side (kf x.1) 1 x.2.1 x.2.2) :=
        ⟨(i, off, rev), hi, hfar, hch⟩
      simp only [tbBackB, if_neg hf, dif_pos hex]
      obtain ⟨hi', hfar', hch'⟩ := Classical.choose_spec hex
      obtain ⟨h1, -, h3⟩ := H.far_back hsdF hsdO hnd hqr hi' hfar'
      exact ⟨h1, hch'.trans _ _ _ (Relation.EqvGen.symm _ _ h3)⟩
  | side κ c off rev =>
    by_cases hfr : ∃ i, i < t.ritems.length ∧ kf i = κ
    · obtain ⟨i, hi, rfl⟩ := hfr
      have hfi := freshIdx_eq H.freshInj hi
      simp only [tbBackB, if_pos (show ∃ i', i' < t.ritems.length ∧ kf i' = kf i from ⟨i, hi, rfl⟩), hfi]
      obtain ⟨hc, ho⟩ := H.fresh_block hi h
      by_cases hc0 : c = 0
      · subst hc0
        rw [if_pos rfl]
        rw [H.sd_near hsdF hi] at ho
        refine ⟨H.item_block hi ho, ?_⟩
        simp only [tbFwdB, if_pos (RTree.ritems_key_mem t _ (tItem_mem hi)), H.tIdx_item hi]
        exact Relation.EqvGen.refl _
      · have hc1 : c = 1 := by omega
        subst hc1
        rw [if_neg hc0]
        obtain ⟨h1, -, h3⟩ := H.far_back hsdF hsdO hnd hqr hi h
        exact ⟨h1, Relation.EqvGen.symm _ _ h3⟩
    · obtain ⟨hκ, hb⟩ := H.side_new_block hsdF hsdO hnd hfr h
      simp only [tbBackB, if_neg hfr, tbFwdB, if_neg hκ]
      exact ⟨hb, Relation.EqvGen.refl _⟩

/-- **Every old step goes into a chain of the new record.** -/
theorem step_fwd {n₀ : ℕ} (hB : Record.TreeBoxBlocks Cat K r r' t kf n₀) {q : ℕ} (hq : q < n₀)
    (hn : 0 < Record.itemLen Cat r q) {B B' : WBlock} (hb : Record.WBlockAt Cat K r q B)
    (hb' : Record.WBlockAt Cat K r q B') (hs : Record.WStep Cat K r q B B') :
    Record.WChainLinked Cat K r' q (tbFwdB t kf B) (tbFwdB t kf B') := by
  cases B with
  | content f X =>
    have hf : f < r.faces.length := hb.1
    have hbn := (H.block_old_iff hf X).mpr hb
    cases B' with
    | content f' X' =>
      obtain ⟨rfl, hcs⟩ := hs
      refine Relation.EqvGen.rel _ _ ⟨hbn, (H.block_old_iff hf X').mpr hb', rfl, ?_⟩
      rw [H.prog, H.nodeTagged_eq, H.content f hf]; exact hcs
    | side κ c off rev =>
      have hJ : ∀ p < Record.itemLen Cat r' q, Record.WJoin Cat K r'
          (Record.wLetter Cat r' q (tbFwdB t kf (.content f X)) p)
          (Record.wLetter Cat r' q (tbFwdB t kf (.side κ c off rev)) p) := by
        intro p hp
        rw [H.tbItemLen_eq] at hp
        rw [H.wLetter_fwd, H.wLetter_fwd]
        exact H.joinFwd_cs (hs p hp)
      by_cases hκ : κ ∈ t.keys
      · obtain ⟨-, j, b, -, hsl⟩ := hs 0 hn
        obtain ⟨hi, hk, hc⟩ := H.tIdx_spec hf (List.mem_of_getElem? hsl) hκ
        simp only at hi hk hc
        simp only [tbFwdB, if_pos hκ] at hJ ⊢
        obtain ⟨-, p', hp', ho⟩ := hb'
        have hpn : p' = (tItem t (tIdx t κ c)).node := H.tkey_node hi (fun _ => by rw [hk]; exact hp')
        rw [hpn] at ho
        exact Relation.EqvGen.rel _ _ ⟨hbn, H.near_block hsdF hi (by rw [hk, hc]; exact ho), hJ⟩
      · simp only [tbFwdB, if_neg hκ] at hJ ⊢
        exact Relation.EqvGen.rel _ _ ⟨hbn, H.side_old_block hsdF hsdO hnd hκ hb', hJ⟩
  | side κ c off rev =>
    cases B' with
    | content f' X' => exact absurd hs id
    | side κ' c' off' rev' =>
      have hκκ : κ = κ' := (hs 0 hn).1
      subst hκκ
      by_cases hκ : κ ∈ t.keys
      · simp only [tbFwdB, if_pos hκ]
        exact hB.pairOld q hq hn κ c off rev κ c' off' rev' hκ hκ hb hb' hs
      · simp only [tbFwdB, if_neg hκ]
        refine Relation.EqvGen.rel _ _ ⟨H.side_old_block hsdF hsdO hnd hκ hb,
          H.side_old_block hsdF hsdO hnd hκ hb', fun p hp => ?_⟩
        rw [H.tbItemLen_eq] at hp
        rw [H.wLetter_eq, H.wLetter_eq]
        exact H.joinFwd_ss hκ (hs p hp)

/-- **The chains of the new diagram** (see the head of the file). -/
theorem chains {n₀ : ℕ} (hB : Record.TreeBoxBlocks Cat K r r' t kf n₀) (hr : PlusRunInvW Cat K r)
    (hnodes : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r) : Record.WRibbonsChain Cat K r' := by
  intro q hq hsh hocc B₁ B₂ h₁ h₂
  by_cases hqn : n₀ ≤ q
  · exact hB.newNode q hqn hq B₁ B₂ h₁ h₂
  have hq₀ : q < n₀ := by omega
  have hqr : q < r.program.length := by rw [← H.prog]; exact hq
  obtain ⟨p₀, x₀, hx₀⟩ := hocc
  have hn : 0 < Record.itemLen Cat r q := by
    have := (block_of_wOcc Cat K hq hx₀).1
    rw [H.tbItemLen_eq] at this; omega
  have hb₁ := H.back_fwd hsdF hsdO hnd hB hq₀ hn hqr h₁
  have hb₂ := H.back_fwd hsdF hsdO hnd hB hq₀ hn hqr h₂
  have hsh' : ¬ Record.SharedLeaf K r q := by rw [← H.tbShared_iff hnodes q]; exact hsh
  have hch := hr.chains q hqr hsh' ⟨0, _, wOcc_of_wBlockAt Cat K hqr hb₁.1 hn⟩ _ _ hb₁.1 hb₂.1
  exact wChainLinked_of_maps Cat K (tbBackB Cat K r r' t kf q) (tbFwdB t kf)
    (fun _ _ hX hY hs => H.step_fwd hsdF hsdO hnd hB hq₀ hn hX hY hs)
    (fun _ hX => (H.back_fwd hsdF hsdO hnd hB hq₀ hn hqr hX).2) h₁ h₂ hch

omit hsdF hsdO hnd in
/-- **A letter of an old occurrence, forward and back, is itself.** -/
theorem back_tbFwd {q p : ℕ} {B : WBlock} (hb : Record.WBlockAt Cat K r q B) :
    tbBack Cat K r r' t kf (tbFwd t kf (Record.wLetter Cat r q B p)) = Record.wLetter Cat r q B p ∧
      ¬ tbNew Cat K r r' t (tbFwd t kf (Record.wLetter Cat r q B p)) := by
  cases B with
  | content f X =>
    have hf : f < r.faces.length := hb.1
    simp only [Record.wLetter, tbFwd]
    refine ⟨H.tbBack_old hf _, fun h => ?_⟩
    have := h.1; omega
  | side κ c off rev =>
    simp only [Record.wLetter, tbFwd]
    refine ⟨?_, by by_cases hκ : κ ∈ t.keys <;> simp [hκ, tbNew]⟩
    obtain ⟨hm, -⟩ := hb
    by_cases hκ : κ ∈ t.keys
    · rw [if_pos hκ]
      have hit : ∃ it ∈ t.ritems, it.key = κ ∧ it.sideCode = c := by
        rcases hm with ⟨p', hp', hc⟩ | ⟨p', d, hp', hc⟩
        · obtain ⟨h0, h1⟩ := (RTree.items_of_kn t).1 _ _ (H.ownC _ _ hp' hκ)
          rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
          · exact ⟨_, h0, rfl, rfl⟩
          · exact ⟨_, h1, rfl, rfl⟩
        · exact ⟨_, (RTree.items_of_kn t).2 _ _ _ (H.ownR _ _ _ hp' hκ), rfl, by rw [hc]; rfl⟩
      obtain ⟨it, hit, rfl, rfl⟩ := hit
      obtain ⟨j, hj, rfl⟩ := idx_of_mem hit
      rw [H.tIdx_item hj, H.back_fresh_near hj]
    · rw [if_neg hκ]
      apply H.back_side_old
      rintro ⟨i, hi, rfl⟩
      rcases hm with ⟨p', hp', -⟩ | ⟨p', d, hp', -⟩
      · exact H.freshC i p' hi hp'
      · exact H.freshR i p' d hi hp'

/-- **An occurrence of a node below `n₀` in the new diagram lies on the run of an old occurrence.** -/
theorem leafOcc_of {n₀ : ℕ} (hB : Record.TreeBoxBlocks Cat K r r' t kf n₀) {q : ℕ} (hq : q < n₀)
    (hqr : q < r.program.length) {p : ℕ} {x : WPos} (hx : Record.WOcc Cat K r' q p x) :
    (∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (tbBack Cat K r r' t kf x)) ∧
      ¬ tbNew Cat K r r' t x := by
  have hq' : q < r'.program.length := by rw [H.prog]; exact hqr
  obtain ⟨hp, B, hb, rfl⟩ := block_of_wOcc Cat K hq' hx
  have hn : 0 < Record.itemLen Cat r q := by rw [H.tbItemLen_eq] at hp; omega
  obtain ⟨hb₀, hch⟩ := H.back_fwd hsdF hsdO hnd hB hq hn hqr hb
  have hl := link_of_wChain Cat K hq' hp hch
  rw [H.wLetter_fwd] at hl
  rw [H.tbItemLen_eq] at hp
  obtain ⟨e1, e2⟩ := H.back_tbFwd (p := p) hb₀
  refine ⟨⟨_, wOcc_of_wBlockAt Cat K hqr hb₀ hp, ?_⟩, fun hn => e2 (H.newClosed hl hn)⟩
  have := H.tbLinkBack hl
  rw [e1] at this
  exact Relation.EqvGen.symm _ _ this

/-- **A tree put into a box transfers the runs**, the nodes below `n₀` and the letters being old, given the chains
through the box, the passages of the fresh crossings, and no occurrence of a new letter. -/
theorem tbRunTransferL (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r')
    {ta : List Item} (hlm : r'.exprLegs K (Record.faceContent r' r.faces.length) = some ([], ta))
    (hw : itemsWord r'.program ta = mapTreeWord r'.program t)
    (hnodes : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r)
    (codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
      e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
      f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e')
    {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length) (hB : Record.TreeBoxBlocks Cat K r r' t kf n₀)
    (hr : PlusRunInvW Cat K r)
    (newLetters : ∀ q, n₀ ≤ q → (∃ c o, r'.program.getD q .empty = .letter c o) →
      ∀ p x, ¬ Record.WOcc Cat K r' q p x) :
    Record.RunTransfer Cat K r r' (tbBack Cat K r r' t kf) (tbEndFwd Cat r t π) (tbNew Cat K r r' t)
      (fun q => q < n₀ ∨ ∃ c o, r'.program.getD q .empty = .letter c o) where
  newClosed := fun _ _ h ha => H.newClosed h ha
  newArcs := fun _ hx hn => H.newArcs hx hn
  newStarts := fun _ hx hn haux => H.newStarts hinj htr hE hlm hx hn haux
  letter := fun _ hx hn => H.letterBack hx hn
  linkBack := fun _ _ h => H.tbLinkBack h
  linkEnd := fun _ _ hx hxn ha han h => H.tbLinkEnd hx hxn ha han h
  wend := fun _ ha => H.tbWend ha
  wend' := fun _ ha hn => H.tbWend' ha hn
  fbEnd := fun _ ha => H.fbEnd ha
  bfEnd := fun _ ha hn => H.bfEnd ha hn
  aux := fun _ ha hn => (H.auxStart hinj htr hE hlm hw ha hn).1
  start := fun _ ha hn => (H.auxStart hinj htr hE hlm hw ha hn).2
  codes := codes
  chains := H.chains hsdF hsdO hnd hB hr hnodes
  oldLeaf := fun _ h => .inr h
  oldLt := fun q _ hq => by rw [← H.prog]; exact hq
  oldNode := fun q _ => by rw [H.prog]
  shared := fun q _ => H.tbShared_iff hnodes q
  leafOcc := fun q hq p x hx => by
    by_cases h₀ : q < n₀
    · exact (H.leafOcc_of hsdF hsdO hnd hB h₀ (by omega) hx).1
    · rcases hq with hq | hq
      · exact absurd hq h₀
      · exact absurd hx (newLetters q (by omega) hq p x)
  newOcc := fun q hq p x hx => by
    by_cases h₀ : q < n₀
    · exact (H.leafOcc_of hsdF hsdO hnd hB h₀ (by omega) hx).2
    · rcases hq with hq | hq
      · exact absurd hq h₀
      · exact absurd hx (newLetters q (by omega) hq p x)

end Record.TreeBox

end SymPlGH.Paper.Section14Record
