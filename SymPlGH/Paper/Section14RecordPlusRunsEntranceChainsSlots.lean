module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsFaces
public import SymPlGH.Paper.Section14RecordPlusRunsChainWhole
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots

/-!
# Occurrences at the target of a content and at the sides of its reading (Lemma 14.40, (R3))

The ports of the target of a content are the ports of its items, one for each item (`ports_split_items`), and the
letters of the reading of a face stand item by item at the letters of the target (`slots_at`). When an item of the
target and the item of the reading at its place are the same node read as the side reads it, or a dual of the node
of the side read the other way (`ItemSide`), an occurrence of a node in the port of the target item is the
occurrence of the node of the side in the port of the side, or the item is the node itself (`itemSide_occ`); an
occurrence of a node at the target, letter by letter at the target letters there, is joined to the occurrence at the
side by one step of the diagram (`wStep_tgt_side`). Chains inside a content are chains of the diagram
(`wChain_of_chainO`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The node of an item. -/
def chNode : Item → ℕ
  | .node a _ => a
  | .wire _ => 0

/-- **The ports of the items of a target**, one for each item. -/
theorem ports_split_items {ws : WordProgram} : ∀ (items : List Item), (∀ it ∈ items, ∃ a b, it = .node a b) →
    ∀ {L R : List (ℕ × Bool)} {w : ℕ × Bool}, Cat.ports ws items = L ++ w :: R →
      ∃ i, ∃ hi : i < items.length, (∃ a b, items[i] = .node a b ∧ w = (Cat.flatAddr ws a, b)) ∧
        L = Cat.ports ws (items.take i)
  | [], _, L, R, w, h => by
    simp only [PlusCatalogue.ports, List.flatMap_nil] at h
    exact absurd h.symm (by simp)
  | it :: items, hn, L, R, w, h => by
    obtain ⟨a, b, rfl⟩ := hn it (List.mem_cons_self ..)
    have e : Cat.ports ws (Item.node a b :: items) = (Cat.flatAddr ws a, b) :: Cat.ports ws items := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
    rw [e] at h
    cases L with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨0, by simp, ⟨a, b, rfl, h.1.symm⟩, by simp [PlusCatalogue.ports]⟩
    | cons l L =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨i, hi, ⟨a', b', h1, h2⟩, h3⟩ := ports_split_items items (fun it' h' => hn it' (List.mem_cons_of_mem _ h'))
        h.2
      refine ⟨i + 1, by simp; omega, ⟨a', b', by simpa using h1, h2⟩, ?_⟩
      rw [List.take_succ_cons, ← h.1, h3]
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]

variable (Cat) in
/-- The letters of a list of items of a reading. -/
def chSlotsOf (r : Record) (J : List RItem) : List (ℕ × ℕ × ℕ) :=
  J.flatMap fun it => (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)

/-- **The letters of the reading stand item by item at the letters of the target.** -/
theorem slots_at {r : Record} : ∀ (items : List Item) (J : List RItem),
    List.Forall₂ (fun it rit => Cat.pLen r.program (Cat.ports r.program [it]) = Record.itemLen Cat r rit.node)
      items J →
    ∀ i (hi : i < items.length) (hj : i < J.length) k, k < Record.itemLen Cat r J[i].node →
      (chSlotsOf Cat r J)[Cat.pLen r.program (Cat.ports r.program (items.take i)) + k]? = some (J[i].key, J[i].sideCode, k)
  | [], [], .nil, i, hi, _, _, _ => by simp at hi
  | it :: items, rit :: J, .cons h hr, i, hi, hj, k, hk => by
    have e : chSlotsOf Cat r (rit :: J) = (List.range (Record.itemLen Cat r rit.node)).map
        (fun k => (rit.key, rit.sideCode, k)) ++ chSlotsOf Cat r J := by simp [chSlotsOf]
    rw [e]
    cases i with
    | zero =>
      simp only [List.take_zero, List.getElem_cons_zero] at hk ⊢
      rw [show Cat.pLen r.program (Cat.ports r.program []) = 0 by simp [PlusCatalogue.ports, PlusCatalogue.pLen],
        Nat.zero_add, List.getElem?_append_left (by simpa using hk)]
      simp [hk]
    | succ i =>
      simp only [List.getElem_cons_succ] at hk ⊢
      have ht : Cat.pLen r.program (Cat.ports r.program ((it :: items).take (i + 1))) =
          Cat.pLen r.program (Cat.ports r.program [it]) + Cat.pLen r.program (Cat.ports r.program (items.take i)) := by
        rw [List.take_succ_cons, show it :: items.take i = [it] ++ items.take i from rfl, chPorts_append, pLen_append]
      rw [ht, h, Nat.add_assoc, List.getElem?_append_right (by simp), List.length_map, List.length_range,
        Nat.add_sub_cancel_left]
      exact slots_at items J hr i (by simp at hi; omega) (by simp at hj; omega) k hk

variable (Cat) in
/-- **An item of a target against the item of the reading at its place**: the node of a side, read as the side
reads it, or a dual of the node of the side read the other way. -/
def ItemSide (r : Record) (it : Item) (rit : RItem) : Prop :=
  ∃ a b, it = .node a b ∧ a < r.program.length ∧ rit.node < r.program.length ∧
    Cat.flatLen r.program a = Cat.flatLen r.program rit.node ∧
    ((rit.key, rit.node) ∈ Record.crossingItems r ∧ rit.sideCode < 2 ∨
      ∃ d, (rit.key, rit.node, d) ∈ Record.readoutItems r ∧ rit.sideCode = 2) ∧
    (∃ c o, r.program.getD rit.node .empty = .letter c o) ∧
    ((a = rit.node ∧ b = Record.sideDual r rit.key rit.sideCode) ∨
      (r.program.getD a .empty = .dual rit.node ∧ b = !Record.sideDual r rit.key rit.sideCode))

theorem ItemSide.pLen {r : Record} {it : Item} {rit : RItem} (h : ItemSide Cat r it rit) :
    Cat.pLen r.program (Cat.ports r.program [it]) = Record.itemLen Cat r rit.node := by
  obtain ⟨a, b, rfl, ha, -, hl, -⟩ := h
  rw [show Cat.ports r.program [Item.node a b] = [(Cat.flatAddr r.program a, b)] by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts], pLen_single, plen_flatAddr ha, hl]
  rfl

section Occ

variable {r : Record} (hP : ProgramOfLeaves r.program) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
include hP hFC hFR

/-- **An occurrence in the port of an item of the target** is the occurrence of the node of the side at the place,
or the item is the node itself. -/
theorem itemSide_occ {it : Item} {rit : RItem} (h : ItemSide Cat r it rit) {a : ℕ} {b : Bool}
    (he : it = .node a b) {q : ℕ} (hq : q < r.program.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program a, b)) :
    (q = rit.node ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program rit.node, Record.sideDual r rit.key rit.sideCode)) ∨
    (q = a ∧ r.program.getD a .empty = .dual rit.node) := by
  set ws := r.program
  have hB := backward_of_leaves ws hP
  obtain ⟨a', b', he', ha, hn, hl, -, ⟨c0, o0, hc0⟩, hcase⟩ := h
  rw [he] at he'
  simp only [Item.node.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  have hr : ProgReach ws a q := by
    by_contra hr
    rw [portOccs_noReach hP hFR ha hq hr b] at hk; simp at hk
  have leafn : ∀ q', ProgReach ws rit.node q' → q' = rit.node :=
    fun q' h => (progReach_leaf_iff (fun a b h => by rw [hc0] at h; cases h)
      (fun a h => by rw [hc0] at h; cases h)).mp h
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hd, hb⟩
  · exact .inl ⟨leafn q hr, hk⟩
  · cases hr with
    | refl => exact .inr ⟨rfl, hd⟩
    | catL h _ => rw [hd] at h; cases h
    | catR h _ => rw [hd] at h; cases h
    | dual h hr' =>
      rw [hd] at h
      cases h
      have hqn := leafn q hr'
      subst hqn
      left
      refine ⟨rfl, ?_⟩
      have haq : a ≠ rit.node := by intro e; rw [e, hc0] at hd; cases hd
      have e := (hFC ws hB a ha rit.node hn).2.1 rit.node hd
      have hlen : ((Cat.plusProgram ws).word (Cat.flatAddr ws a)).length =
          ((Cat.plusProgram ws).word (Cat.flatAddr ws rit.node)).length := by
        rw [length_word_flatAddr ha, length_word_flatAddr hn]; exact hl
      cases hs : Record.sideDual r rit.key rit.sideCode
      · -- the item is read reversed: its occurrences are those of the side, reversed twice
        rw [hs] at hb
        simp only [Bool.not_false] at hb
        subst hb
        rw [portOccs_true_flip, e, if_neg haq, List.nil_append, portOccs_true_flip] at hk
        obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
        obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp hk0
        have hle := portOccs_le_length _ _ _ k1 hk1
        simp only [portWordAt, Bool.false_eq_true, ite_false] at hle
        rw [hlen]
        obtain ⟨k1a, k1b⟩ := k1
        simp only [Bool.not_not]
        convert hk1 using 2
        simp only at hle ⊢
        omega
      · rw [hs] at hb
        simp only [Bool.not_true] at hb
        subst hb
        rw [e, if_neg haq, List.nil_append] at hk
        exact hk

end Occ

/-! ## Steps of the diagram -/

/-- **Chains inside a content are chains of the diagram.** -/
theorem wChain_of_chainO {r : Record} {f q : ℕ} (hf : f < r.faces.length) {B₁ B₂ : OccBlock}
    (h : ChainO Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 (Cat.flatAddr r.program q) B₁ B₂) :
    Record.WChainLinked Cat K r q (.content f B₁) (.content f B₂) := by
  have h' := h.chainLinked
  clear h
  induction h' with
  | rel a b hab =>
    exact Relation.EqvGen.rel _ _ ⟨⟨hf, hab.1⟩, ⟨hf, hab.2.1⟩, ⟨rfl, hab.2.2⟩⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **An occurrence at the target joined to the occurrence at the side of the reading at its place.** -/
theorem wStep_tgt_side {r : Record} {f q : ℕ} (hf : f < r.faces.length) (hq : q < r.program.length)
    {W L R : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool} {TB : OccBlock}
    (ht : TgtBlockAt (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) W
      (Cat.flatAddr r.program q) TB L w R kd) {κ c : ℕ}
    (hslot : ∀ k < Cat.plen r.program w,
      (Record.readingSlots Cat r f)[Cat.pLen r.program L + k]? = some (κ, c, k)) :
    Record.WStep Cat K r q (.content f TB) (.side κ c kd.1 kd.2) := by
  obtain ⟨-, hk, -, hlet⟩ := ht
  intro p hp
  have hqL : Record.itemLen Cat r q = Cat.qLen r.program (Cat.flatAddr r.program q) := itemLen_eq_qLen hq
  have hp' : p < Cat.qLen r.program (Cat.flatAddr r.program q) := by rw [← hqL]; exact hp
  have h1 := hlet p hp'
  have hlt := runOccPos_lt Cat r.program _ hk hp'
  have h2 := hslot _ hlt
  refine ⟨hf, Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd p, ?_⟩
  have hx : ∃ b, (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[
      Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB p, b) := by
    unfold tgtL at h1
    rw [List.getElem?_map] at h1
    cases e : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[
        Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? with
    | none => rw [e] at h1; simp at h1
    | some z => rw [e] at h1; simp only [Option.map_some, Option.some.injEq] at h1; exact ⟨z.2, by rw [← h1]⟩
  obtain ⟨b, hb⟩ := hx
  refine ⟨b, ?_, ?_⟩
  · simpa [Record.wLetter] using hb
  · rw [h2]
    simp only [Record.wLetter, PlusCatalogue.occPos, hqL]

end SymPlGH.Paper.Section14Record
