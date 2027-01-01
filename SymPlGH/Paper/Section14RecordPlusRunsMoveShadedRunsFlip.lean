module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRerootItems
public import SymPlGH.Paper.Section14RecordPlusRunsLinks

/-!
# Exchanging the two sides of crossings renames the letters (Lemma 14.39(d))

Let `r'` be a record with the program, the expressions, the contents and the trees of `r`, except that the
crossings of the keys `S` have their passages inverted, and every item of a reading at a key of `S` has its side
exchanged (`Record.FlipItems`). The crossing of a key joins the letter `k` of its near side to the letter `L - 1 - k`
of its far side, and the side of an item reads the dual of the string of its node exactly when its passage and its
side say so; both are kept when the sides and the passage are exchanged together. On the letters of the diagram the
exchange is `flipW S`, the letter `k` of the side `c` of a key of `S` going to the letter `k` of the other side; it is
its own inverse and takes the letters, the joins, the ends and the occurrences of each diagram to those of the other
(`runIso_flip`). So the exchange keeps the runs of the diagram (`Record.FlipItems.runLink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The renaming -/

/-- An item with its side exchanged when its key lies in `S`. -/
def flipItem (S : List ℕ) (it : RItem) : RItem :=
  if it.key ∈ S then ⟨it.key, it.side.map (!·), it.node⟩ else it

/-- The side code of an item with its side exchanged when its key lies in `S`. -/
def flipSideCode (S : List ℕ) (κ c : ℕ) : ℕ := if κ ∈ S then swapCode c else c

theorem flipCode_flipCode (S : List ℕ) (κ c : ℕ) : flipSideCode S κ (flipSideCode S κ c) = c := by
  unfold flipSideCode; split_ifs
  · exact swapCode_swapCode c
  · rfl

theorem flipCode_lt_two {S : List ℕ} {κ c : ℕ} : flipSideCode S κ c < 2 ↔ c < 2 := by
  unfold flipSideCode; split_ifs
  · exact swapCode_lt_two
  · exact Iff.rfl

theorem flipCode_eq_two {S : List ℕ} {κ c : ℕ} : flipSideCode S κ c = 2 ↔ c = 2 := by
  unfold flipSideCode; split_ifs
  · exact swapCode_eq_two
  · exact Iff.rfl

/-- **The letters of the diagram after the exchange**: the letter `k` of the side `c` of a key of `S` goes to the
letter `k` of the other side; every other letter stays. -/
def flipW (S : List ℕ) : WPos → WPos
  | .content f x => .content f x
  | .side κ c k => .side κ (flipSideCode S κ c) k

theorem flipW_inv (S : List ℕ) (x : WPos) : flipW S (flipW S x) = x := by
  cases x with
  | content f x => rfl
  | side κ c k => simp [flipW, flipCode_flipCode]

/-- The occurrences of the nodes after the exchange. -/
def flipB (S : List ℕ) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev => .side κ (flipSideCode S κ c) off rev

theorem flipB_inv (S : List ℕ) (X : WBlock) : flipB S (flipB S X) = X := by
  cases X with
  | content f X => rfl
  | side κ c off rev => simp [flipB, flipCode_flipCode]

theorem sideCode_flipItem (S : List ℕ) (it : RItem) : (flipItem S it).sideCode = flipSideCode S it.key it.sideCode := by
  unfold flipItem flipSideCode
  obtain ⟨κ, s, p⟩ := it
  by_cases hk : κ ∈ S
  · rcases s with _ | _ | _ <;> simp [hk, RItem.sideCode, swapCode, nearSide, farSide, readSide]
  · simp [hk]

@[simp] theorem flipItem_key (S : List ℕ) (it : RItem) : (flipItem S it).key = it.key := by
  unfold flipItem; split_ifs <;> rfl

@[simp] theorem flipItem_node (S : List ℕ) (it : RItem) : (flipItem S it).node = it.node := by
  unfold flipItem; split_ifs <;> rfl

/-! ## The operation -/

/-- **The sides of the crossings of the keys `S` exchanged**, from `r` to `r'`: the program, the expressions and the
forms stay; every item of a reading at a key of `S` has its side exchanged; the crossings and the readout leaves stay,
and the passages of the crossings of the keys of `S` are inverted. -/
structure Record.FlipItems (S : List ℕ) (r r' : Record) : Prop where
  program : r'.program = r.program
  exprs : r'.exprs = r.exprs
  forms : r'.forms = r.forms
  faces : r'.faces = r.faces.map fun f => (f.1, f.2.1.map (List.map (flipItem S)), f.2.2)
  crossings : ∀ x, x ∈ Record.crossingItems r' ↔ x ∈ Record.crossingItems r
  readouts : ∀ x, x ∈ Record.readoutItems r' ↔ x ∈ Record.readoutItems r
  invs : ∀ κ, (Record.crossingInvs r').lookup κ =
    ((Record.crossingInvs r).lookup κ).map fun inv => if κ ∈ S then !inv else inv

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

section Flip

variable {Cat K} {S : List ℕ} {r r' : Record} (h : Record.FlipItems S r r')
include h

theorem Record.FlipItems.face_getD (f : ℕ) :
    r'.faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1.map (List.map (flipItem S)),
        (r.faces.getD f ([], [], 0)).2.2) := by
  rw [h.faces, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? <;> rfl

theorem Record.FlipItems.same : Record.SameContents r r' where
  program := h.program
  exprs := h.exprs
  faces := by rw [h.faces, List.length_map]
  content f := by unfold Record.faceContent; rw [h.face_getD]
  forms := h.forms

theorem Record.FlipItems.itemLen (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [h.program]

theorem Record.FlipItems.readoutPairs : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h.program, h.itemLen, ih]

theorem Record.FlipItems.readingSlots (f : ℕ) :
    Record.readingSlots Cat r' f =
      (Record.readingSlots Cat r f).map fun s => (s.1, flipSideCode S s.1 s.2.1, s.2.2) := by
  unfold Record.readingSlots Record.faceReading
  rw [h.face_getD]
  have e : ((r.faces.getD f ([], [], 0)).2.1.map (List.map (flipItem S))).reverse.flatten =
      ((r.faces.getD f ([], [], 0)).2.1.reverse.flatten).map (flipItem S) := by
    simp [List.map_flatten, List.map_reverse]
  simp only []
  rw [e, List.flatMap_map, List.map_flatMap]
  congr 1
  funext it
  rw [h.itemLen, List.map_map, flipItem_node]
  apply List.map_congr_left
  intro k _
  simp [sideCode_flipItem]

theorem Record.FlipItems.cross_iff {κ p : ℕ} :
    (κ, p) ∈ Record.crossingItems r' ↔ (κ, p) ∈ Record.crossingItems r := h.crossings _

theorem Record.FlipItems.read_iff {κ p d : ℕ} :
    (κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r := h.readouts _

/-- **The side of an item reads the same string after the exchange.** -/
theorem Record.FlipItems.sideDual (κ c : ℕ) :
    Record.sideDual r' κ (flipSideCode S κ c) = Record.sideDual r κ c := by
  unfold Record.sideDual
  rw [h.invs κ]
  cases (Record.crossingInvs r).lookup κ with
  | none =>
    simp only [Option.map_none]
    generalize flipSideCode S κ c = c'
    rcases c with _ | _ | c <;> rcases c' with _ | _ | c' <;> rfl
  | some inv =>
    simp only [Option.map_some, flipSideCode]
    by_cases hN : κ ∈ S
    · rcases c with _ | _ | c <;> simp [hN, swapCode]
    · rcases c with _ | _ | c <;> simp [hN]

theorem Record.FlipItems.content_letter (f : ℕ) (x : ℕ × ℕ) :
    Record.WLetter Cat K r' (.content f x) ↔ Record.WLetter Cat K r (.content f x) := by
  simp only [Record.WLetter, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.FlipItems.content_join (f f' : ℕ) (x y : ℕ × ℕ) :
    Record.WJoin Cat K r' (.content f x) (.content f' y) ↔ Record.WJoin Cat K r (.content f x) (.content f' y) := by
  simp only [Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.FlipItems.content_end (f : ℕ) (x : ℕ × ℕ) :
    Record.WEnd Cat K r' (.content f x) ↔ Record.WEnd Cat K r (.content f x) := by
  simp only [Record.WEnd, h.same.faces, contentTagged_of_same h.same]

theorem Record.FlipItems.content_occ (q p f : ℕ) (x : ℕ × ℕ) :
    Record.WOcc Cat K r' q p (.content f x) ↔ Record.WOcc Cat K r q p (.content f x) := by
  simp only [Record.WOcc, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.FlipItems.sideAux {κ k : ℕ} :
    Record.WSideAux Cat r' κ k ↔ Record.WSideAux Cat r κ k := by
  simp only [Record.WSideAux, h.read_iff, h.itemLen, h.readoutPairs, h.program]

theorem Record.FlipItems.sideStart {κ k : ℕ} :
    Record.WSideStart Cat r' κ k ↔ Record.WSideStart Cat r κ k := by
  simp only [Record.WSideStart, h.read_iff, h.itemLen, h.readoutPairs, h.program]

theorem Record.FlipItems.side_letter {κ c k : ℕ} :
    Record.WLetter Cat K r' (.side κ (flipSideCode S κ c) k) ↔ Record.WLetter Cat K r (.side κ c k) := by
  simp only [Record.WLetter, h.cross_iff, h.read_iff, h.itemLen, flipCode_lt_two, flipCode_eq_two]

theorem Record.FlipItems.side_end {κ c k : ℕ} :
    Record.WEnd Cat K r' (.side κ (flipSideCode S κ c) k) ↔ Record.WEnd Cat K r (.side κ c k) := by
  simp only [Record.WEnd, h.read_iff, h.itemLen, flipCode_eq_two, h.readoutPairs]

theorem Record.FlipItems.side_occ {q p κ c k : ℕ} :
    Record.WOcc Cat K r' q p (.side κ (flipSideCode S κ c) k) ↔ Record.WOcc Cat K r q p (.side κ c k) := by
  simp only [Record.WOcc, h.cross_iff, h.read_iff, h.itemLen, flipCode_lt_two, flipCode_eq_two,
    h.program, h.sideDual]

/-- **A join of two sides**, after the exchange: the same join, read the other way round on a crossing whose sides
are exchanged. -/
theorem Record.FlipItems.side_join_dir {κ c k κ' c' k' : ℕ}
    (hj : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) :
    (κ ∈ S ∧ c < 2 → Record.WJoin Cat K r' (.side κ' (flipSideCode S κ' c') k') (.side κ (flipSideCode S κ c) k)) ∧
    (¬ (κ ∈ S ∧ c < 2) → Record.WJoin Cat K r' (.side κ (flipSideCode S κ c) k) (.side κ' (flipSideCode S κ' c') k')) := by
  simp only [Record.WJoin] at hj
  obtain ⟨rfl, hj⟩ := hj
  rcases hj with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hkk⟩
  · by_cases hN : κ ∈ S
    · have e₀ : flipSideCode S κ 0 = 1 := by simp [flipSideCode, hN, swapCode]
      have e₁ : flipSideCode S κ 1 = 0 := by simp [flipSideCode, hN, swapCode]
      rw [e₀, e₁]
      refine ⟨fun _ => ?_, fun hn => absurd ⟨hN, by omega⟩ hn⟩
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, h.cross_iff.mpr hp, rfl, rfl, by rw [h.itemLen]; omega, by rw [h.itemLen]; omega⟩⟩
    · have e₀ : flipSideCode S κ 0 = 0 := by simp [flipSideCode, hN]
      have e₁ : flipSideCode S κ 1 = 1 := by simp [flipSideCode, hN]
      rw [e₀, e₁]
      refine ⟨fun hc => absurd hc.1 hN, fun _ => ?_⟩
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, h.cross_iff.mpr hp, rfl, rfl, by rw [h.itemLen]; omega, by rw [h.itemLen]⟩⟩
  · have e₂ : flipSideCode S κ 2 = 2 := flipCode_eq_two.mpr rfl
    rw [e₂]
    refine ⟨fun hc => absurd hc.2 (by omega), fun _ => ?_⟩
    unfold Record.WJoin
    exact ⟨rfl, .inr ⟨p, d, h.read_iff.mpr hp, rfl, rfl, by rw [h.readoutPairs]; exact hkk⟩⟩

theorem Record.FlipItems.side_join {κ c k κ' c' k' : ℕ}
    (hj : Record.WJoin Cat K r (.side κ c k) (.side κ' c' k')) :
    Record.WLinked Cat K r' (.side κ (flipSideCode S κ c) k) (.side κ' (flipSideCode S κ' c') k') := by
  by_cases hc : κ ∈ S ∧ c < 2
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((h.side_join_dir hj).1 hc))
  · exact Relation.EqvGen.rel _ _ ((h.side_join_dir hj).2 hc)

/-- **A join of a content and a side**, after the exchange. -/
theorem Record.FlipItems.content_side_join {f κ c k : ℕ} {x : ℕ × ℕ}
    (hab : Record.WJoin Cat K r (.content f x) (.side κ c k)) :
    Record.WJoin Cat K r' (.content f x) (.side κ (flipSideCode S κ c) k) := by
  simp only [Record.WJoin] at hab
  obtain ⟨hf, j, b, hj, hs⟩ := hab
  simp only [Record.WJoin]
  refine ⟨by rw [h.same.faces]; exact hf, j, b, by rw [contentTagged_of_same h.same, h.program]; exact hj, ?_⟩
  rw [h.readingSlots, List.getElem?_map, hs]; rfl

theorem Record.FlipItems.side_join' {κ c k κ' c' k' : ℕ}
    (hj : Record.WJoin Cat K r' (.side κ c k) (.side κ' c' k')) :
    Record.WLinked Cat K r (.side κ (flipSideCode S κ c) k) (.side κ' (flipSideCode S κ' c') k') := by
  simp only [Record.WJoin] at hj
  obtain ⟨rfl, hj⟩ := hj
  rcases hj with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hkk⟩
  · rw [h.cross_iff] at hp
    rw [h.itemLen] at hk ⊢
    by_cases hN : κ ∈ S
    · have e₀ : flipSideCode S κ 0 = 1 := by simp [flipSideCode, hN, swapCode]
      have e₁ : flipSideCode S κ 1 = 0 := by simp [flipSideCode, hN, swapCode]
      rw [e₀, e₁]
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, hp, rfl, rfl, by omega, by omega⟩⟩
    · have e₀ : flipSideCode S κ 0 = 0 := by simp [flipSideCode, hN]
      have e₁ : flipSideCode S κ 1 = 1 := by simp [flipSideCode, hN]
      rw [e₀, e₁]
      refine Relation.EqvGen.rel _ _ ?_
      unfold Record.WJoin
      exact ⟨rfl, .inl ⟨p, hp, rfl, rfl, hk, rfl⟩⟩
  · rw [h.read_iff] at hp
    have e₂ : flipSideCode S κ 2 = 2 := flipCode_eq_two.mpr rfl
    rw [e₂]
    refine Relation.EqvGen.rel _ _ ?_
    unfold Record.WJoin
    exact ⟨rfl, .inr ⟨p, d, hp, rfl, rfl, by rw [← h.readoutPairs]; exact hkk⟩⟩

theorem Record.FlipItems.content_block (q f : ℕ) (X : OccBlock) :
    Record.WBlockAt Cat K r' q (.content f X) ↔ Record.WBlockAt Cat K r q (.content f X) := by
  simp only [Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.FlipItems.side_block {q κ c off : ℕ} {rev : Bool} :
    Record.WBlockAt Cat K r' q (.side κ (flipSideCode S κ c) off rev) ↔ Record.WBlockAt Cat K r q (.side κ c off rev) := by
  simp only [Record.WBlockAt, h.cross_iff, h.read_iff, flipCode_lt_two, flipCode_eq_two, h.program, h.sideDual]

theorem Record.FlipItems.block {q : ℕ} {X : WBlock} (hX : Record.WBlockAt Cat K r q X) :
    Record.WBlockAt Cat K r' q (flipB S X) := by
  cases X with
  | content f A => exact (h.content_block q f A).mpr hX
  | side κ c off rev => exact h.side_block.mpr hX

theorem Record.FlipItems.block' {q : ℕ} {X : WBlock} (hX : Record.WBlockAt Cat K r' q X) :
    Record.WBlockAt Cat K r q (flipB S X) := by
  cases X with
  | content f A => exact (h.content_block q f A).mp hX
  | side κ c off rev =>
    show Record.WBlockAt Cat K r q (.side κ (flipSideCode S κ c) off rev)
    rw [← h.side_block, flipCode_flipCode]; exact hX

/-- **A step of a chain, after the exchange.** -/
theorem Record.FlipItems.step (q : ℕ) (X X' : WBlock) (hX : Record.WBlockAt Cat K r q X)
    (hX' : Record.WBlockAt Cat K r q X') (hs : Record.WStep Cat K r q X X') :
    Record.WChainLinked Cat K r' q (flipB S X) (flipB S X') := by
  have hb := h.block hX
  have hb' := h.block hX'
  cases X with
  | content f A =>
    cases X' with
    | content f' A' =>
      refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
      simp only [flipB, Record.WStep] at hs ⊢
      rw [contentTagged_of_same h.same, h.program]; exact hs
    | side κ c off rev =>
      refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
      show Record.WStep Cat K r' q (.content f A) _
      simp only [flipB, Record.WStep, Record.wLetter] at hs ⊢
      intro p hp
      rw [h.itemLen] at hp ⊢
      rw [h.program]
      exact h.content_side_join (hs p hp)
  | side κ c off rev =>
    cases X' with
    | content f' A' => simp only [Record.WStep] at hs
    | side κ' c' off' rev' =>
      simp only [Record.WStep, Record.wLetter] at hs
      by_cases hc : κ ∈ S ∧ c < 2
      · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hb', hb, ?_⟩)
        simp only [flipB, Record.WStep, Record.wLetter]
        intro p hp
        rw [h.itemLen] at hp ⊢
        exact (h.side_join_dir (hs p hp)).1 hc
      · refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
        simp only [flipB, Record.WStep, Record.wLetter]
        intro p hp
        rw [h.itemLen] at hp ⊢
        exact (h.side_join_dir (hs p hp)).2 hc

/-- **The exchange of the sides renames the letters of the items.** -/
theorem runIso_flip :
    Record.RunIso Cat K r r' (flipW S) (fun _ => flipB S) (fun _ => flipB S) (fun _ => True) where
  same := h.same
  inv := flipW_inv S
  content _ _ := rfl
  letter x hx := by
    cases x with
    | content f y => exact (h.content_letter f y).mp hx
    | side κ c k =>
      show Record.WLetter Cat K r (.side κ (flipSideCode S κ c) k)
      rw [← h.side_letter, flipCode_flipCode]; exact hx
  join a b hab := by
    cases a with
    | content f x =>
      cases b with
      | content f' y => exact Relation.EqvGen.rel _ _ ((h.content_join f f' x y).mpr hab)
      | side κ c k => exact Relation.EqvGen.rel _ _ (h.content_side_join hab)
    | side κ c k =>
      cases b with
      | content f' y => simp [Record.WJoin] at hab
      | side κ' c' k' => exact h.side_join hab
  join' a b hab := by
    cases a with
    | content f x =>
      cases b with
      | content f' y => exact Relation.EqvGen.rel _ _ ((h.content_join f f' x y).mp hab)
      | side κ c k =>
        simp only [Record.WJoin] at hab
        obtain ⟨hf, j, b, hj, hs⟩ := hab
        rw [h.readingSlots, List.getElem?_map] at hs
        cases hs₀ : (Record.readingSlots Cat r f)[j]? with
        | none => rw [hs₀] at hs; cases hs
        | some s =>
          rw [hs₀] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          refine Relation.EqvGen.rel _ _ ?_
          simp only [flipW, flipCode_flipCode, Record.WJoin]
          exact ⟨by rw [← h.same.faces]; exact hf, j, b,
            by rw [← contentTagged_of_same h.same, ← h.program]; exact hj, hs₀⟩
    | side κ c k =>
      cases b with
      | content f' y => simp [Record.WJoin] at hab
      | side κ' c' k' => exact h.side_join' hab
  wend x hx := by
    cases x with
    | content f y => exact (h.content_end f y).mpr hx
    | side κ c k => exact h.side_end.mpr hx
  wend' x hx := by
    cases x with
    | content f y => exact (h.content_end f y).mp hx
    | side κ c k =>
      show Record.WEnd Cat K r (.side κ (flipSideCode S κ c) k)
      rw [← h.side_end, flipCode_flipCode]; exact hx
  occ q _ p x hx := by
    cases x with
    | content f y => exact (h.content_occ q p f y).mpr hx
    | side κ c k => exact h.side_occ.mpr hx
  occ' q _ p x hx := by
    cases x with
    | content f y => exact (h.content_occ q p f y).mp hx
    | side κ c k =>
      show Record.WOcc Cat K r q p (.side κ (flipSideCode S κ c) k)
      rw [← h.side_occ, flipCode_flipCode]; exact hx
  shared q := by
    have hnodes : r'.allItems.map RItem.node = r.allItems.map RItem.node := by
      unfold Record.allItems
      rw [h.faces]
      simp only [List.flatMap_map, List.map_flatMap, List.map_flatten, List.map_map]
      congr 1; funext F; congr 1
      apply List.map_congr_left; intro its _
      rw [Function.comp_apply, List.map_map]
      apply List.map_congr_left; intro it _
      simp only [Function.comp, flipItem_node]
    refine sharedLeaf_congr h.program h.exprs (fun p => ?_) q
    rw [mem_itemNodes, mem_itemNodes, hnodes]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · exact ⟨fun ⟨κ, hκ⟩ => ⟨κ, h.cross_iff.mp hκ⟩, fun ⟨κ, hκ⟩ => ⟨κ, h.cross_iff.mpr hκ⟩⟩
    · exact ⟨fun ⟨κ, d, hκ⟩ => ⟨κ, d, h.read_iff.mp hκ⟩, fun ⟨κ, d, hκ⟩ => ⟨κ, d, h.read_iff.mpr hκ⟩⟩
  sideAux κ k ha := ⟨κ, k, by simp [flipW, flipCode_eq_two.mpr rfl], h.sideAux.mp ha⟩
  sideStart κ k ha := ⟨κ, k, by simp [flipW, flipCode_eq_two.mpr rfl], h.sideStart.mpr ha⟩
  sideStart' κ k ha := ⟨κ, k, by simp [flipW, flipCode_eq_two.mpr rfl], h.sideStart.mp ha⟩
  block' _ _ _ hX := h.block' hX
  step q _ := h.step q
  backFwd _ _ X _ := by rw [flipB_inv]; exact Relation.EqvGen.refl _
  newLeaf _ h' := absurd trivial h'
  newRibbons _ _ h' := absurd trivial h'
  newChains _ _ h' := absurd trivial h'

/-- **The exchange of the sides keeps the runs of the diagram.** -/
theorem Record.FlipItems.runLink : Record.RunLink Cat K r r' := Record.RunLink.iso (runIso_flip h)

end Flip

end SymPlGH.Paper.Section14Record
