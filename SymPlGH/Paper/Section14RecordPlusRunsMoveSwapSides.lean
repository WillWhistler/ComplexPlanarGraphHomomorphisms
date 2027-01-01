module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageFlip
public import SymPlGH.Paper.Section14RecordPlusRunsLinks

/-!
# Crossings read from the other side keep the runs (Lemma 14.39(d): a regrouping)

Some operations of the moves keep the program, the expressions and the contents of the faces, and change only some
crossings of the trees: for a list `ks` of keys, the crossing with a key of `ks` names another node and its two sides
change places, the near side reading what the far side read and the far side what the near side read
(`Record.SwapSpot`). The letters `side κ c k` of these keys are renamed to `side κ (1 - c) k` (`sideSwapPos`), the other
letters stay, and the readings of the faces read the renamed letters (`sideSwapSlot`). An old node occurs at a side of a
renamed crossing exactly where it occurred at the other side before; a node written for the renaming (not old)
occurs only where the hypotheses allow. Then the operation is a renaming of the letters (`Record.SwapSpot.runIso`)
and keeps the runs of the diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The renaming of the sides -/

/-- **The side code after the exchange**: near and far exchanged at a key of `ks`. -/
def sideSwapCode (ks : List ℕ) (κ c : ℕ) : ℕ := if κ ∈ ks ∧ c < 2 then 1 - c else c

/-- The letters with the sides of the keys `ks` exchanged. -/
def sideSwapPos (ks : List ℕ) : WPos → WPos
  | .content f x => .content f x
  | .side κ c k => .side κ (sideSwapCode ks κ c) k

/-- The occurrences with the sides of the keys `ks` exchanged. -/
def sideSwapBlock (ks : List ℕ) : WBlock → WBlock
  | .content f B => .content f B
  | .side κ c off rev => .side κ (sideSwapCode ks κ c) off rev

/-- The letters of a reading with the sides of the keys `ks` exchanged. -/
def sideSwapSlot (ks : List ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (s.1, sideSwapCode ks s.1 s.2.1, s.2.2)

/-- Whether a letter is at an exchanged side. -/
def sideSwapAt (ks : List ℕ) : WPos → Prop
  | .content _ _ => False
  | .side κ c _ => κ ∈ ks ∧ c < 2

theorem sideSwapCode_swapC (ks : List ℕ) (κ c : ℕ) : sideSwapCode ks κ (sideSwapCode ks κ c) = c := by
  unfold sideSwapCode
  by_cases h : κ ∈ ks ∧ c < 2
  · rw [if_pos h, if_pos ⟨h.1, by omega⟩]; omega
  · rw [if_neg h, if_neg h]

theorem sideSwapCode_of_not_mem {ks : List ℕ} {κ : ℕ} (h : κ ∉ ks) (c : ℕ) : sideSwapCode ks κ c = c := by
  unfold sideSwapCode; rw [if_neg (fun h' => h h'.1)]

theorem sideSwapCode_of_ge (ks : List ℕ) (κ : ℕ) {c : ℕ} (h : 2 ≤ c) : sideSwapCode ks κ c = c := by
  unfold sideSwapCode; rw [if_neg (by omega)]

theorem sideSwapCode_of_mem {ks : List ℕ} {κ c : ℕ} (h : κ ∈ ks) (hc : c < 2) : sideSwapCode ks κ c = 1 - c := by
  unfold sideSwapCode; rw [if_pos ⟨h, hc⟩]

theorem sideSwapPos_swapPos (ks : List ℕ) (x : WPos) : sideSwapPos ks (sideSwapPos ks x) = x := by
  cases x <;> simp [sideSwapPos, sideSwapCode_swapC]

theorem sideSwapBlock_swapBlock (ks : List ℕ) (B : WBlock) : sideSwapBlock ks (sideSwapBlock ks B) = B := by
  cases B <;> simp [sideSwapBlock, sideSwapCode_swapC]

theorem sideSwapSlot_swapSlot (ks : List ℕ) (s : ℕ × ℕ × ℕ) : sideSwapSlot ks (sideSwapSlot ks s) = s := by
  simp [sideSwapSlot, sideSwapCode_swapC]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The hypotheses -/

/-- **The crossings with the keys `ks` read from the other side**, from `r` to `r'`: the same program, expressions,
contents and readout leaves; away from `ks` the same crossings and passages; at a key of `ks` one crossing in each
record and no readout leaf, the new node with as many letters as the old one, an old node occurring at a side of the
new crossing exactly where it occurred at the other side of the old one; the readings read the exchanged letters;
the same shared leaves. -/
structure Record.SwapSpot (r r' : Record) (ks : List ℕ) (Old : ℕ → Prop) : Prop where
  same : Record.SameContents r r'
  readouts : Record.readoutItems r' = Record.readoutItems r
  noRead : ∀ κ ∈ ks, ∀ p d, (κ, p, d) ∉ Record.readoutItems r
  cross : ∀ κ, κ ∉ ks → ∀ p, (κ, p) ∈ Record.crossingItems r' ↔ (κ, p) ∈ Record.crossingItems r
  invs : ∀ κ, κ ∉ ks → (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ
  node : ∀ κ ∈ ks, ∃ p p', (κ, p) ∈ Record.crossingItems r ∧ (∀ x, (κ, x) ∈ Record.crossingItems r → x = p) ∧
    (κ, p') ∈ Record.crossingItems r' ∧ (∀ x, (κ, x) ∈ Record.crossingItems r' → x = p') ∧
    Record.itemLen Cat r p' = Record.itemLen Cat r p ∧
    ∀ q, Old q → ∀ c < 2, ∀ kd : ℕ × Bool,
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (Cat.flatAddr r.program p', Record.sideDual r' κ (1 - c)) ↔
        kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (Cat.flatAddr r.program p, Record.sideDual r κ c)
  slots : ∀ f, Record.readingSlots Cat r' f = (Record.readingSlots Cat r f).map (sideSwapSlot ks)
  shared : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q

variable {Cat K}

theorem Record.SameContents.symm {r r' : Record} (h : Record.SameContents r r') : Record.SameContents r' r :=
  ⟨h.program.symm, h.exprs.symm, h.faces.symm, fun f => (h.content f).symm, h.forms.symm⟩

namespace Record.SwapSpot

variable {r r' : Record} {ks : List ℕ} {Old : ℕ → Prop} (H : Record.SwapSpot Cat K r r' ks Old)
include H

theorem symm : Record.SwapSpot Cat K r' r ks Old := by
  refine ⟨H.same.symm, H.readouts.symm, fun κ hκ p d h => H.noRead κ hκ p d (by rw [← H.readouts]; exact h),
    fun κ hκ p => (H.cross κ hκ p).symm, fun κ hκ => (H.invs κ hκ).symm, fun κ hκ => ?_, fun f => ?_,
    fun q => (H.shared q).symm⟩
  · obtain ⟨p, p', h1, h2, h3, h4, h5, h6⟩ := H.node κ hκ
    refine ⟨p', p, h3, h4, h1, h2, ?_, fun q hq c hc kd => ?_⟩
    · rw [itemLen_of_program Cat H.same.program, h5]
    · have e : 1 - (1 - c) = c := by omega
      have := h6 q hq (1 - c) (by omega) kd
      rw [e] at this
      rw [H.same.program]
      exact this.symm
  · rw [H.slots, List.map_map]
    conv_lhs => rw [← List.map_id (Record.readingSlots Cat r f)]
    exact List.map_congr_left fun s _ => (sideSwapSlot_swapSlot ks s).symm

theorem itemLen_eq : Record.itemLen Cat r' = Record.itemLen Cat r := itemLen_of_program Cat H.same.program

theorem readoutPairs_eq : Record.readoutPairs Cat r' = Record.readoutPairs Cat r :=
  readoutPairs_of_program Cat H.same.program

theorem tag (f : ℕ) : Record.nodeTagged Cat K r' (Record.faceContent r' f) =
    Record.nodeTagged Cat K r (Record.faceContent r f) := contentTagged_of_same H.same f

theorem sideDual_ne {κ : ℕ} (hκ : κ ∉ ks) (c : ℕ) : Record.sideDual r' κ c = Record.sideDual r κ c := by
  unfold Record.sideDual; rw [H.invs κ hκ]

/-! ### Letters, joins, ends -/

theorem letter_fwd (x : WPos) (hx : Record.WLetter Cat K r x) : Record.WLetter Cat K r' (sideSwapPos ks x) := by
  cases x with
  | content f y =>
    obtain ⟨hf, hl⟩ := hx
    exact ⟨by rw [H.same.faces]; exact hf, by rw [H.tag, H.same.program]; exact hl⟩
  | side κ c k =>
    simp only [sideSwapPos, Record.WLetter, H.readouts, H.itemLen_eq]
    rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, hc, hk⟩
    · by_cases hκ : κ ∈ ks
      · obtain ⟨p₀, p', -, hu, h3, -, h5, -⟩ := H.node κ hκ
        have := hu p hp; subst this
        rw [sideSwapCode_of_mem hκ hc]
        exact .inl ⟨p', h3, by omega, by rw [h5]; exact hk⟩
      · rw [sideSwapCode_of_not_mem hκ]
        exact .inl ⟨p, (H.cross κ hκ p).mpr hp, hc, hk⟩
    · subst hc
      rw [sideSwapCode_of_ge ks κ (le_refl 2)]
      exact .inr ⟨p, d, hp, rfl, hk⟩

theorem join_fwd (a b : WPos) (h : Record.WJoin Cat K r a b) :
    (sideSwapAt ks a ∧ Record.WJoin Cat K r' (sideSwapPos ks b) (sideSwapPos ks a)) ∨
      (¬ sideSwapAt ks a ∧ Record.WJoin Cat K r' (sideSwapPos ks a) (sideSwapPos ks b)) := by
  cases a with
  | content f x =>
    right
    refine ⟨fun h => h, ?_⟩
    cases b with
    | content f' y =>
      obtain ⟨h1, h2, φ, h3⟩ := h
      exact ⟨h1, by rw [H.same.faces]; exact h2, φ, by rw [H.tag, H.same.program]; exact h3⟩
    | side κ c k =>
      obtain ⟨h1, j, bb, h2, h3⟩ := h
      refine ⟨by rw [H.same.faces]; exact h1, j, bb, by rw [H.tag, H.same.program]; exact h2, ?_⟩
      rw [H.slots, List.getElem?_map, h3]; rfl
  | side κ c k =>
    cases b with
    | content f' y => exact absurd h id
    | side κ' c' k' =>
      obtain ⟨rfl, h⟩ := h
      rcases h with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩
      · by_cases hκ : κ ∈ ks
        · left
          refine ⟨⟨hκ, by omega⟩, ?_⟩
          obtain ⟨p₀, p', -, hu, h3, -, h5, -⟩ := H.node κ hκ
          have := hu p hp; subst this
          simp only [sideSwapPos, sideSwapCode_of_mem hκ (show 0 < 2 by omega), sideSwapCode_of_mem hκ (show 1 < 2 by omega)]
          refine ⟨rfl, .inl ⟨p', h3, rfl, rfl, ?_, ?_⟩⟩ <;> rw [H.itemLen_eq, h5] <;> omega
        · right
          refine ⟨fun h => hκ h.1, ?_⟩
          simp only [sideSwapPos, sideSwapCode_of_not_mem hκ]
          refine ⟨rfl, .inl ⟨p, (H.cross κ hκ p).mpr hp, rfl, rfl, by rw [H.itemLen_eq]; exact hk,
            by rw [H.itemLen_eq]⟩⟩
      · right
        refine ⟨fun h => absurd h.2 (lt_irrefl 2), ?_⟩
        simp only [sideSwapPos, sideSwapCode_of_ge ks κ (le_refl 2)]
        exact ⟨rfl, .inr ⟨p, d, by rw [H.readouts]; exact hp, rfl, rfl, by rw [H.readoutPairs_eq]; exact hpr⟩⟩

theorem linked_fwd (a b : WPos) (h : Record.WJoin Cat K r a b) :
    Record.WLinked Cat K r' (sideSwapPos ks a) (sideSwapPos ks b) := by
  rcases H.join_fwd a b h with ⟨-, h⟩ | ⟨-, h⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)
  · exact Relation.EqvGen.rel _ _ h

theorem wend_fwd (x : WPos) (hx : Record.WEnd Cat K r x) : Record.WEnd Cat K r' (sideSwapPos ks x) := by
  cases x with
  | content f y =>
    obtain ⟨hf, hm⟩ := hx
    exact ⟨by rw [H.same.faces]; exact hf, by rw [H.tag]; exact hm⟩
  | side κ c k =>
    obtain ⟨p, d, hp, rfl, hk, hpr⟩ := hx
    simp only [sideSwapPos, sideSwapCode_of_ge ks κ (le_refl 2)]
    exact ⟨p, d, by rw [H.readouts]; exact hp, rfl, by rw [H.itemLen_eq]; exact hk,
      by rw [H.readoutPairs_eq]; exact hpr⟩

theorem sideAux_iff (κ k : ℕ) : Record.WSideAux Cat r' κ k ↔ Record.WSideAux Cat r κ k := by
  simp only [Record.WSideAux, H.readouts, H.itemLen_eq, H.readoutPairs_eq, H.same.program]

theorem sideStart_iff (κ k : ℕ) : Record.WSideStart Cat r' κ k ↔ Record.WSideStart Cat r κ k := by
  simp only [Record.WSideStart, H.readouts, H.itemLen_eq, H.readoutPairs_eq, H.same.program]

/-! ### Occurrences -/

theorem sideOcc_fwd {q : ℕ} (hq : Old q) {κ c : ℕ} {kd : ℕ × Bool} (h : Record.SideOcc Cat r q κ c kd) :
    Record.SideOcc Cat r' q κ (sideSwapCode ks κ c) kd := by
  by_cases hκ : κ ∈ ks
  · obtain ⟨p, p', h1, h2, h3, h4, -, h6⟩ := H.node κ hκ
    obtain ⟨hc, hm⟩ := (sideOcc_unique h1 h2 (H.noRead κ hκ)).mp h
    rw [sideSwapCode_of_mem hκ hc]
    refine (sideOcc_unique h3 h4 (fun P d hP => H.noRead κ hκ P d (by rw [← H.readouts]; exact hP))).mpr
      ⟨by omega, ?_⟩
    rw [H.same.program]
    exact (h6 q hq c hc kd).mpr hm
  · rw [sideSwapCode_of_not_mem hκ]
    obtain ⟨h1, P, h2, h3⟩ := h
    refine ⟨?_, P, ?_, ?_⟩
    · rcases h1 with ⟨P', hP', hc⟩ | ⟨P', d, hP', hc⟩
      · exact .inl ⟨P', (H.cross κ hκ P').mpr hP', hc⟩
      · exact .inr ⟨P', d, by rw [H.readouts]; exact hP', hc⟩
    · rcases h2 with hP | ⟨d, hP⟩
      · exact .inl ((H.cross κ hκ P).mpr hP)
      · exact .inr ⟨d, by rw [H.readouts]; exact hP⟩
    · rw [H.same.program, H.sideDual_ne hκ]; exact h3

theorem occ_fwd {q : ℕ} (hq : Old q) (p : ℕ) (x : WPos) (hx : Record.WOcc Cat K r q p x) :
    Record.WOcc Cat K r' q p (sideSwapPos ks x) := by
  cases x with
  | content f y =>
    obtain ⟨hf, hl⟩ := hx
    exact ⟨by rw [H.same.faces]; exact hf, by rw [H.tag, H.same.program]; exact hl⟩
  | side κ c k =>
    rw [wOcc_side_iff Cat K] at hx
    obtain ⟨hp, kd, hs, rfl⟩ := hx
    simp only [sideSwapPos]
    rw [wOcc_side_iff Cat K, H.itemLen_eq]
    exact ⟨hp, kd, H.sideOcc_fwd hq hs, rfl⟩

theorem block_fwd {q : ℕ} (hq : Old q) (B : WBlock) (hB : Record.WBlockAt Cat K r q B) :
    Record.WBlockAt Cat K r' q (sideSwapBlock ks B) := by
  cases B with
  | content f X =>
    obtain ⟨hf, hl⟩ := hB
    exact ⟨by rw [H.same.faces]; exact hf, by rw [H.tag, H.same.program]; exact hl⟩
  | side κ c off rev => exact H.sideOcc_fwd hq hB

theorem wLetter_swap_side (q κ c off : ℕ) (rev : Bool) (p : ℕ) :
    Record.wLetter Cat r' q (.side κ (sideSwapCode ks κ c) off rev) p = sideSwapPos ks (Record.wLetter Cat r q (.side κ c off rev) p) := by
  simp only [Record.wLetter, sideSwapPos, H.itemLen_eq]

theorem wLetter_content (q f : ℕ) (X : OccBlock) (p : ℕ) :
    Record.wLetter Cat r' q (.content f X) p = sideSwapPos ks (Record.wLetter Cat r q (.content f X) p) := by
  simp only [Record.wLetter, sideSwapPos, H.same.program]

theorem step_fwd {q : ℕ} (B B' : WBlock) (h : Record.WStep Cat K r q B B') :
    Record.WStep Cat K r' q (sideSwapBlock ks B) (sideSwapBlock ks B') ∨
      Record.WStep Cat K r' q (sideSwapBlock ks B') (sideSwapBlock ks B) := by
  cases B with
  | content f X =>
    cases B' with
    | content f' X' =>
      obtain ⟨rfl, hs⟩ := h
      exact .inl ⟨rfl, by rw [H.tag, H.same.program]; exact hs⟩
    | side κ c off rev =>
      left
      show ∀ p < _, _
      intro p hp
      rw [H.itemLen_eq] at hp
      rw [H.wLetter_content, H.wLetter_swap_side]
      rcases H.join_fwd _ _ (h p hp) with ⟨ha, -⟩ | ⟨-, hj⟩
      · exact absurd ha id
      · exact hj
  | side κ c off rev =>
    cases B' with
    | content f' X' => exact absurd h id
    | side κ' c' off' rev' =>
      by_cases hs : κ ∈ ks ∧ c < 2
      · right
        intro p hp
        rw [H.itemLen_eq] at hp
        rw [H.wLetter_swap_side, H.wLetter_swap_side]
        rcases H.join_fwd _ _ (h p hp) with ⟨-, hj⟩ | ⟨ha, -⟩
        · exact hj
        · exact absurd hs ha
      · left
        intro p hp
        rw [H.itemLen_eq] at hp
        rw [H.wLetter_swap_side, H.wLetter_swap_side]
        rcases H.join_fwd _ _ (h p hp) with ⟨ha, -⟩ | ⟨-, hj⟩
        · exact absurd ha hs
        · exact hj

/-! ### The renaming of the letters -/

/-- **Crossings read from the other side are a renaming of the letters**, given the occurrences of the nodes that
are not old. -/
theorem runIso
    (newLeaf : ∀ q, ¬ Old q → ¬ ∃ c o, r'.program.getD q .empty = .letter c o)
    (newRibbons : ∀ q < r'.program.length, ¬ Old q → ∀ p x y, Record.WOcc Cat K r' q p x →
      Record.WOcc Cat K r' q p y → Record.WLinked Cat K r' x y)
    (newChains : ∀ q < r'.program.length, ¬ Old q → ∀ B B', Record.WBlockAt Cat K r' q B →
      Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B') :
    Record.RunIso Cat K r r' (sideSwapPos ks) (fun _ => sideSwapBlock ks) (fun _ => sideSwapBlock ks) Old := by
  have H' := H.symm
  refine ⟨H.same, sideSwapPos_swapPos ks, fun _ _ => rfl, fun x hx => H'.letter_fwd x hx,
    fun a b h => H.linked_fwd a b h, fun a b h => H'.linked_fwd a b h,
    fun x hx => H.wend_fwd x hx, fun x hx => H'.wend_fwd x hx,
    fun q hq p x hx => H.occ_fwd hq p x hx, fun q hq p x hx => H'.occ_fwd hq p x hx, H.shared,
    fun κ k h => ⟨κ, k, by simp [sideSwapPos, sideSwapCode_of_ge ks κ (le_refl 2)], (H.sideAux_iff κ k).mp h⟩,
    fun κ k h => ⟨κ, k, by simp [sideSwapPos, sideSwapCode_of_ge ks κ (le_refl 2)], (H.sideStart_iff κ k).mpr h⟩,
    fun κ k h => ⟨κ, k, by simp [sideSwapPos, sideSwapCode_of_ge ks κ (le_refl 2)], (H.sideStart_iff κ k).mp h⟩,
    fun q hq B hB => H'.block_fwd hq B hB, fun q hq B B' hB hB' hst => ?_,
    fun q _ B _ => by rw [sideSwapBlock_swapBlock]; exact Relation.EqvGen.refl _, newLeaf, newRibbons, newChains⟩
  have h1 := H.block_fwd hq B hB
  have h2 := H.block_fwd hq B' hB'
  rcases H.step_fwd B B' hst with hs | hs
  · exact Relation.EqvGen.rel _ _ ⟨h1, h2, hs⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨h2, h1, hs⟩)

end Record.SwapSpot


/-! ## A node written for the renaming -/

section Fresh

variable {r' : Record} {q κ : ℕ}

/-- **A node that occurs only at the two sides of one crossing by itself, by the inverse passage**, has its
occurrences of each letter on one run and its occurrences chained. -/
theorem Record.freshNode_runs (hcr : (κ, q) ∈ Record.crossingItems r')
    (hside : ∀ κ' c kd, Record.SideOcc Cat r' q κ' c kd →
      κ' = κ ∧ ((c = 0 ∧ kd = (0, false)) ∨ (c = 1 ∧ kd = (0, true))))
    (hcont : ∀ f X, ¬ Record.WBlockAt Cat K r' q (.content f X)) :
    (∀ p x y, Record.WOcc Cat K r' q p x → Record.WOcc Cat K r' q p y → Record.WLinked Cat K r' x y) ∧
      ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B' := by
  have hJ : ∀ p, p < Record.itemLen Cat r' q → Record.WJoin Cat K r' (.side κ 0 p)
      (.side κ 1 (Record.itemLen Cat r' q - 1 - p)) :=
    fun p hp => ⟨rfl, .inl ⟨q, hcr, rfl, rfl, hp, rfl⟩⟩
  have hocc : ∀ p x, Record.WOcc Cat K r' q p x → p < Record.itemLen Cat r' q ∧
      (x = .side κ 0 p ∨ x = .side κ 1 (Record.itemLen Cat r' q - 1 - p)) := by
    intro p x hx
    cases x with
    | content f y =>
      obtain ⟨hf, hl⟩ := hx
      obtain ⟨-, B, hB, -⟩ := (occLetter_iff _ _ _ _ _).mp hl
      exact absurd ⟨hf, hB⟩ (hcont f B)
    | side k c j =>
      rw [wOcc_side_iff Cat K] at hx
      obtain ⟨hp, kd, hs, rfl⟩ := hx
      obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hside _ _ _ hs
      · exact ⟨hp, .inl (by simp [occPos])⟩
      · exact ⟨hp, .inr (by simp [occPos])⟩
  have hblk : ∀ B, Record.WBlockAt Cat K r' q B → B = .side κ 0 0 false ∨ B = .side κ 1 0 true := by
    intro B hB
    cases B with
    | content f X => exact absurd hB (hcont f X)
    | side k c off rev =>
      obtain ⟨rfl, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ := hside _ _ _ hB
      · cases h; exact .inl rfl
      · cases h; exact .inr rfl
  refine ⟨fun p x y hx hy => ?_, fun B B' hB hB' => ?_⟩
  · obtain ⟨hp, hx'⟩ := hocc p x hx
    obtain ⟨-, hy'⟩ := hocc p y hy
    have hxy := hJ p hp
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hxy
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy)
    · exact Relation.EqvGen.refl _
  · have hst : Record.WStep Cat K r' q (.side κ 0 0 false) (.side κ 1 0 true) := by
      intro p hp
      simp only [Record.wLetter, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
      exact hJ p hp
    rcases hblk B hB with rfl | rfl <;> rcases hblk B' hB' with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨hB, hB', hst⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hB', hB, hst⟩)
    · exact Relation.EqvGen.refl _

end Fresh

/-- **The shared leaves stay** when the program and the expressions stay and the nodes of the items reach the same
letters. -/
theorem Record.sharedLeaf_iff_of_reach {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (hn : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) →
      ((∃ P ∈ Record.itemNodes r', ProgReach r.program P q) ↔ ∃ P ∈ Record.itemNodes r, ProgReach r.program P q))
    (q : ℕ) : Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  unfold Record.SharedLeaf Record.PortFree
  rw [hp, he]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun P hP hR => ?_⟩
    obtain ⟨c, o, hl, -⟩ := h1
    obtain ⟨P', hP', hR'⟩ := (hn q ⟨c, o, hl⟩).mpr ⟨P, hP, hR⟩
    exact h2 P' hP' hR'
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun P hP hR => ?_⟩
    obtain ⟨c, o, hl, -⟩ := h1
    obtain ⟨P', hP', hR'⟩ := (hn q ⟨c, o, hl⟩).mp ⟨P, hP, hR⟩
    exact h2 P' hP' hR'

end SymPlGH.Paper.Section14Record
