module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlip
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm

/-!
# Renaming the keys of crossings renames the letters (Lemma 14.39(d))

Let `r'` be a record with the program, the expressions, the contents and the forms of `r`, whose readings read the
letters of those of `r` with the keys renamed by an involution `π`, whose crossings and readout leaves are those of
`r` under the renamed keys, with the same passages, and with the same shared leaves (`Record.VisitKeySwap`). On the letters
of the diagram the renaming is `swapW π`, the letter `k` of the side `c` of the key `κ` going to the letter `k` of the
side `c` of `π κ`; it is its own inverse and takes the letters, the joins, the ends and the occurrences of each
diagram to those of the other (`runIso_keySwap`). So the renaming keeps the runs of the diagram
(`Record.VisitKeySwap.runLink`) and the cover of the faces (`Record.VisitKeySwap.face_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- The letters of the diagram with the keys renamed. -/
def swapW (π : ℕ → ℕ) : WPos → WPos
  | .content f x => .content f x
  | .side κ c k => .side (π κ) c k

/-- The occurrences of the nodes with the keys renamed. -/
def swapB (π : ℕ → ℕ) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev => .side (π κ) c off rev

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The keys of the crossings renamed by the involution `π`** (see the head of the file). -/
structure Record.VisitKeySwap (π : ℕ → ℕ) (r r' : Record) : Prop where
  inv : ∀ κ, π (π κ) = κ
  same : Record.SameContents r r'
  slots : ∀ f, Record.readingSlots Cat r' f = (Record.readingSlots Cat r f).map fun s => (π s.1, s.2.1, s.2.2)
  crossings : ∀ κ p, (π κ, p) ∈ Record.crossingItems r' ↔ (κ, p) ∈ Record.crossingItems r
  readouts : ∀ κ p d, (π κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r
  sideDual : ∀ κ c, Record.sideDual r' (π κ) c = Record.sideDual r κ c
  shared : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q

variable {Cat K}

theorem swapW_inv {π : ℕ → ℕ} (hπ : ∀ κ, π (π κ) = κ) (x : WPos) : swapW π (swapW π x) = x := by
  cases x <;> simp [swapW, hπ]

theorem swapB_inv {π : ℕ → ℕ} (hπ : ∀ κ, π (π κ) = κ) (X : WBlock) : swapB π (swapB π X) = X := by
  cases X <;> simp [swapB, hπ]

section Swap

variable {π : ℕ → ℕ} {r r' : Record} (h : Record.VisitKeySwap Cat K π r r')
include h

theorem Record.VisitKeySwap.itemLen (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [h.same.program]

theorem Record.VisitKeySwap.readoutPairs : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h.same.program, h.itemLen, ih]

theorem Record.VisitKeySwap.cross' {κ p : ℕ} : (κ, p) ∈ Record.crossingItems r' ↔ (π κ, p) ∈ Record.crossingItems r := by
  rw [← h.crossings, h.inv]

theorem Record.VisitKeySwap.read' {κ p d : ℕ} :
    (κ, p, d) ∈ Record.readoutItems r' ↔ (π κ, p, d) ∈ Record.readoutItems r := by
  rw [← h.readouts, h.inv]

theorem Record.VisitKeySwap.sideDual' (κ c : ℕ) : Record.sideDual r' κ c = Record.sideDual r (π κ) c := by
  rw [← h.sideDual, h.inv]

theorem Record.VisitKeySwap.letter {x : WPos} :
    Record.WLetter Cat K r' (swapW π x) ↔ Record.WLetter Cat K r x := by
  cases x with
  | content f y => simp only [swapW, Record.WLetter, h.same.faces, contentTagged_of_same h.same, h.same.program]
  | side κ c k => simp only [swapW, Record.WLetter, h.crossings, h.readouts, h.itemLen]

theorem Record.VisitKeySwap.wend {x : WPos} : Record.WEnd Cat K r' (swapW π x) ↔ Record.WEnd Cat K r x := by
  cases x with
  | content f y => simp only [swapW, Record.WEnd, h.same.faces, contentTagged_of_same h.same]
  | side κ c k => simp only [swapW, Record.WEnd, h.readouts, h.itemLen, h.readoutPairs]

theorem Record.VisitKeySwap.occ {q p : ℕ} {x : WPos} : Record.WOcc Cat K r' q p (swapW π x) ↔ Record.WOcc Cat K r q p x := by
  cases x with
  | content f y => simp only [swapW, Record.WOcc, h.same.faces, contentTagged_of_same h.same, h.same.program]
  | side κ c k =>
    simp only [swapW, Record.WOcc, h.crossings, h.readouts, h.itemLen, h.same.program, h.sideDual]

theorem Record.VisitKeySwap.block {q : ℕ} {X : WBlock} :
    Record.WBlockAt Cat K r' q (swapB π X) ↔ Record.WBlockAt Cat K r q X := by
  cases X with
  | content f A => simp only [swapB, Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.same.program]
  | side κ c off rev =>
    simp only [swapB, Record.WBlockAt, h.crossings, h.readouts, h.same.program, h.sideDual]

theorem Record.VisitKeySwap.join {a b : WPos} : Record.WJoin Cat K r' (swapW π a) (swapW π b) ↔ Record.WJoin Cat K r a b := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      simp only [swapW, Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.same.program]
    | side κ c k =>
      simp only [swapW, Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.same.program, h.slots,
        List.getElem?_map]
      constructor
      · rintro ⟨hf, j, b, hj, hs⟩
        refine ⟨hf, j, b, hj, ?_⟩
        cases hs₀ : (Record.readingSlots Cat r f)[j]? with
        | none => rw [hs₀] at hs; cases hs
        | some s =>
          rw [hs₀] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨e₁, rfl, rfl⟩ := hs
          have : s.1 = κ := by rw [← h.inv s.1, e₁, h.inv]
          rw [← this]
      · rintro ⟨hf, j, b, hj, hs⟩
        exact ⟨hf, j, b, hj, by rw [hs]; rfl⟩
  | side κ c k =>
    cases b with
    | content f' y => simp [swapW, Record.WJoin]
    | side κ' c' k' =>
      simp only [swapW, Record.WJoin, h.crossings, h.readouts, h.itemLen, h.readoutPairs]
      constructor
      · rintro ⟨e, hj⟩
        have : κ = κ' := by rw [← h.inv κ, e, h.inv]
        subst this
        exact ⟨rfl, hj⟩
      · rintro ⟨rfl, hj⟩
        exact ⟨rfl, hj⟩

/-- **The renaming of the keys renames the letters of the items.** -/
theorem runIso_keySwap :
    Record.RunIso Cat K r r' (swapW π) (fun _ => swapB π) (fun _ => swapB π) (fun _ => True) where
  same := h.same
  inv := swapW_inv h.inv
  content _ _ := rfl
  letter x hx := by rw [← h.letter, swapW_inv h.inv]; exact hx
  join a b hab := Relation.EqvGen.rel _ _ (h.join.mpr hab)
  join' a b hab := by
    refine Relation.EqvGen.rel _ _ ?_
    rw [← h.join, swapW_inv h.inv, swapW_inv h.inv]; exact hab
  wend x hx := h.wend.mpr hx
  wend' x hx := by rw [← h.wend, swapW_inv h.inv]; exact hx
  occ q _ p x hx := h.occ.mpr hx
  occ' q _ p x hx := by rw [← h.occ, swapW_inv h.inv]; exact hx
  shared q := h.shared q
  sideAux κ k ha := ⟨π κ, k, rfl, by
    simp only [Record.WSideAux, h.read', h.itemLen, h.readoutPairs, h.same.program] at ha ⊢; exact ha⟩
  sideStart κ k ha := ⟨π κ, k, rfl, by
    simp only [Record.WSideStart, h.read', h.itemLen, h.readoutPairs, h.same.program, h.inv] at ha ⊢; exact ha⟩
  sideStart' κ k ha := ⟨π κ, k, rfl, by
    simp only [Record.WSideStart, h.read', h.itemLen, h.readoutPairs, h.same.program] at ha ⊢; exact ha⟩
  block' _ _ X hX := by rw [← h.block, swapB_inv h.inv]; exact hX
  step q _ X X' hX hX' hs := by
    refine Relation.EqvGen.rel _ _ ⟨h.block.mpr hX, h.block.mpr hX', ?_⟩
    cases X with
    | content f A =>
      cases X' with
      | content f' A' =>
        simp only [swapB, Record.WStep] at hs ⊢
        rw [contentTagged_of_same h.same, h.same.program]; exact hs
      | side κ c off rev =>
        simp only [swapB, Record.WStep, Record.wLetter] at hs ⊢
        intro p hp
        rw [h.itemLen] at hp ⊢
        rw [h.same.program]
        have := h.join (a := .content f (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) A p))
          (b := .side κ c (if rev then off + Record.itemLen Cat r q - 1 - p else off + p))
        exact this.mpr (hs p hp)
    | side κ c off rev =>
      cases X' with
      | content f' A' => simp only [Record.WStep] at hs
      | side κ' c' off' rev' =>
        simp only [swapB, Record.WStep, Record.wLetter] at hs ⊢
        intro p hp
        rw [h.itemLen] at hp ⊢
        have := h.join (a := .side κ c (if rev then off + Record.itemLen Cat r q - 1 - p else off + p))
          (b := .side κ' c' (if rev' then off' + Record.itemLen Cat r q - 1 - p else off' + p))
        exact this.mpr (hs p hp)
  backFwd _ _ X _ := by rw [swapB_inv h.inv]; exact Relation.EqvGen.refl _
  newLeaf _ h' := absurd trivial h'
  newRibbons _ _ h' := absurd trivial h'
  newChains _ _ h' := absurd trivial h'

/-- **The renaming of the keys keeps the runs of the diagram.** -/
theorem Record.VisitKeySwap.runLink : Record.RunLink Cat K r r' := Record.RunLink.iso (runIso_keySwap h)

/-- **The renaming of the keys keeps the cover of the faces.** -/
theorem Record.VisitKeySwap.face_cover (hc : FaceCover Cat K r) : FaceCover Cat K r' := by
  refine faceCover_of_same h.same (fun s => (π s.1, s.2.1, s.2.2)) ?_ h.slots hc
  intro q _ _ κ c sd hso
  refine ⟨π κ, c, sd, ?_, fun _ _ => rfl⟩
  unfold Record.SideOcc at hso ⊢
  simp only [h.crossings, h.readouts, h.same.program, h.sideDual]
  exact hso

end Swap

end SymPlGH.Paper.Section14Record
