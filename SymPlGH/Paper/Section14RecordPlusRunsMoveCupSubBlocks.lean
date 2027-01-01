module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover

/-!
# The occurrences of a subdivision by cups and a crossing, as blocks (Lemma 14.8, Lemma 14.40, (R3))

The chains of a subdivision by cups and a crossing (`Record.CupSub`) need the occurrence data of the new content of
the face `fa`, a chain of cups placed on the old content `X'` between its old ports `W₁` and `W₂` on the pieces `Wc`
(`cupSeq`), and of the string `Y` of the crossing `K₀`, the pieces one after the other (`Record.CupChain`). In the new
diagram, the occurrence of a piece at the far side of `K₀` is joined to the one at its near side, which stands at the
second half of its cup at the target of the new content, chained there to the one at the first half of the cup
(`Record.CupChain.far_hub`); the first half of the cup is read where the moved letters are read
(`Record.CupSub.slot_C`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The occurrences in the ports `W` of the program `ws'` stand, as blocks, at sides of the letters `S` or at old
occurrences at the letters `T`** (the clause of `Record.SlotOcc`, with the ports read in `ws'`). -/
def Record.PortCoverB (r : Record) (ws' : WordProgram) (q : ℕ) (W : List (ℕ × Bool)) (S : List (ℕ × ℕ × ℕ))
    (T : List WPos) : Prop :=
  0 < Record.itemLen Cat r q → ∀ L w R, W = L ++ w :: R → ∀ kd ∈ portOccs (Cat.plusProgram ws') (Cat.flatAddr ws' q) w,
    (∃ κ c sd, Record.SideOcc Cat r q κ c sd ∧ ∀ p < Record.itemLen Cat r q,
      S[Cat.pLen ws' L + Cat.occPos ws' (Cat.flatAddr ws' q) kd p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) sd p)) ∨
    (∃ f X, Record.WBlockAt Cat K r q (.content f X) ∧ ∀ p < Record.itemLen Cat r q,
      T[Cat.pLen ws' L + Cat.occPos ws' (Cat.flatAddr ws' q) kd p]? = some (Record.wLetter Cat r q (.content f X) p))

/-- The moved letters of the reading of `fW`. -/
abbrev Record.movedS (r : Record) (fW u L : ℕ) : List (ℕ × ℕ × ℕ) := ((Record.readingSlots Cat r fW).drop u).take L

/-- The reading of `fa` before the cups is the old reading, with the far side of `K₀` at the moved letters when the
moved letters are read in `fa`. -/
def Record.baseSlots (r : Record) (fa fW u L K₀ : ℕ) : List (ℕ × ℕ × ℕ) :=
  if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa) else Record.readingSlots Cat r fa

/-- **The chain data of a subdivision by cups and a crossing** (see the head of the file); `q < r.program.length` are
the nodes of `r`. The nodes `q` with `q + delay q < r.program.length` are the old ones, those with
`r.program.length ≤ q + delay q` the new ones: by default the nodes of `r` and the nodes beyond its program; a positive
delay counts nodes of the program of `r` that the diagram of `r` does not use (the nodes written for the string `Y`)
as new. -/
structure Record.CupChain (r r' : Record) (fa fW u L K₀ Y A : ℕ) (X' : CExpr P.R.signature)
    (W₁ Wc W₂ : List (ℕ × Bool)) (delay : ℕ → ℕ := fun _ => 0) : Prop where
  lenLe : r.program.length ≤ r'.program.length
  itemLen : ∀ q < r.program.length, Record.itemLen Cat r' q = Record.itemLen Cat r q
  letterEq : ∀ q < r.program.length, ∀ B p,
    blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) B p =
      blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p
  blockO : ∀ f < r.faces.length, f ≠ fa → ∀ q < r.program.length, ∀ B,
    OccAt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) (Cat.flatAddr r'.program q) B ↔
      OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r f) (Cat.flatAddr r.program q) B
  stepO : ∀ f < r.faces.length, f ≠ fa → ∀ q < r.program.length, ∀ B B',
    ChainStep (Cat.plusProgram r.program) (Record.tagF Cat K r f) (Cat.flatAddr r.program q) B B' →
      ChainStep (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) (Cat.flatAddr r'.program q) B B'
  tagA : Record.tagF Cat K r' fa = Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)
  blockA : ∀ q < r.program.length, ∀ B, OccAtO Cat r'.program X' 0 (Cat.flatAddr r'.program q) B ↔
    OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) (Cat.flatAddr r.program q) B
  stepA : ∀ q < r.program.length, ∀ B B',
    ChainStep (Cat.plusProgram r.program) (Record.tagF Cat K r fa) (Cat.flatAddr r.program q) B B' →
      ChainStep (Cat.plusProgram r'.program) X' (Cat.flatAddr r'.program q) B B'
  tgtX : tgtL (Cat.plusProgram r'.program) X' 0 = Record.tgtF Cat K r fa
  tgtCov : ∀ q < r.program.length, TgtCover Cat r'.program X' (W₁ ++ W₂) (Cat.flatAddr r'.program q)
  lenW₁ : Cat.pLen r'.program W₁ = A
  lenWc : Cat.pLen r'.program Wc = L
  coverA : ∀ q < r.program.length, Record.PortCoverB Cat K r r'.program q (W₁ ++ W₂) (Record.readingSlots Cat r fa)
    ((Record.tgtF Cat K r fa).map (WPos.content fa))
  coverC : ∀ q, q + delay q < r.program.length → Record.PortCoverB Cat K r r'.program q Wc (Record.movedS Cat r fW u L)
    (Record.movedT Cat K r fW u L)
  movedCup : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ κ c sd (m : ℕ → ℕ), Record.SideOcc Cat r q κ c sd →
    (∀ p < Record.itemLen Cat r q, (Record.movedS Cat r fW u L)[m p]? =
      some (κ, c, occPos (Record.itemLen Cat r q) sd p)) →
    ∃ L₀ w R₀ kd', Wc = L₀ ++ w :: R₀ ∧ kd' ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w ∧
      ∀ p < Record.itemLen Cat r q, Cat.pLen r'.program L₀ + Cat.occPos r'.program (Cat.flatAddr r'.program q) kd' p = m p
  hY : Y < r'.program.length
  dualFar : Record.sideDual r' K₀ 1 = false
  dualNear : Record.sideDual r' K₀ 0 = true
  ycatL : ∀ q < r'.program.length, ∀ L₀ w R₀ kd', Wc = L₀ ++ w :: R₀ →
    kd' ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w →
    (Cat.pLen r'.program L₀ + kd'.1, kd'.2) ∈
      portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Cat.flatAddr r'.program Y, false)
  ycatR : ∀ q, q + delay q < r.program.length → ∀ kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q)
      (Cat.flatAddr r'.program Y, false),
    ∃ L₀ w R₀ kd', Wc = L₀ ++ w :: R₀ ∧ kd' ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w ∧
      kd = (Cat.pLen r'.program L₀ + kd'.1, kd'.2)
  sideB : ∀ q < r.program.length, ∀ κ c kd, κ ≠ K₀ → (Record.SideOcc Cat r' q κ c kd ↔ Record.SideOcc Cat r q κ c kd)
  keyed : ∀ f < r.faces.length, ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ, (Record.readingSlots Cat r f)[j]? = some (κ, c, k) → j = b + k
  movedWhole : ∀ j j' κ c k k', (Record.readingSlots Cat r fW)[j]? = some (κ, c, k) →
    (Record.readingSlots Cat r fW)[j']? = some (κ, c, k') → u ≤ j → j < u + L → u ≤ j' ∧ j' < u + L
  shared : ∀ q < r.program.length, (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
  newO : ∀ f < r.faces.length, f ≠ fa → ∀ q, r.program.length ≤ q + delay q → q < r'.program.length →
    0 < Record.itemLen Cat r' q → ∀ B,
    ¬ OccAt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) (Cat.flatAddr r'.program q) B
  newX : ∀ q, r.program.length ≤ q + delay q → q < r'.program.length → 0 < Record.itemLen Cat r' q → ∀ B,
    ¬ OccAtO Cat r'.program X' 0 (Cat.flatAddr r'.program q) B
  newW : ∀ q, r.program.length ≤ q + delay q → q < r'.program.length → ∀ w ∈ W₁ ++ W₂,
    portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w = []
  newSide : ∀ q, r.program.length ≤ q + delay q → q < r'.program.length → ∀ κ c kd, Record.SideOcc Cat r' q κ c kd → κ = K₀
  newY : ∀ q, r.program.length ≤ q + delay q → q < r'.program.length →
    ∀ kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Cat.flatAddr r'.program Y, false),
    ∀ kd' ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Cat.flatAddr r'.program Y, false),
      kd = kd'

/-- A chain inside the content of a face is a chain of the diagram. -/
theorem wChain_of_chainLinkedF {r : Record} {f q : ℕ} (hf : f < r.faces.length) {B B' : OccBlock}
    (h : ChainLinked (Cat.plusProgram r.program) (Record.tagF Cat K r f) (Cat.flatAddr r.program q) B B') :
    Record.WChainLinked Cat K r q (.content f B) (.content f B') := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨⟨hf, hab.1⟩, ⟨hf, hab.2.1⟩, rfl, hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

variable {Cat K}

/-- **A step from the content of a face to a side**, letter by letter at the places of the reading. -/
theorem wStep_content_side {r : Record} {f q κ c off : ℕ} {rev : Bool} {TB : OccBlock} (hf : f < r.faces.length)
    (h : ∀ p < Record.itemLen Cat r q, ∃ (j : ℕ) (b : Bool),
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[j]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB p, b) ∧
      (Record.readingSlots Cat r f)[j]? = some (κ, c, occPos (Record.itemLen Cat r q) (off, rev) p)) :
    Record.WStep Cat K r q (.content f TB) (.side κ c off rev) := by
  intro p hp
  obtain ⟨j, b, h1, h2⟩ := h p hp
  exact ⟨hf, j, b, h1, by rw [h2]; rfl⟩

theorem runTgt_of_tgtL {ws : WordProgram} {c : CExpr P.R.signature} {j : ℕ} {z : ℕ × ℕ}
    (h : (tgtL (Cat.plusProgram ws) c 0)[j]? = some z) : ∃ b, (runTgt (Cat.plusProgram ws) c 0)[j]? = some (z, b) := by
  simp only [tgtL, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨z', b⟩, h1, h2⟩ := h
  exact ⟨b, by rw [h1, ← h2]⟩

theorem occPos_eq_cat' {ws : WordProgram} {Q n : ℕ} (hn : n = Cat.qLen ws Q) (kd : ℕ × Bool) (p : ℕ) :
    occPos n kd p = Cat.occPos ws Q kd p := by
  subst hn; rfl

section Hyp

variable {r r' : Record} {fa fW u L K₀ Y A : ℕ} {tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)} {CF : List (ℕ × ℕ)}
  {X' : CExpr P.R.signature} {W₁ Wc W₂ : List (ℕ × Bool)} {delay : ℕ → ℕ}
  (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A tr CF)
  (C : Record.CupChain Cat K r r' fa fW u L K₀ Y A X' W₁ Wc W₂ delay)
include H


/-! ## The reading of `fa` after the cups -/

theorem Record.CupSub.slot_C {m : ℕ} (hm : m < L) :
    (Record.readingSlots Cat r' fa)[A + m]? = (Record.movedS Cat r fW u L)[m]? := by
  obtain ⟨-, hlb, hmin⟩ := H.lens
  rw [H.slotsA, insL_getElem? (by rw [hlb]; exact H.hA), if_neg (by omega)]
  simp only [List.length_append, List.length_take, List.length_drop, hmin, length_nearSlots]
  rw [if_pos (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hmin]; omega)]

theorem Record.CupSub.slot_D {m : ℕ} (hm : m < L) :
    (Record.readingSlots Cat r' fa)[A + L + m]? = some (K₀, 0, m) := by
  obtain ⟨-, hlb, hmin⟩ := H.lens
  rw [H.slotsA, insL_getElem? (by rw [hlb]; exact H.hA), if_neg (by omega)]
  simp only [List.length_append, List.length_take, List.length_drop, hmin, length_nearSlots]
  rw [if_pos (by omega), List.getElem?_append_right (by simp [hmin]; omega)]
  simp only [List.length_take, List.length_drop, hmin, nearSlots_getElem?]
  rw [if_pos (by omega)]; congr 3; omega

theorem Record.CupSub.slot_lo {j : ℕ} (hj : j < A) :
    (Record.readingSlots Cat r' fa)[j]? = (Record.baseSlots Cat r fa fW u L K₀)[j]? := by
  obtain ⟨-, hlb, -⟩ := H.lens
  rw [H.slotsA, insL_getElem? (by rw [hlb]; exact H.hA), if_pos hj]; rfl

theorem Record.CupSub.slot_hi {j : ℕ} (hj : A ≤ j) :
    (Record.readingSlots Cat r' fa)[j + (L + L)]? = (Record.baseSlots Cat r fa fW u L K₀)[j]? := by
  obtain ⟨-, hlb, hmin⟩ := H.lens
  rw [H.slotsA, insL_getElem? (by rw [hlb]; exact H.hA), if_neg (by omega)]
  simp only [List.length_append, List.length_take, List.length_drop, hmin, length_nearSlots]
  rw [if_neg (by omega), Nat.add_sub_cancel]; rfl

theorem Record.CupSub.base_far (hW : fa = fW) {j : ℕ} (h1 : u ≤ j) (h2 : j < u + L) :
    (Record.baseSlots Cat r fa fW u L K₀)[j]? = some (K₀, 1, j - u) := by
  have hl := H.uL
  subst hW
  unfold Record.baseSlots
  rw [if_pos rfl, replL_getElem? (by simpa using hl), if_neg (by omega), if_pos (by simp; omega), farSlots_getElem?,
    if_pos (by omega)]

theorem Record.CupSub.base_old {j : ℕ} (h : ¬ (fa = fW ∧ u ≤ j ∧ j < u + L)) :
    (Record.baseSlots Cat r fa fW u L K₀)[j]? = (Record.readingSlots Cat r fa)[j]? := by
  have hl := H.uL
  unfold Record.baseSlots
  split_ifs with hW
  · subst hW
    rw [replL_getElem? (by simpa using hl)]
    split_ifs with h1 h2
    · rfl
    · exfalso; rw [length_farSlots] at h2; exact h ⟨rfl, by omega, h2⟩
    · rfl
  · rfl

theorem Record.CupSub.slotW_far (hW : fW ≠ fa) {m : ℕ} (hm : m < L) :
    (Record.readingSlots Cat r' fW)[u + m]? = some (K₀, 1, m) := by
  have hl := H.uL
  rw [H.slotsW hW, replL_getElem? (by simpa using hl), if_neg (by omega), if_pos (by simp; omega),
    Nat.add_sub_cancel_left, farSlots_getElem?, if_pos hm]

omit H in
theorem Record.CupSub.movedS_getElem? {m : ℕ} (hm : m < L) :
    (Record.movedS Cat r fW u L)[m]? = (Record.readingSlots Cat r fW)[u + m]? := by
  unfold Record.movedS; rw [List.getElem?_take_of_lt hm, List.getElem?_drop]

/-! ## The occurrences at the cups and at the crossing -/

include C


omit H in
theorem Record.CupChain.tgt_fa {j : ℕ} {z : ℕ × ℕ}
    (h : (tgtL (Cat.plusProgram r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)) 0)[j]? = some z) :
    ∃ b, (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some (z, b) := by
  rw [C.tagA]; exact runTgt_of_tgtL h

theorem Record.CupChain.occ_fa {q : ℕ} {B : OccBlock}
    (h : OccAtO Cat r'.program (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)) 0 (Cat.flatAddr r'.program q) B) :
    Record.WBlockAt Cat K r' q (.content fa B) :=
  ⟨H.hfa', by
    have e : Record.nodeTagged Cat K r' (Record.faceContent r' fa) = _ := C.tagA
    rw [e]; exact h⟩

theorem Record.CupChain.chain_fa {q : ℕ} {B B' : OccBlock}
    (h : ChainO Cat r'.program (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length)) 0 (Cat.flatAddr r'.program q) B B') :
    Record.WChainLinked Cat K r' q (.content fa B) (.content fa B') := by
  refine wChain_of_chainLinkedF Cat K H.hfa' ?_
  rw [C.tagA]; exact ChainO.chainLinked h

theorem Record.CupChain.plenY (h0 : 0 < L) : Cat.plen r'.program (Cat.flatAddr r'.program Y, false) = L := by
  have h1 := (itemLen_eq_qLen (Cat := Cat) C.hY).symm
  rw [plen_eq]
  exact h1.trans (H.lenY (H.memY h0))

omit H in
theorem Record.CupChain.split_Wc {L₀ : List (ℕ × Bool)} {w : ℕ × Bool} {R₀ : List (ℕ × Bool)}
    (hWc : Wc = L₀ ++ w :: R₀) :
    L₀.length < Wc.length ∧ Wc.take L₀.length = L₀ ∧ Wc.getD L₀.length (0, false) = w ∧
      Wc.drop (L₀.length + 1) = R₀ ∧
      Cat.pLen r'.program L₀ + Cat.plen r'.program w + Cat.pLen r'.program R₀ = L := by
  subst hWc
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · rw [show L₀.length + 1 = (L₀ ++ [w]).length by simp, show L₀ ++ w :: R₀ = (L₀ ++ [w]) ++ R₀ by simp,
      List.drop_left]
  · rw [← C.lenWc, pLen_append, pLen_cons]; omega

/-- **The far side of `K₀` at a piece is chained to the first half of its cup at the target of `fa`**: through the
near side of `K₀` and the second half of the cup. -/
theorem Record.CupChain.far_hub {q : ℕ} (hq : q < r'.program.length) {L₀ : List (ℕ × Bool)} {w : ℕ × Bool}
    {R₀ : List (ℕ × Bool)} (hWc : Wc = L₀ ++ w :: R₀) {kd' : ℕ × Bool}
    (hk : kd' ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w)
    (hpos : 0 < Record.itemLen Cat r' q) :
    ∃ TB₁ R₁, TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length))
        (seqPorts W₁ Wc W₂ Wc.length) (Cat.flatAddr r'.program q) TB₁ (W₁ ++ L₀) w R₁ kd' ∧
      Record.WBlockAt Cat K r' q (.side K₀ 1 (Cat.pLen r'.program L₀ + kd'.1) kd'.2) ∧
      Record.WChainLinked Cat K r' q (.side K₀ 1 (Cat.pLen r'.program L₀ + kd'.1) kd'.2) (.content fa TB₁) ∧
      ∃ TB₂ R₂, TgtBlockAt (Cat := Cat) (ws := r'.program) (Cat.chainE r'.program X' (cupSeq W₁ Wc W₂ Wc.length))
        (seqPorts W₁ Wc W₂ Wc.length) (Cat.flatAddr r'.program q) TB₂ (W₁ ++ Wc ++ dualPorts R₀) (dualP w) R₂
        (Cat.flipK r'.program (Cat.flatAddr r'.program q) w kd') ∧
      Record.WChainLinked Cat K r' q (.side K₀ 1 (Cat.pLen r'.program L₀ + kd'.1) kd'.2) (.content fa TB₂) := by
  obtain ⟨hi, htake, hget, hdrop, hsum⟩ := C.split_Wc hWc
  have hk' : kd' ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) (Wc.getD L₀.length (0, false)) := by rw [hget]; exact hk
  obtain ⟨TB₁, TB₂, R₁, R₂, t₁, t₂, c₁₂⟩ := mirror_cupSeq (x := X') (P1 := W₁) (P2 := W₂) hi hk'
  rw [htake, hget] at t₁
  rw [hget, hdrop] at t₂
  have hle := occ_le Cat r'.program hk
  set n := Record.itemLen Cat r' q with hn
  have hnQ : Cat.qLen r'.program (Cat.flatAddr r'.program q) = n := (itemLen_eq_qLen hq).symm
  rw [hnQ] at hle
  have hL0 : 0 < L := by omega
  have hmem := H.memY hL0
  have hlenY := H.lenY hmem
  have hplY := C.plenY H hL0
  have hYk := C.ycatL q hq L₀ w R₀ kd' hWc hk
  set off := Cat.pLen r'.program L₀ + kd'.1
  have hYn := portOccs_dualP Cat r'.program hYk
  rw [hplY, hnQ] at hYn
  -- the far and the near blocks
  have hF : Record.WBlockAt Cat K r' q (.side K₀ 1 off kd'.2) :=
    ⟨.inl ⟨Y, hmem, by decide⟩, Y, .inl hmem, by rw [C.dualFar]; exact hYk⟩
  have hN : Record.WBlockAt Cat K r' q (.side K₀ 0 (L - off - n) (!kd'.2)) :=
    ⟨.inl ⟨Y, hmem, by decide⟩, Y, .inl hmem, by rw [C.dualNear]; exact hYn⟩
  have sNF : Record.WStep Cat K r' q (.side K₀ 0 (L - off - n) (!kd'.2)) (.side K₀ 1 off kd'.2) := by
    intro p hp
    refine ⟨rfl, .inl ⟨Y, hmem, rfl, rfl, ?_, ?_⟩⟩ <;>
    · rw [hlenY]
      cases hb : kd'.2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega
  -- the second half of the cup at the target, against the near side
  have hTB₂ : Record.WBlockAt Cat K r' q (.content fa TB₂) := C.occ_fa H t₂.2.2.1
  have sDN : Record.WStep Cat K r' q (.content fa TB₂) (.side K₀ 0 (L - off - n) (!kd'.2)) := by
    refine wStep_content_side H.hfa' fun p hp => ?_
    have hpQ : p < Cat.qLen r'.program (Cat.flatAddr r'.program q) := by rw [hnQ]; exact hp
    obtain ⟨b, hb⟩ := C.tgt_fa (t₂.2.2.2 p hpQ)
    refine ⟨_, b, hb, ?_⟩
    have hA := C.lenW₁
    have e : Cat.pLen r'.program (W₁ ++ Wc ++ dualPorts R₀) + Cat.occPos r'.program (Cat.flatAddr r'.program q) (Cat.flipK r'.program (Cat.flatAddr r'.program q) w kd') p =
        A + L + (Cat.pLen r'.program R₀ + Cat.occPos r'.program (Cat.flatAddr r'.program q) (Cat.flipK r'.program (Cat.flatAddr r'.program q) w kd') p) := by
      rw [pLen_append, pLen_append, pLen_dualPorts, C.lenWc, hA]; omega
    have hm : Cat.pLen r'.program R₀ + Cat.occPos r'.program (Cat.flatAddr r'.program q) (Cat.flipK r'.program (Cat.flatAddr r'.program q) w kd') p < L := by
      unfold PlusCatalogue.occPos PlusCatalogue.flipK; rw [hnQ]
      cases hb : kd'.2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega
    rw [e, H.slot_D hm]
    congr 3
    unfold PlusCatalogue.occPos PlusCatalogue.flipK occPos; rw [hnQ]
    cases hb : kd'.2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hF₂ : Record.WChainLinked Cat K r' q (.side K₀ 1 off kd'.2) (.content fa TB₂) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hN, hF, sNF⟩))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hTB₂, hN, sDN⟩))
  refine ⟨TB₁, R₁, t₁, hF, ?_, TB₂, R₂, t₂, hF₂⟩
  exact Relation.EqvGen.trans _ _ _ hF₂ (C.chain_fa H (Relation.EqvGen.symm _ _ c₁₂))

end Hyp

end SymPlGH.Paper.Section14Record
