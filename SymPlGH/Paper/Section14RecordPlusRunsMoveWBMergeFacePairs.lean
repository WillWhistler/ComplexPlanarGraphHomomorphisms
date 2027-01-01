module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotPairs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeJoins
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTransfer

/-!
# The pairs of the readings and the targets of the two merged faces (Theorem 14.10, `The diagram`)

`Record.facePairs r f`: the letters of the reading of the face `f` paired with the letters of the diagram at the
target of its content. Through the five steps of the merged content they become `Record.mgPairs6` (rotations, a
juxtaposition and the two closings, `Record.mgPairsT`, `Record.mgPairs5`), the pairs of the reading of the merged face
and the letters that its target goes back to (`mgPairs6_eq`). Every such pair was a pair of one of the two faces, hence
the letter of the diagram stands on the run of the side of the reading there (`facePairs_linked`); a pair of one of
the two faces whose key is not closed stays (`mem_mgPairs6`, under `Record.MergeRegions`, the places of the closed
sides). The pair at a letter of a closed side is unique (`Record.mgGoneLetter`, `mgGoneLetter_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The pairs -/

/-- **The letters of the reading of a face, with the letters of the diagram at the target of its content.** -/
def Record.facePairs (r : Record) (f : ℕ) : List ((ℕ × ℕ × ℕ) × WPos) :=
  (Record.readingSlots Cat r f).zip
    ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map (WPos.content f))

section Steps

variable (r : Record) (fB fD : ℕ) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
  (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))

/-- The letters of the two readings after the rotations and the juxtaposition. -/
def Record.mgSlotsT : List (ℕ × ℕ × ℕ) :=
  (Record.readingSlots Cat r fB).rotate (Cat.rotOLen r.program o₁) ++
    (Record.readingSlots Cat r fD).rotate (Cat.rotOLen r.program o₂)

/-- The letters of the two targets after the rotations and the juxtaposition. -/
def Record.mgTgtT : List WPos :=
  ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).map
      (WPos.content fB)).rotate (Cat.rotOLen r.program o₁) ++
    ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).map
      (WPos.content fD)).rotate (Cat.rotOLen r.program o₂)

/-- The pairs after the rotations and the juxtaposition. -/
def Record.mgPairsT : List ((ℕ × ℕ × ℕ) × WPos) :=
  (Record.facePairs Cat K r fB).rotate (Cat.rotOLen r.program o₁) ++
    (Record.facePairs Cat K r fD).rotate (Cat.rotOLen r.program o₂)

/-- The pairs after the first closing and the last rotation. -/
def Record.mgPairs5 : List ((ℕ × ℕ × ℕ) × WPos) :=
  (closeOTgt Cat r.program o₃ (Record.mgPairsT Cat K r fB fD o₁ o₂)).rotate (Cat.rotOLen r.program o₅)

/-- The pairs of the merged content. -/
def Record.mgPairs6 : List ((ℕ × ℕ × ℕ) × WPos) :=
  closeOTgt Cat r.program o₆ (Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃)

/-- The letters of the readings after the first closing and the last rotation. -/
def Record.mgSlots5 : List (ℕ × ℕ × ℕ) :=
  (closeOTgt Cat r.program o₃ (Record.mgSlotsT Cat r fB fD o₁ o₂)).rotate (Cat.rotOLen r.program o₅)

/-- The letters of the targets after the first closing and the last rotation. -/
def Record.mgTgt5 : List WPos :=
  (closeOTgt Cat r.program o₃ (Record.mgTgtT Cat K r fB fD o₁ o₂)).rotate (Cat.rotOLen r.program o₅)

variable {Cat K r fB fD o₁ o₂ o₅ o₃ o₆}
variable (lB : (Record.readingSlots Cat r fB).length =
    (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length)
  (lD : (Record.readingSlots Cat r fD).length =
    (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length)
include lB lD

theorem mgPairsT_eq : Record.mgPairsT Cat K r fB fD o₁ o₂ =
    (Record.mgSlotsT Cat r fB fD o₁ o₂).zip (Record.mgTgtT Cat K r fB fD o₁ o₂) := by
  unfold Record.mgPairsT Record.mgSlotsT Record.mgTgtT Record.facePairs
  rw [zip_rotate_eq (by rw [lB, List.length_map]), zip_rotate_eq (by rw [lD, List.length_map]),
    List.zip_append (by simp [lB])]

theorem length_mgSlotsT : (Record.mgSlotsT Cat r fB fD o₁ o₂).length = (Record.mgTgtT Cat K r fB fD o₁ o₂).length := by
  simp [Record.mgSlotsT, Record.mgTgtT, lB, lD]

theorem mgPairs5_eq : Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃ =
    (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃).zip (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃) := by
  unfold Record.mgPairs5 Record.mgSlots5 Record.mgTgt5
  rw [mgPairsT_eq lB lD, zip_closeOTgt (length_mgSlotsT lB lD),
    zip_rotate_eq (length_closeOTgt_eq (length_mgSlotsT lB lD) o₃)]

theorem length_mgSlots5 :
    (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃).length = (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃).length := by
  unfold Record.mgSlots5 Record.mgTgt5
  rw [List.length_rotate, List.length_rotate]
  exact length_closeOTgt_eq (length_mgSlotsT lB lD) o₃

theorem mgPairs6_eq : Record.mgPairs6 Cat K r fB fD o₁ o₂ o₅ o₃ o₆ =
    (closeOTgt Cat r.program o₆ (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃)).zip
      (closeOTgt Cat r.program o₆ (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃)) := by
  unfold Record.mgPairs6
  rw [mgPairs5_eq lB lD, zip_closeOTgt (length_mgSlots5 lB lD)]

omit lB lD in
theorem mem_mgPairs6_old {z : (ℕ × ℕ × ℕ) × WPos} (hz : z ∈ Record.mgPairs6 Cat K r fB fD o₁ o₂ o₅ o₃ o₆) :
    z ∈ Record.facePairs Cat K r fB ∨ z ∈ Record.facePairs Cat K r fD := by
  unfold Record.mgPairs6 Record.mgPairs5 Record.mgPairsT at hz
  have h1 := mem_of_mem_closeOTgt (List.mem_rotate.mp (mem_of_mem_closeOTgt hz))
  rcases List.mem_append.mp h1 with h | h
  · exact .inl (List.mem_rotate.mp h)
  · exact .inr (List.mem_rotate.mp h)

end Steps

omit K in
theorem length_closeOTgt_le {α : Type} {ws : WordProgram} (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))
    (l : List α) : (closeOTgt Cat ws o l).length ≤ l.length := by
  cases o with
  | none => exact le_refl _
  | some t => simp only [closeOTgt, List.length_append, List.length_take, List.length_drop]; omega

/-- **The letter of the diagram of a pair of a face stands on the run of its side.** -/
theorem facePairs_linked {r : Record} {f : ℕ} (hf : f < r.faces.length)
    (hl : (Record.readingSlots Cat r f).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).length)
    {z : (ℕ × ℕ × ℕ) × WPos} (hz : z ∈ Record.facePairs Cat K r f) :
    Record.WLinked Cat K r (.side z.1.1 z.1.2.1 z.1.2.2) z.2 := by
  obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hz
  have hS := slotLinked_face (Cat := Cat) (K := K) hf hl
  unfold Record.facePairs at hzj hj
  rw [List.getElem_zip] at hzj
  rw [← hzj]
  rw [List.length_zip] at hj
  exact hS.2 j _ _ _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))

/-! ## The places of the closed sides -/

/-- **The places of the closed sides** through the steps: the first closing closes the far side and then the near
side of the crossing of the key `kP` of the node `p`, the second the near side and then the far side of the crossing
of the key `kR`. -/
structure Record.MergeRegions (r : Record) (fB fD : ℕ) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (kP kR : ℕ) : Prop where
  first : ∀ t, o₃ = some t → ∃ p X₁ X₂, (kP, p) ∈ Record.crossingItems r ∧
    Record.mgSlotsT Cat r fB fD o₁ o₂ = Record.itemSlots Cat r (X₁ ++ ⟨kP, some true, p⟩ :: ⟨kP, some false, p⟩ :: X₂) ∧
    Cat.pLen r.program t.1 = (Record.itemSlots Cat r X₁).length ∧
    2 * Cat.plen r.program t.2.1 = (Record.itemSlots Cat r [⟨kP, some true, p⟩, ⟨kP, some false, p⟩]).length
  second : ∀ t, o₆ = some t → ∃ p X₁ X₂, (kR, p) ∈ Record.crossingItems r ∧
    Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃ =
      Record.itemSlots Cat r (X₁ ++ ⟨kR, some false, p⟩ :: ⟨kR, some true, p⟩ :: X₂) ∧
    Cat.pLen r.program t.1 = (Record.itemSlots Cat r X₁).length ∧
    2 * Cat.plen r.program t.2.1 = (Record.itemSlots Cat r [⟨kR, some false, p⟩, ⟨kR, some true, p⟩]).length

/-- **A pair of one of the two faces whose key is not closed is a pair of the merged content.** -/
theorem mem_mgPairs6 {r : Record} {fB fD : ℕ} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {kP kR : ℕ}
    (hM : Record.MergeRegions Cat r fB fD o₁ o₂ o₅ o₃ o₆ kP kR)
    (lB : (Record.readingSlots Cat r fB).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length)
    (lD : (Record.readingSlots Cat r fD).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length)
    {z : (ℕ × ℕ × ℕ) × WPos} (hz : z ∈ Record.facePairs Cat K r fB ∨ z ∈ Record.facePairs Cat K r fD)
    (h3 : (∃ t, o₃ = some t) → z.1.1 ≠ kP) (h6 : (∃ t, o₆ = some t) → z.1.1 ≠ kR) :
    z ∈ Record.mgPairs6 Cat K r fB fD o₁ o₂ o₅ o₃ o₆ := by
  have hT : z ∈ Record.mgPairsT Cat K r fB fD o₁ o₂ := by
    unfold Record.mgPairsT
    rcases hz with h | h
    · exact List.mem_append_left _ (List.mem_rotate.mpr h)
    · exact List.mem_append_right _ (List.mem_rotate.mpr h)
  have h5 : z ∈ Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃ := by
    unfold Record.mgPairs5
    refine List.mem_rotate.mpr ?_
    cases ho : o₃ with
    | none => exact hT
    | some t =>
      obtain ⟨p, X₁, X₂, -, hS, hA, hm⟩ := hM.first t ho
      have hT' := hT
      rw [mgPairsT_eq lB lD, hS] at hT'
      have hl : (Record.itemSlots Cat r (X₁ ++ ⟨kP, some true, p⟩ :: ⟨kP, some false, p⟩ :: X₂)).length =
          (Record.mgTgtT Cat K r fB fD o₁ o₂).length := by rw [← hS]; exact length_mgSlotsT lB lD
      have key := h3 ⟨t, ho⟩
      have := mem_closeOTgt_zip (Cat := Cat) (ws := r.program) hl hA hm hT' key key
      rw [← hS, ← mgPairsT_eq lB lD] at this
      exact this
  unfold Record.mgPairs6
  cases ho : o₆ with
  | none => exact h5
  | some t =>
    obtain ⟨p, X₁, X₂, -, hS, hA, hm⟩ := hM.second t ho
    have h5' := h5
    rw [mgPairs5_eq lB lD, hS] at h5'
    have hl : (Record.itemSlots Cat r (X₁ ++ ⟨kR, some false, p⟩ :: ⟨kR, some true, p⟩ :: X₂)).length =
        (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃).length := by rw [← hS]; exact length_mgSlots5 lB lD
    have key := h6 ⟨t, ho⟩
    have := mem_closeOTgt_zip (Cat := Cat) (ws := r.program) hl hA hm h5' key key
    rw [← hS, ← mgPairs5_eq lB lD] at this
    exact this

/-! ## The old letter at a closed side -/

open Classical in
/-- **The letter of the diagram paired with a letter of a reading of the two faces.** -/
def Record.mgGoneLetter (r : Record) (fB : ℕ) (Z : List ((ℕ × ℕ × ℕ) × WPos)) (κ c k : ℕ) : WPos :=
  if h : ∃ w, ((κ, c, k), w) ∈ Z then Classical.choose h else .content fB (0, 0)

omit Cat K in
theorem mgGoneLetter_eq {r : Record} {fB : ℕ} {Z : List ((ℕ × ℕ × ℕ) × WPos)} (hnd : (Z.map Prod.fst).Nodup)
    {κ c k : ℕ} {w : WPos} (hw : ((κ, c, k), w) ∈ Z) : Record.mgGoneLetter r fB Z κ c k = w := by
  have hx : ∃ w, ((κ, c, k), w) ∈ Z := ⟨w, hw⟩
  unfold Record.mgGoneLetter
  rw [dif_pos hx]
  have := List.inj_on_of_nodup_map hnd (Classical.choose_spec hx) hw rfl
  exact (Prod.mk.inj this).2

end SymPlGH.Paper.Section14Record
