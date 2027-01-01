module

public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The target of the content of a face against the letters of its reading (Lemma 14.40)

At a record of a stage, the items of the target of the content of a face have the word of its reading
(`Record.itemsWord_faceTarget`), so their ports have as many letters as the reading has letters
(`Record.pLen_faceTarget`), and the expansion with markers of the content reads as many letters at its target
(`Record.tgtL_faceContent_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {letters : List ℕ} {r : Record}

theorem Record.exprLegs_lt {c : ℕ} {la : List Item × List Item} (h : r.exprLegs K c = some la) :
    c < r.exprs.length := by
  by_contra hc
  simp only [Record.exprLegs] at h
  rw [List.getD_eq_default _ _ (by rw [length_legsFrom_ports]; simp; omega)] at h
  cases h

/-- **The items of the target of the content of a face have the word of its reading.** -/
theorem Record.itemsWord_faceTarget (hS : StageInv K letters r) {f : ℕ} (hf : f < r.faces.length)
    {s t : List Item} (h : r.exprLegs K (Record.faceContent r f) = some (s, t)) :
    itemsWord r.program t = (Record.faceReading (r.faces.getD f ([], [], 0))).flatMap r.itemWord := by
  obtain ⟨src, tgt, he, -, hw, -⟩ := hS.typed _ (Record.exprLegs_lt h)
  rw [h] at he
  cases he
  have hc := hS.contentWord _ (List.getElem_mem hf)
  rw [List.getD_eq_getElem _ _ hf]
  rw [hw, ← hc]
  simp [Record.faceContent, List.getElem?_eq_getElem hf]

theorem flatW_itemWord_length (it : RItem) :
    (Cat.flatW (r.itemWord it)).length = Record.itemLen Cat r it.node := by
  have hd : ∀ w, (Cat.flatW (WordNode.dualWord w)).length = (Cat.flatW w).length := fun w => by
    unfold PlusCatalogue.flatW; rw [Cat.flatMap_wl_dualWord]; simp [WordNode.dualWord]
  have hc : ∀ p inv, (Cat.flatW (crossWord r.program p inv)).length = (Cat.flatW (r.program.word p)).length := by
    intro p inv; unfold crossWord; split <;> simp [hd]
  unfold Record.itemWord Record.itemLen
  split <;> simp [hd, hc]

/-- **The ports of the items of the target of the content of a face have as many letters as its reading.** -/
theorem Record.pLen_faceTarget (hS : StageInv K letters r) {f : ℕ} (hf : f < r.faces.length)
    {s t : List Item} (h : r.exprLegs K (Record.faceContent r f) = some (s, t)) :
    Cat.pLen r.program (Cat.ports r.program t) = (Record.readingSlots Cat r f).length := by
  have hin := Record.exprLegs_inProgram K r hS.typed _ _ h
  rw [← PlusCatalogue.length_pw, Cat.pw_ports r.program t (fun it hit => hin it (List.mem_append_right _ hit)),
    List.length_map, Record.itemsWord_faceTarget hS hf h]
  unfold Record.readingSlots
  generalize Record.faceReading (r.faces.getD f ([], [], 0)) = L
  induction L with
  | nil => simp [PlusCatalogue.flatW]
  | cons it L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range] at ih ⊢
      rw [← ih, PlusCatalogue.flatW, List.flatMap_append, List.length_append, ← PlusCatalogue.flatW,
        flatW_itemWord_length]
      rfl

/-- **The expansion with markers of the content of a face reads, at its target, as many letters as its reading.** -/
theorem Record.tgtL_faceContent_length (hS : StageInv K letters r) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K) {f : ℕ} (hf : f < r.faces.length)
    {s t : List Item} (h : r.exprLegs K (Record.faceContent r f) = some (s, t)) :
    (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).length =
      (Record.readingSlots Cat r f).length := by
  rw [length_tgtL, (Record.nodeTagged_lengths hl hold hS.typed hcov h 0).2, Record.pLen_faceTarget hS hf h]

end SymPlGH.Paper.Section14Record
