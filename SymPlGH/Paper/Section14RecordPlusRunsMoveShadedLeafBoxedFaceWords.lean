module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverEnds
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalStage

/-!
# Faces covered by their own targets, from the words of their readings (proof of Lemma 14.23)

A face whose content has target items with the word of its reading has as many letters in the ports of the target as
in its reading (`Record.pLen_of_words`). So a face whose content reads the ports of its target items by identity
leaves is covered as soon as those items have the word of its reading (`Record.faceCoverAt_of_words`), and a face
with the empty reading is covered outright (`Record.faceCoverAt_of_words_nil`). A tracked face (`Record.FaceTrack`)
carries these words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **Target items with the word of the reading have as many letters in their ports as the reading.** -/
theorem Record.pLen_of_words (hT : r.WellTyped K) {f : ℕ} {s t : List Item}
    (h : r.exprLegs K (Record.faceContent r f) = some (s, t))
    (hw : itemsWord r.program t = (Record.faceReading (r.faces.getD f ([], [], 0))).flatMap r.itemWord) :
    Cat.pLen r.program (Cat.ports r.program t) = (Record.readingSlots Cat r f).length := by
  have hin := Record.exprLegs_inProgram K r hT _ _ h
  rw [← PlusCatalogue.length_pw, Cat.pw_ports r.program t (fun it hit => hin it (List.mem_append_right _ hit)),
    List.length_map, hw]
  unfold Record.readingSlots
  generalize Record.faceReading (r.faces.getD f ([], [], 0)) = L
  induction L with
  | nil => simp [PlusCatalogue.flatW]
  | cons it L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range] at ih ⊢
      rw [← ih, PlusCatalogue.flatW, List.flatMap_append, List.length_append, ← PlusCatalogue.flatW,
        flatW_itemWord_length]
      rfl

/-- **A face whose content reads the ports of its target items by identity leaves is covered**, when those items have
the word of its reading. -/
theorem Record.faceCoverAt_of_words (hT : r.WellTyped K) {f : ℕ} (hf : f < r.faces.length)
    (h : ∀ t, r.exprLegs K (Record.faceContent r f) = some ([], t) →
      itemsWord r.program t = (Record.faceReading (r.faces.getD f ([], [], 0))).flatMap r.itemWord ∧
      PortsOut Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.ports r.program t)) :
    FaceCoverAt (Cat := Cat) (K := K) r f := by
  intro t ht
  obtain ⟨hw, hpo⟩ := h t ht
  exact slotOcc_of_portsOut hf (Record.pLen_of_words hT ht hw).symm hpo

/-- **A face with the empty reading is covered**, when the target items of its content have the word of its
reading. -/
theorem Record.faceCoverAt_of_words_nil (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hT : r.WellTyped K) (hcov : r.Covered Cat K) {f : ℕ} (hnil : Record.faceReading (r.faces.getD f ([], [], 0)) = [])
    (h : ∀ t, r.exprLegs K (Record.faceContent r f) = some ([], t) →
      itemsWord r.program t = (Record.faceReading (r.faces.getD f ([], [], 0))).flatMap r.itemWord) :
    FaceCoverAt (Cat := Cat) (K := K) r f := by
  intro t ht
  have h1 := Record.pLen_of_words (Cat := Cat) hT ht (h t ht)
  have hS : Record.readingSlots Cat r f = [] := by unfold Record.readingSlots; rw [hnil]; rfl
  rw [hS] at h1 ⊢
  have h2 : (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).length = 0 := by
    rw [length_tgtL, (Record.nodeTagged_lengths hl hold hT hcov ht 0).2]; exact h1
  have hT' : (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map
      (WPos.content f) = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_map]; exact h2)
  rw [hT']
  exact Record.slotOcc_of_pLen_zero h1

/-- **A tracked face whose content reads the ports of its target items by identity leaves is covered.** -/
theorem Record.FaceTrack.faceCoverAt {fi : ℕ} {A : List RItem} {ta : List Item} (H : Record.FaceTrack K r fi A ta)
    (hT : r.WellTyped K)
    (hpo : PortsOut Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fi)) (Cat.ports r.program ta)) :
    FaceCoverAt (Cat := Cat) (K := K) r fi := by
  refine Record.faceCoverAt_of_words hT H.fi_lt fun t ht => ?_
  rw [H.legs] at ht
  have e : ta = t := by simpa using ht
  subst e
  rw [H.reading]
  exact ⟨H.words, hpo⟩

/-- **A tracked face with the empty reading is covered.** -/
theorem Record.FaceTrack.faceCoverAt_nil {fi : ℕ} {ta : List Item} (H : Record.FaceTrack K r fi [] ta)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hT : r.WellTyped K) (hcov : r.Covered Cat K) :
    FaceCoverAt (Cat := Cat) (K := K) r fi := by
  refine Record.faceCoverAt_of_words_nil hl hold hT hcov (by rw [H.reading]) fun t ht => ?_
  rw [H.legs] at ht
  have e : ta = t := by simpa using ht
  subst e
  rw [H.reading]
  exact H.words

end SymPlGH.Paper.Section14Record
