module

public import SymPlGH.Paper.Section14RecordMoveWBClearRelistKeep
public import SymPlGH.Paper.Section14RecordPlusRunsGrowSame

/-!
# A face listed from another dart keeps the invariant of the expansion (Theorem 14.10, Lemma 14.23)

When the darts of the face `fi` before its `j`-th dart carry no items, listing it from its `j`-th dart keeps its
reading and its content (`Record.relistKeep`): the record has the same diagram (`Record.SameDiagram`), the same
contents and the same forms, so it keeps the invariant of the expansion and the cover of the faces
(`plusInvCover_relistKeep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {r : Record} {fi j : ℕ}

theorem relistKeep_faceGetD (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (hA : r.relistFront fi j = []) (f : ℕ) :
    Record.faceReading ((r.relistKeep fi j).faces.getD f ([], [], 0)) = Record.faceReading (r.faces.getD f ([], [], 0)) ∧
      ((r.relistKeep fi j).faces.getD f ([], [], 0)).2.2 = (r.faces.getD f ([], [], 0)).2.2 := by
  by_cases hf : f = fi
  · subst hf
    have e : (r.relistKeep f j).faces.getD f ([], [], 0) = r.relistFace f j (r.faceGet f).2.2 := by
      simp only [Record.relistKeep, List.getD_eq_getElem?_getD, List.getElem?_set_self hfi, Option.getD_some]
    rw [e, relistKeep_reading hj hA]
    exact ⟨rfl, rfl⟩
  · have e : (r.relistKeep fi j).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
      simp only [Record.relistKeep, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]
    rw [e]
    exact ⟨rfl, rfl⟩

theorem relistKeep_faceContent (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (hA : r.relistFront fi j = []) (f : ℕ) : Record.faceContent (r.relistKeep fi j) f = Record.faceContent r f :=
  (relistKeep_faceGetD hfi hj hA f).2

/-- The nodes of the items stay. -/
theorem itemNodes_relistKeep (hfi : fi < r.faces.length) (p : ℕ) :
    p ∈ Record.itemNodes (r.relistKeep fi j) ↔ p ∈ Record.itemNodes r := by
  unfold Record.itemNodes Record.allItems
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ((⟨it, ⟨f, hf, hit⟩, rfl⟩ | h) | h)
    · left; left
      rcases mem_relistKeep_faces hf with rfl | ⟨i, hi, -, rfl⟩
      · refine ⟨it, ⟨r.faceGet fi, ?_, ?_⟩, rfl⟩
        · simp only [Record.faceGet, List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem hfi
        · simp only [Record.relistFace] at hit
          exact (List.Perm.flatten (List.rotate_perm _ _)).subset hit
      · exact ⟨it, ⟨_, List.getElem_mem hi, hit⟩, rfl⟩
    · exact .inl (.inr h)
    · exact .inr h
  · rintro ((⟨it, ⟨f, hf, hit⟩, rfl⟩ | h) | h)
    · left; left
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      by_cases hif : i = fi
      · subst hif
        refine ⟨it, ⟨r.relistFace i j (r.faceGet i).2.2, ?_, ?_⟩, rfl⟩
        · simp only [Record.relistKeep]
          exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
        · simp only [Record.relistFace, Record.faceGet, List.getD_eq_getElem _ _ hi]
          exact (List.Perm.flatten (List.rotate_perm _ _)).symm.subset hit
      · refine ⟨it, ⟨r.faces[i], ?_, hit⟩, rfl⟩
        simp only [Record.relistKeep]
        exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [List.getElem_set, Ne.symm hif]⟩
    · exact .inl (.inr h)
    · exact .inr h

/-- **A face listed from another dart, its items read first empty, has the same diagram.** -/
theorem relistKeep_sameDiagram (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (hA : r.relistFront fi j = []) : Record.SameDiagram Cat K r (r.relistKeep fi j) where
  program := rfl
  len := by simp [Record.relistKeep]
  tag f := by unfold Record.nodeTagged Record.exprLegs; rw [relistKeep_faceContent hfi hj hA]; rfl
  slots f := by unfold Record.readingSlots; rw [(relistKeep_faceGetD hfi hj hA f).1]; rfl
  crossings := rfl
  readouts := rfl
  invs := rfl
  leaf _ _ _ _ := rfl
  starts _ _ _ _ := rfl
  aux _ _ _ _ := rfl
  shared q h := ⟨h.1, fun p hp => h.2 p ((itemNodes_relistKeep hfi p).mpr hp)⟩

/-- **A face listed from another dart, its items read first empty, keeps the invariant of the expansion and the cover
of the faces.** -/
theorem plusInvCover_relistKeep (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
    (hA : r.relistFront fi j = []) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.relistKeep fi j) ∧ FaceCover Cat K (r.relistKeep fi j) := by
  have hS := relistKeep_sameDiagram (Cat := Cat) (K := K) hfi hj hA
  refine ⟨⟨hS.plusRunInvW hP.1.runs, ?_, ?_⟩, hS.face_cover (fun f => ?_) hP.2⟩
  · intro e he; exact hP.1.covered e he
  · refine formsRun_of_eq (r := r) (r' := r.relistKeep fi j) rfl rfl hS.len (relistKeep_faceContent hfi hj hA) rfl
      (fun q => ⟨hS.shared q, fun h => ⟨h.1, fun p hp => h.2 p ((itemNodes_relistKeep hfi p).mp hp)⟩⟩) hP.1.forms
  · unfold Record.exprLegs; rw [relistKeep_faceContent hfi hj hA]; rfl

end SymPlGH.Paper.Section14Record
