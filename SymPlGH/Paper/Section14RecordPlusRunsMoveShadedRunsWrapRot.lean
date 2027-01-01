module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapFacts

/-!
# A rotation of a content keeps the facts of the row (Lemma 14.40)

On a record with the facts of the row of the runs (`Record.WrapFacts`), a node `rotate c n` of its expressions that
rotates the content `c` of the face `fi`, reading `A₁ A₂`, by the letters of `A₁`, gives the record with the face `fi`
holding the rotated content and reading `A₂ A₁` (`Record.rotWrap`). It is the content rotated in its face, so it keeps
the runs of the diagram, and it keeps the facts of the row (`Record.rotWrap_link`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The content of the face `fi` rotated**, reading `R` and holding the content `c''`. -/
def Record.rotWrap (r : Record) (fi : ℕ) (R : List RItem) (c'' : ℕ) : Record :=
  { r with faces := r.faces.set fi ((r.faces.getD fi ([], [], 0)).1, [R], c'') }

/-- **A rotation of a content keeps the runs of the diagram and the facts of the row.** -/
theorem Record.rotWrap_link {r : Record} (F : Record.WrapFacts Cat K r) (hWL : Cat.WordsListed r.program)
    (hOW : Cat.OldWords r.program) {fi : ℕ} (hfi : fi < r.faces.length) {A₁ A₂ : List RItem}
    (hr : Record.faceReading (r.faces.getD fi ([], [], 0)) = A₁ ++ A₂) {c'' n : ℕ}
    (hrot : r.exprs[c'']? = some (.rotate (Record.faceContent r fi) n)) (hlt : Record.faceContent r fi < c'')
    (hn : n = (A₁.flatMap r.itemWord).length) :
    Record.RunLink Cat K r (r.rotWrap fi (A₂ ++ A₁) c'') ∧ Record.WrapFacts Cat K (r.rotWrap fi (A₂ ++ A₁) c'') ∧
      ∃ Y C, Record.RotContent Cat K r (r.rotWrap fi (A₂ ++ A₁) c'') fi Y C := by
  set V := r.rotWrap fi (A₂ ++ A₁) c'' with hV
  set fV : List ℕ × List (List RItem) × ℕ := ((r.faces.getD fi ([], [], 0)).1, [A₂ ++ A₁], c'') with hfV
  obtain ⟨ta, hta, hwa⟩ := F.words fi hfi
  have hperm : (fV.2.1.flatten).Perm ((r.faces.getD fi ([], [], 0)).2.1.flatten) := by
    have h1 : fV.2.1.flatten = A₂ ++ A₁ := by simp [hfV]
    rw [h1]
    refine List.perm_append_comm.trans ?_
    rw [← hr]
    exact faceReading_perm _
  have hnd := faceReading_nodup_of_keyed F.keyed hfi
  rw [hr] at hnd hwa
  obtain ⟨T₁, T₂, hsp, hlc', hw₁, hw₂, hrc⟩ := Record.rotContent_step (Cat := Cat) (s := r) (V := V) (fi := fi)
    (fV := fV) (A₁ := A₁) (A₂ := A₂) hWL hOW F.typed F.covered rfl rfl rfl rfl rfl hfi rfl hr
    (by simp [hfV, faceReading_single]) hperm hrot hlt hta hn hwa hnd (F.cover fi hfi)
  have hgetW : V.faces.getD fi ([], [], 0) = fV := by
    show (r.faces.set fi _).getD fi ([], [], 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfi]; rfl
  have hgetO : ∀ f, f ≠ fi → V.faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
    intro f hf
    show (r.faces.set fi _).getD f ([], [], 0) = _
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (Ne.symm hf)]
  have hfcW : Record.faceContent V fi = c'' := by unfold Record.faceContent; rw [hgetW]
  have hfcO : ∀ f, f ≠ fi → Record.faceContent V f = Record.faceContent r f := fun f hf => by
    unfold Record.faceContent; rw [hgetO f hf]
  have hlen : V.faces.length = r.faces.length := by show (r.faces.set fi _).length = _; rw [List.length_set]
  have hlg : V.exprLegs K = r.exprLegs K := exprLegs_congr rfl rfl
  have hiw : V.itemWord = r.itemWord := Record.itemWord_congr_trees rfl rfl rfl
  refine ⟨Record.RunLink.rot hrc, ⟨F.backward, F.exprsBelow, wellTyped_congr_wlp rfl rfl F.typed, F.covered,
    fun f hf => ?_, ?_, F.crossLt, F.readLt, ?_⟩, ⟨_, _, hrc⟩⟩
  · rw [hlen] at hf
    by_cases hfi' : f = fi
    · subst hfi'
      refine ⟨T₂ ++ T₁, by rw [hfcW, hlg]; exact hlc', ?_⟩
      rw [hgetW, hfV, faceReading_single, hiw]
      show itemsWord r.program (T₂ ++ T₁) = _
      rw [itemsWord_append_cc, hw₁, hw₂, List.flatMap_append]
    · obtain ⟨t, ht, hw⟩ := F.words f hf
      exact ⟨t, by rw [hfcO f hfi', hlg]; exact ht, by rw [hgetO f hfi', hiw]; exact hw⟩
  · have hall : V.allItems.Perm r.allItems := by
      show ((r.faces.set fi fV).flatMap fun f => f.2.1.flatten).Perm (r.faces.flatMap fun f => f.2.1.flatten)
      refine flatMap_set_perm_rs (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) r.faces hfi ?_
      have e : r.faces.getD fi ([], [], 0) = r.faces[fi] := List.getD_eq_getElem _ _ hfi
      rw [← e]; exact hperm
    exact (hall.map _).nodup_iff.mpr F.keyed
  · refine hrc.face_cover F.cover (fun f hf => by rw [hfcO f hf, hlg]) (fun t ht => ?_)
    rw [hfcW, hlg, hlc'] at ht
    cases ht
    show Cat.ports r.program (T₂ ++ T₁) = _
    unfold PlusCatalogue.ports; rw [List.flatMap_append]

end SymPlGH.Paper.Section14Record
