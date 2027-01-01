module

public import SymPlGH.Paper.Section14RecordMoveWBClearEmptyPass

/-!
# A face listed from another dart, its items read first empty (proof of Theorem 14.10, `Clearing`)

When the darts of the face `fi` before its `j`-th dart carry no items, listing it from its `j`-th dart keeps its
reading, so the content and its form are kept (`Record.relistKeep`): the record keeps the invariants between the
stages and the sound forms (`relistKeep_stageInv`) and describes the same state (`relistKeep_denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The face `fi` listed from its `j`-th dart, its content kept.** -/
def Record.relistKeep (r : Record) (fi j : ℕ) : Record :=
  { r with faces := r.faces.set fi (r.relistFace fi j (r.faceGet fi).2.2) }

section Keep

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi j : ℕ}

theorem relistKeep_reading (hj : j ≤ (r.faceGet fi).2.1.length) (hA : r.relistFront fi j = []) :
    Record.faceReading (r.relistFace fi j (r.faceGet fi).2.2) = Record.faceReading (r.faceGet fi) := by
  rw [relist_reading' hj, relist_reading hj, hA, List.append_nil, List.nil_append]

theorem mem_relistKeep_faces {f : List ℕ × List (List RItem) × ℕ} (h : f ∈ (r.relistKeep fi j).faces) :
    f = r.relistFace fi j (r.faceGet fi).2.2 ∨ ∃ i, ∃ hi : i < r.faces.length, i ≠ fi ∧ r.faces[i] = f := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  simp only [Record.relistKeep] at hi e
  rw [List.getElem_set] at e
  split at e
  · exact Or.inl e.symm
  · rename_i hne
    exact Or.inr ⟨i, by simpa using hi, Ne.symm hne, e⟩

/-- **The record with the face relisted, its content kept, keeps the invariants and the forms.** -/
theorem relistKeep_stageInv (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hfi : fi < r.faces.length)
    (hj : j ≤ (r.faceGet fi).2.1.length) (hA : r.relistFront fi j = []) :
    StageInv K letters (r.relistKeep fi j) ∧ (r.relistKeep fi j).FormsSound K Kt := by
  have hmem := faceGet_mem hfi
  have hrd := relistKeep_reading hj hA
  have hcases : ∀ f ∈ (r.relistKeep fi j).faces, ∃ g ∈ r.faces, f.2.2 = g.2.2 ∧
      Record.faceReading f = Record.faceReading g ∧ f.1.Perm g.1 ∧ f.2.1.Perm g.2.1 ∧
      (∀ a ∈ f.1.zip f.2.1, a ∈ g.1.zip g.2.1) := by
    intro f hf
    rcases mem_relistKeep_faces hf with rfl | ⟨i, hi, -, rfl⟩
    · refine ⟨_, hmem, rfl, hrd, List.rotate_perm _ _, List.rotate_perm _ _, fun a ha => ?_⟩
      simp only [Record.relistFace] at ha
      rwa [zip_rotate (by rw [hS.facesNodup.2.2 _ hmem]), List.mem_rotate] at ha
    · exact ⟨_, List.getElem_mem hi, rfl, rfl, List.Perm.refl _, List.Perm.refl _, fun a ha => ha⟩
  have hcont : ((r.relistKeep fi j).faces.map fun f => f.2.2) = r.faces.map fun f => f.2.2 := by
    simp only [Record.relistKeep, List.map_set]
    rw [faceGet_eq hfi]
    simp only [Record.relistFace]
    rw [show r.faces[fi].2.2 = (r.faces.map fun f => f.2.2)[fi]'(by simpa using hfi) by simp,
      List.set_getElem_self]
  have hall : (r.relistKeep fi j).allItems.Perm r.allItems := by
    unfold Record.allItems
    simp only [Record.relistKeep]
    refine perm_set_of_perm _ _ hfi _ ?_
    rw [← faceGet_eq hfi]
    exact (List.rotate_perm _ _).flatten
  have hfst : ((r.relistKeep fi j).faces.flatMap Prod.fst).Perm (r.faces.flatMap Prod.fst) := by
    simp only [Record.relistKeep]
    refine perm_set_of_perm _ _ hfi _ ?_
    rw [← faceGet_eq hfi]; exact List.rotate_perm _ _
  obtain ⟨n1, n2, n3⟩ := hS.facesNodup
  have hb : (r.relistKeep fi j).below = r.below := below_eq_of_exprs_wb rfl
  refine ⟨{ hS with
    keyed := ⟨(hall.map _).nodup_iff.mpr hS.keyed.1, fun i hi => hS.keyed.2 i (hall.subset hi)⟩
    contentsFree := ⟨by rw [hcont]; exact hS.contentsFree.1, fun f hf => by
      obtain ⟨g, hg, h1, -⟩ := hcases f hf; rw [h1]; exact hS.contentsFree.2 g hg⟩
    contentItems := fun f hf => by
      obtain ⟨g, hg, h1, h2, -⟩ := hcases f hf
      obtain ⟨its, hl, hF'⟩ := hS.contentItems g hg
      exact ⟨its, by rw [h1]; exact hl, by rw [h2]; exact hF'⟩
    facesNodup := ⟨hfst.nodup_iff.mpr n1, fun f hf i hi => by
      obtain ⟨g, hg, -, -, h3, -⟩ := hcases f hf; exact n2 g hg i (h3.subset hi), fun f hf => by
      obtain ⟨g, hg, -, -, h3, h4, -⟩ := hcases f hf; rw [h3.length_eq, h4.length_eq]; exact n3 g hg⟩
    mapsFree := fun fm hfm => ⟨(hS.mapsFree fm hfm).1, (hS.mapsFree fm hfm).2.1, fun f hf => by
      obtain ⟨g, hg, h1, -⟩ := hcases f hf; rw [h1]; exact (hS.mapsFree fm hfm).2.2 g hg⟩
    entriesStart := fun f hf a ha => by
      obtain ⟨g, hg, -, -, -, -, h5⟩ := hcases f hf; exact hS.entriesStart g hg a (h5 a ha)
    itemsOfTrees := fun it hit => hS.itemsOfTrees it (hall.subset hit)
    contentLetters := fun f hf => by
      obtain ⟨g, hg, h1, h2, -⟩ := hcases f hf; rw [h1, h2]; exact hS.contentLetters g hg
    belowSep := by
      unfold Record.BelowSep
      rw [hb, hcont]
      exact ⟨hS.belowSep.1, hS.belowSep.2.1, fun f hf fm hfm hne => by
        obtain ⟨g, hg, h1, -⟩ := hcases f hf; rw [h1] at hne ⊢; exact hS.belowSep.2.2 g hg fm hfm hne⟩
    contentWord := fun f hf => by
      obtain ⟨g, hg, h1, h2, -⟩ := hcases f hf; rw [h1, h2]; exact hS.contentWord g hg }, ?_⟩
  obtain ⟨h1, h2⟩ := (formsSound_iff K Kt r).mp hF
  refine ⟨h1, fun f hf => ?_⟩
  obtain ⟨g, hg, e1, -⟩ := hcases f hf
  rw [e1]; exact h2 g hg

/-- **The record with the face relisted, its content kept, describes the same state.** -/
theorem relistKeep_denotesE {Kt' : OpenKit} {Dt : Type} [Fintype Dt] [DecidableEq Dt] (hS : StageInv K letters r)
    (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length) (hA : r.relistFront fi j = [])
    {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hD : DenotesE Kt' K r nm e st) : DenotesE Kt' K (r.relistKeep fi j) nm e st := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, hv, hfr, ⟨outer, inner, hfaces, ho, ws, hwp, hwf⟩⟩, hlet, hro, hlg, hcor⟩ := hD
  have hmem := faceGet_mem hfi
  obtain ⟨-, hin, hlen⟩ := hS.facesNodup
  have hkeep : ∀ {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ}
      {rd : List SymPlGH.Decision.Even.Open.Item}, FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R rd →
      FaceMatch K (r.relistKeep fi j) nm e st.frame.dc.entry st.ltr f ds R rd :=
    fun h => FaceMatch.of_content h rfl rfl
  have hnew : ∀ {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item},
      FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faceGet fi) ds R rd →
      FaceMatch K (r.relistKeep fi j) nm e st.frame.dc.entry st.ltr (r.relistFace fi j (r.faceGet fi).2.2) ds R rd := by
    intro ds R rd h
    refine FaceMatch.rotate_valid h j (by rw [← hlen _ hmem]; exact hj) (hlen _ hmem) (hin _ hmem) rfl rfl
      (fun _ _ => rfl) fun l _ => ?_
    rw [show ((r.faceGet fi).2.1.drop j).reverse.flatten = r.relistFront fi j from rfl, hA]
    simp [readingLegs, contentMap, Record.relistFace]
    rfl
  refine ⟨hdim, ⟨hL, hR, hSh, hC, hN, hv, hfr, ?_⟩, hlet, hro, hlg, hcor⟩
  rcases Nat.eq_zero_or_pos fi with h0 | hpos
  · subst h0
    have hget : r.faceGet 0 = outer := by rw [faceGet_eq hfi]; simp [hfaces]
    obtain ⟨ds₀, hp, hfo⟩ := ho
    refine ⟨r.relistFace 0 j (r.faceGet 0).2.2, inner, by simp only [Record.relistKeep, hfaces]; rfl,
      ⟨ds₀, hp, hnew (by rw [hget]; exact hfo)⟩, ws, hwp, ?_⟩
    exact forall₂_imp_mem_wb hwf fun x _ _ h => hkeep h
  · obtain ⟨i, rfl⟩ : ∃ i, fi = i + 1 := ⟨fi - 1, by omega⟩
    have hget : inner[i]? = some (r.faceGet (i + 1)) := by
      rw [faceGet_eq hfi]; simp [hfaces]
    obtain ⟨ds₀, hp, hfo⟩ := ho
    refine ⟨outer, inner.set i (r.relistFace (i + 1) j (r.faceGet (i + 1)).2.2),
      by simp only [Record.relistKeep, hfaces]; rfl, ⟨ds₀, hp, hkeep hfo⟩, ws, hwp, ?_⟩
    exact forall₂_set_wb i hwf (fun x _ _ h => hkeep h) (fun _ h => hnew h) hget

end Keep

end SymPlGH.Paper.Section14Record
