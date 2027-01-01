module

public import SymPlGH.Paper.Section14RecordNormRecState

/-!
# The readings after the normal form (proof of Lemma 14.23, `Trees`)

The normal form of the trees coarsens every entry of every reading: the items of the stretch are coarsened with the
hanging trees, and the run of the contour of the tree of a vertex with that tree (`entry_coarse`). So every entry
keeps its legs, and every face of the record after the normal form is the face of the state that it was
(`faceMatch_normRec`). The stretches of the record after the normal form carry the items that the steps make of the
old ones (`stretchItems_normRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem ICoarse.append {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} {G₁ G₁' G₂ G₂' : List RItem}
    (h₁ : ICoarse steps ws nm ws' nm' G₁ G₁') (h₂ : ICoarse steps ws nm ws' nm' G₂ G₂') :
    ICoarse steps ws nm ws' nm' (G₁ ++ G₂) (G₁' ++ G₂') := by
  unfold ICoarse at *
  rw [List.map_append, List.map_append]
  exact Coarse.append h₁ h₂

theorem ICoarse.nil {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} :
    ICoarse steps ws nm ws' nm' [] [] := Coarse.nil

theorem NormStep.applyAll_flatMap (steps : List NormStep) {α : Type} (f : α → List RItem) :
    ∀ l : List α, NormStep.applyAll steps (l.flatMap f) = l.flatMap fun a => NormStep.applyAll steps (f a)
  | [] => by rw [List.flatMap_nil, NormStep.applyAll_eq_flatMap]; rfl
  | a :: l => by rw [List.flatMap_cons, NormStep.applyAll_append_items, NormStep.applyAll_flatMap steps f l]; rfl

/-- A hanging tree without corner leaves: its items after the steps are the items of its normal form. -/
theorem hang_coarse {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} {t t' : RTree}
    (hc : Coarse steps ws nm ws' nm' t.citems t'.citems) (h : t.citems = t.ritems.map Sum.inl) :
    ICoarse steps ws nm ws' nm' t.ritems (NormStep.applyAll steps t.ritems) ∧
      t'.ritems = NormStep.applyAll steps t.ritems := by
  have e : t'.citems = (NormStep.applyAll steps t.ritems).map Sum.inl := by
    rw [← (Coarse.map_eq hc).1, h, NormStep.applyAll_eq_flatMap]
    simp [List.flatMap_map, liftSteps, List.map_flatMap]
  refine ⟨?_, ?_⟩
  · unfold ICoarse; rw [← h, ← e]; exact hc
  · rw [RTree.ritems_eq, e]; simp [List.filterMap_map, Function.comp_def]

section Faces

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **Every face of the record is a white face of the state.** -/
theorem face_match_of_mem (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) :
    ∀ f ∈ r.faces, ∃ (ds : List Dt) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
      FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R reading ∧ ∀ w ∈ ds, st.C.faceColour w = false := by
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp, hom⟩, ws, hperm, hws⟩ := hd.2.1.2.2.2.2.2.2.2
  intro f hf
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · refine ⟨ds₀, _, _, hom, uinv_face_white hu (L := ds₀) ?_⟩
    rw [hp]; simp [facePieces]
  · obtain ⟨w, hw, hm⟩ := forall₂_mem_left_norm hws f hf
    refine ⟨w.ds, _, _, hm, uinv_face_white hu (L := w.ds) ?_⟩
    exact List.mem_append_left _ (List.mem_map_of_mem (hperm.mem_iff.mp hw))

variable (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
  (hs : StageInv K letters r)

include hd hu hng hs in
/-- **The normal form coarsens every entry of every reading**, and the items it makes are items of the trees of the
normal form. -/
theorem entry_coarse {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {its : List RItem} (hits : its ∈ f.2.1) :
    ICoarse (normRun r).2.2 r.program nm (normRun r).2.1.1 (normNaming (normRun r).2.2 nm) its
        (NormStep.applyAll (normRun r).2.2 its) ∧
      ∀ it ∈ NormStep.applyAll (normRun r).2.2 its, it ∈ (normRun r).1.flatMap RTree.ritems := by
  unfold normRun
  have hL := normList_spec Kt r.trees _ (normReady hd hu hng hs)
  obtain ⟨ds, R, reading, hm, hwhite⟩ := face_match_of_mem hd hu f hf
  obtain ⟨i, t, ht, G, hG, rfl⟩ := entry_split hd hu hs hf hm hwhite its hits
  have htr : t ∈ r.trees := List.mem_append_left _ ht
  obtain ⟨t', ht', hp⟩ := forall₂_mem_left_norm hL.pairs t htr
  obtain ⟨G', hG', hGc⟩ := forall₂_mem_left_norm ((hp.coarse nm).contourRuns) G hG
  obtain ⟨hGe, -⟩ := hGc.eq
  rw [NormStep.applyAll_append_items]
  -- the stretch
  have hSI : ICoarse (normRun r).2.2 r.program nm (normRun r).2.1.1 (normNaming (normRun r).2.2 nm)
      (r.stretchItems i) (NormStep.applyAll (normRun r).2.2 (r.stretchItems i)) ∧
      ∀ it ∈ NormStep.applyAll (normRun r).2.2 (r.stretchItems i), it ∈ (normRun r).1.flatMap RTree.ritems := by
    unfold Record.stretchItems
    rw [NormStep.applyAll_flatMap]
    have hmem : ∀ g ∈ (r.stretches.lookup i).getD [], ∃ s ∈ r.stretches, g ∈ s.2 := fun g hg => by
      obtain ⟨s, hs, -, hx⟩ := mem_lookup_getD_key hg; exact ⟨s, hs, hx⟩
    generalize (r.stretches.lookup i).getD [] = M at hmem
    induction M with
    | nil => exact ⟨ICoarse.nil, by simp⟩
    | cons g M ih =>
      obtain ⟨ih₁, ih₂⟩ := ih fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')
      obtain ⟨s, hs', hg⟩ := hmem g List.mem_cons_self
      obtain ⟨d, hde, hF⟩ := stretch_match hd hs s hs'
      obtain ⟨fT, hfT, -, hmT⟩ := forall₂_mem_right_norm hF g hg
      have hgt := mem_rtrees_of_stretch hs' hg
      obtain ⟨-, -, -, hci⟩ := hang_facts hu hng hs (black_of_stretch hd hu hs hs' hde) hfT hgt hmT
      obtain ⟨g', hg', hpg⟩ := forall₂_mem_left_norm hL.pairs g.2 hgt
      obtain ⟨hc₁, hc₂⟩ := hang_coarse (hpg.coarse nm) hci
      simp only [List.flatMap_cons]
      refine ⟨ICoarse.append hc₁ ih₁, fun it hit => ?_⟩
      rcases List.mem_append.mp hit with hit | hit
      · exact List.mem_flatMap.mpr ⟨g', hg', by rw [hc₂]; exact hit⟩
      · exact ih₂ it hit
  refine ⟨ICoarse.append hSI.1 (hGe ▸ hGc), fun it hit => ?_⟩
  rcases List.mem_append.mp hit with hit | hit
  · exact hSI.2 it hit
  · rw [hGe] at hit
    refine List.mem_flatMap.mpr ⟨t', ht', ?_⟩
    rw [RTree.ritems_eq]
    exact List.mem_filterMap.mpr ⟨_, mem_of_mem_runs hG' hit, rfl⟩

end Faces

end SymPlGH.Paper.Section14Record
