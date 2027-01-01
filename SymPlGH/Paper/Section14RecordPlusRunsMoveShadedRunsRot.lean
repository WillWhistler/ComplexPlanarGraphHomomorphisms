module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStart
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRotTrack

/-!
# The runs of the shaded bigon: the two rotations (Lemma 14.39(d))

On a record `s` with the program and the expressions of the move whose faces across the bigon hold the contents of
the two faces of the scratch record and are tracked (`Record.FaceTrack`), reading first the items past which the
pipeline rotates them (`Record.sbRot₁`, `Record.sbRot₂`, re-rooted), the two rotations of the pipeline are a row of
operations that keep the runs of the diagram (`Record.sbRot_links`): the first face then holds the content of the
pipeline after its rotation and reads the rest of its items before the items rotated past, the second likewise, the
other faces, the trees and the program stay, and the faces stay covered.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem Record.itemOf_congr_trees {s s' : Record} (hv : s'.vertexTrees = s.vertexTrees)
    (hs : s'.stretches = s.stretches) : s'.itemOf = s.itemOf := by
  funext it; unfold Record.itemOf Record.rtrees; rw [hv, hs]

theorem Record.itemWord_congr_trees {s s' : Record} (hp : s'.program = s.program)
    (hv : s'.vertexTrees = s.vertexTrees) (hs : s'.stretches = s.stretches) : s'.itemWord = s.itemWord := by
  funext it; unfold Record.itemWord Record.rtrees; rw [hp, hv, hs]

/-- A face track depends on the face, the program, the expressions and the trees only. -/
theorem Record.FaceTrack.congr {s s' : Record} {fi : ℕ} {A : List RItem} {ta : List Item}
    (h : Record.FaceTrack K s fi A ta) (hp : s'.program = s.program) (he : s'.exprs = s.exprs)
    (hv : s'.vertexTrees = s.vertexTrees) (hs : s'.stretches = s.stretches)
    (hl : s'.faces.length = s.faces.length) (hf : s'.faces.getD fi ([], [], 0) = s.faces.getD fi ([], [], 0)) :
    Record.FaceTrack K s' fi A ta where
  fi_lt := hl ▸ h.fi_lt
  reading := by rw [hf]; exact h.reading
  legs := by
    have e : Record.faceContent s' fi = Record.faceContent s fi := by unfold Record.faceContent; rw [hf]
    rw [e, exprLegs_congr hp he]; exact h.legs
  words := by rw [hp, Record.itemWord_congr_trees hp hv hs]; exact h.words
  keyed := h.keyed

/-- **Two rows of operations, the second from the end of the first, make a row.** -/
theorem links_append {α : Type} {R : α → α → Prop} :
    ∀ {s : α} {rs₁ rs₂ : List α}, List.IsChain R (s :: rs₁) → List.IsChain R (rs₁.getLastD s :: rs₂) →
      List.IsChain R (s :: (rs₁ ++ rs₂)) ∧ (rs₁ ++ rs₂).getLastD s = rs₂.getLastD (rs₁.getLastD s)
  | _, [], _, _, h₂ => ⟨h₂, rfl⟩
  | s, a :: t, rs₂, h₁, h₂ => by
    obtain ⟨hsa, ht⟩ := List.isChain_cons_cons.mp h₁
    rw [List.getLastD_cons] at h₂
    obtain ⟨hc, hl⟩ := links_append ht h₂
    refine ⟨List.isChain_cons_cons.mpr ⟨hsa, hc⟩, ?_⟩
    rw [List.cons_append, List.getLastD_cons, hl, List.getLastD_cons]

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The two rotations of the pipeline keep the runs of the diagram.** -/
theorem Record.sbRot_links (Q : Record → Prop)
    (hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) {s : Record}
    (hp : s.program = (r.sbF d ops).program) (he : s.exprs = (r.sbF d ops).exprs) (hT : s.WellTyped K)
    (hcov : Record.Covered Cat K s) (hio : ∀ it ∈ r.allItems, s.itemOf (relabel r.sbKeyBound (r.sbRrKeys d) it) =
      r.itemOf it)
    (hc₁ : Record.faceContent s (r.sbI₁ d) = (r.sbF₁ d).2.2) (hc₂ : Record.faceContent s (r.sbI₂ d) = (r.sbF₂ d).2.2)
    {ta₁ ta₂ : List Item}
    (ht₁ : Record.FaceTrack K s (r.sbI₁ d) ((r.sbRot₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
      (r.sbY₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₁)
    (ht₂ : Record.FaceTrack K s (r.sbI₂ d) ((r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
      ((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))) ta₂)
    (hfc : FaceCover Cat K s) (hQs : Q s) :
    ∃ (rs : List Record) (ta₁' ta₂' : List Item), List.IsChain (Record.RunLink Cat K) (s :: rs) ∧
      FaceCover Cat K (rs.getLastD s) ∧
      Record.FaceTrack K (rs.getLastD s) (r.sbI₁ d) ((r.sbY₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        (r.sbRot₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₁' ∧
      Record.FaceTrack K (rs.getLastD s) (r.sbI₂ d) (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++
        (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₂' ∧
      Record.faceContent (rs.getLastD s) (r.sbI₁ d) = (r.sbPr₂ d ops).contentOf 0 ∧
      Record.faceContent (rs.getLastD s) (r.sbI₂ d) = (r.sbPr₂ d ops).contentOf 1 ∧
      (rs.getLastD s).program = s.program ∧ (rs.getLastD s).exprs = s.exprs ∧
      (rs.getLastD s).vertexTrees = s.vertexTrees ∧ (rs.getLastD s).stretches = s.stretches ∧
      (rs.getLastD s).faces.length = s.faces.length ∧
      (∀ f, f ≠ r.sbI₁ d → f ≠ r.sbI₂ d → (rs.getLastD s).faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0)) ∧
      Q (rs.getLastD s) ∧ ta₁'.Perm ta₁ ∧ ta₂'.Perm ta₂ ∧
      ∀ f, ((rs.getLastD s).faces.getD f ([], [], 0)).1 = (s.faces.getD f ([], [], 0)).1 := by
  obtain ⟨hn₀, hF₀, -, hfl₀, hn₁, hF₁₁, hfl₁, hc₁₁, -, -, -, -, hc₂₀, -, -, -, -, -, -, -, -, E₁, E₂, -, -⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  have hne : r.sbI₁ d ≠ r.sbI₂ d := hFS.ne
  have hm₁ := sbF₁_mem hFS
  have hm₂ := sbF₂_mem hFS
  have hall₁ : ∀ x ∈ r.sbRot₁ d, x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, hm₁, rot_mem_flatten _ _ _ (.inl hx)⟩
  have hall₂ : ∀ x ∈ r.sbRot₂ d, x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, hm₂, rot_mem_flatten _ _ _ (.inl hx)⟩
  have hlenR : r.program.length ≤ (r.sbScratch d).program.length := by
    obtain ⟨m, hm⟩ := (Record.sb_extends hI d).program
    show r.program.length ≤ (r.sb d).program.length
    rw [hm, List.length_append]; omega
  have hnode : ∀ x ∈ r.allItems, (rl x).node < (r.sbScratch d).program.length := by
    intro x hx
    have := Record.item_node_lt hI hx
    have e : (rl x).node = x.node := by rw [hrl]; unfold relabel; split <;> rfl
    rw [e]; omega
  -- the first rotation
  have hmap₁ : ((r.sbRot₁ d).map rl).map s.itemOf = (r.sbRot₁ d).map r.itemOf := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => hio x (hall₁ x hx)
  obtain ⟨rs₁, ta₁', hch₁, hfc₁, htr₁, hcon₁, hp₁, he₁, hv₁, hs₁, hl₁, ho₁, hQ₁, hpe₁, hd₁⟩ :=
    Record.rotItems_linksQ (Cat := Cat) (K := K) ops Q hQ (R := r.sbF d ops) (fi := r.sbI₁ d) (fiP := 0) (hWL _) (hOW _)
      ((r.sbRot₁ d).map rl) (pr := r.sbScratch d) (s := s) (B := (r.sbY₁ d).map rl) hn₀ hF₀ (by omega)
      (by rw [hmap₁]; exact E₁) hp he hT hcov (by rw [hc₁]; rfl)
      (fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hnode x (hall₁ x hx)) ht₁ hfc hQs
  rw [hmap₁] at hcon₁
  set s₁ := rs₁.getLastD s with hs₁def
  -- the second face is untouched by the first rotation
  have ht₂' : Record.FaceTrack K s₁ (r.sbI₂ d) ((r.sbRot₂ d).map rl ++ ((r.sbRest₂ d).map rl ++
      (r.sbZ₂ d).map rl)) ta₂ := ht₂.congr hp₁ he₁ hv₁ hs₁ hl₁ (ho₁ _ hne.symm)
  have hio₁ : ∀ it ∈ r.allItems, s₁.itemOf (rl it) = r.itemOf it := fun it hit => by
    rw [Record.itemOf_congr_trees hv₁ hs₁]; exact hio it hit
  have hmap₂ : ((r.sbRot₂ d).map rl).map s₁.itemOf = (r.sbRot₂ d).map r.itemOf := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => hio₁ x (hall₂ x hx)
  have hc₂' : Record.faceContent s₁ (r.sbI₂ d) = (r.sbPr₁ d ops).contentOf 1 := by
    have e : Record.faceContent s₁ (r.sbI₂ d) = Record.faceContent s (r.sbI₂ d) := by
      unfold Record.faceContent; rw [ho₁ _ hne.symm]
    rw [e, hc₂, hc₁₁]
  have hT₁ : s₁.WellTyped K := wellTyped_congr_wlp hp₁ he₁ hT
  have hcov₁ : Record.Covered Cat K s₁ := by unfold Record.Covered; rw [hp₁, he₁]; exact hcov
  have hle₁ : (r.sbScratch d).program.length ≤ (r.sbPr₁ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀).ext.programLength_le
  obtain ⟨rs₂, ta₂', hch₂, hfc₂, htr₂, hcon₂, hp₂, he₂, hv₂, hs₂, hl₂, ho₂, hQ₂, hpe₂, hd₂⟩ :=
    Record.rotItems_linksQ (Cat := Cat) (K := K) ops Q hQ (R := r.sbF d ops) (fi := r.sbI₂ d) (fiP := 1) (hWL _) (hOW _)
      ((r.sbRot₂ d).map rl) (pr := r.sbPr₁ d ops) (s := s₁) (B := (r.sbRest₂ d).map rl ++ (r.sbZ₂ d).map rl)
      hn₁ hF₁₁ (by omega) (by rw [hmap₂]; exact E₂) (hp₁.trans hp) (he₁.trans he) hT₁ hcov₁ hc₂'
      (fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact lt_of_lt_of_le (hnode x (hall₂ x hx)) hle₁) ht₂' hfc₁ hQ₁
  rw [hmap₂] at hcon₂
  obtain ⟨hchain, hlast⟩ := links_append hch₁ hch₂
  refine ⟨rs₁ ++ rs₂, ta₁', ta₂', hchain, by rw [hlast]; exact hfc₂, ?_, by rw [hlast]; exact htr₂, ?_, ?_,
    by rw [hlast, hp₂, hp₁], by rw [hlast, he₂, he₁], by rw [hlast, hv₂, hv₁], by rw [hlast, hs₂, hs₁],
    by rw [hlast, hl₂, hl₁], fun f h₁ h₂ => by rw [hlast, ho₂ f h₂, ho₁ f h₁], by rw [hlast]; exact hQ₂, hpe₁,
    hpe₂, fun f => by rw [hlast, hd₂ f, hd₁ f]⟩
  · rw [hlast]
    exact htr₁.congr hp₂ he₂ hv₂ hs₂ hl₂ (ho₂ _ hne)
  · rw [hlast]
    have e : Record.faceContent (rs₂.getLastD s₁) (r.sbI₁ d) = Record.faceContent s₁ (r.sbI₁ d) := by
      unfold Record.faceContent; rw [ho₂ _ hne]
    rw [e, hcon₁, hc₂₀]; rfl
  · rw [hlast, hcon₂]; rfl

end Rot

end SymPlGH.Paper.Section14Record
