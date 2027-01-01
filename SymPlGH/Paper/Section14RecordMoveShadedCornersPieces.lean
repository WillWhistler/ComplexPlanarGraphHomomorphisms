module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreItems

/-!
# The entries away from the bigon as runs of the trees before the normal forms (proof of Lemma 14.23)

An entry of a face other than the two across the bigon, re-keyed for the move, is the stretch on the edge of its
dart, tree by tree, then a run of a tree between two of its corners: of the tree of `x` or `y` with the graft before
its normal form, or of another vertex tree (`SbCorners.entry_runs`): a concatenation of runs of the contour of the
trees before the normal forms, laid out with a corner leaf after each tree, whichever face across the bigon is the
outer face. So are the entries of the merged face before the normal forms (`SbCorners.merged_pieces`,
`SbAt.merged_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

/-- A run without corners is the only run of its contour. -/
theorem contourRuns_map_inl : ∀ l : List RItem, contourRuns (l.map Sum.inl : List (RItem ⊕ ℕ)) = [l]
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, contourRuns, contourRuns_map_inl l]

theorem map_fix {α : Type} {f : α → α} {l : List α} (h : ∀ a ∈ l, f a = a) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id l)

namespace Record

variable {r : Record} {d : ℕ}

/-- **A run of a tree before the normal forms is a run of their contour**, laid out with a corner leaf after each
tree. -/
theorem sb_runs_pre {t : RTree} (ht : t ∈ r.sbPreTrees d) {g : List RItem} (hg : g ∈ contourRuns t.citems) :
    g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
  show g ∈ contourRuns ((sepTrees (r.sbPreTrees d)).flatMap RTree.citems)
  rw [runs_sep]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hg⟩)

/-- The empty run is a run of the contour of the trees before the normal forms. -/
theorem sb_nil_runs_pre : ([] : List RItem) ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
  show [] ∈ contourRuns ((sepTrees (r.sbPreTrees d)).flatMap RTree.citems)
  rw [runs_sep]
  exact List.mem_append_right _ List.mem_cons_self

/-- A vertex tree other than those of `x` and `y` is a tree before the normal forms. -/
theorem sb_vertex_mem_pre {i : ℕ} (hi : i < r.vertexTrees.length) (hx : i ≠ (r.sbParts d).ix)
    (hy : i ≠ (r.sbParts d).iy) : (r.vertexTrees[i]).2 ∈ r.sbPreTrees d := by
  unfold sbPreTrees sbTreesWith
  refine List.mem_append_left _ (List.mem_map.mpr ⟨((r.vertexTrees.set (r.sbParts d).ix
    ((r.sbParts d).vx.1.1, r.sbTx d)).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, r.sbTy d))[i]'(by simpa using hi),
    List.getElem_mem _, ?_⟩)
  rw [List.getElem_set_ne (Ne.symm hy), List.getElem_set_ne (Ne.symm hx)]

/-- A hanging tree on a kept edge is a tree before the normal forms. -/
theorem sb_stretch_mem_pre {k : ℕ} (hk : ubKeep r.graph d k = true) {t : Bool × RTree}
    (ht : t ∈ (r.stretches.lookup k).getD []) : t.2 ∈ r.sbPreTrees d := by
  cases hl : r.stretches.lookup k with
  | none => rw [hl] at ht; simp at ht
  | some l =>
    rw [hl] at ht
    unfold sbPreTrees sbTreesWith
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(k, l), ?_, List.mem_map_of_mem ht⟩)
    exact List.mem_filter.mpr ⟨mem_of_lookup' hl, by simpa using hk⟩

end Record

section Pieces

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D}

/-- **The hanging trees on a kept edge, re-keyed, are runs of the trees before the normal forms**, tree by tree: they
have no corner leaves. -/
theorem Record.sb_stretch_pieces (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {d : ℕ} (hS : SBShape r d) {k : ℕ} (hk : ubKeep r.graph d k = true) :
    ∃ ps : List (List RItem), (r.stretchItems k).map (r.sbRR d) = ps.flatten ∧
      ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
  have hfree : ∀ g ∈ (r.stretches.lookup k).getD [], g.2.corners = 0 := by
    intro g hg
    cases hl : r.stretches.lookup k with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      have hlt : k < r.graph.count := hI.stretchesKeyed.2 _ (mem_of_lookup' hl)
      set y := e.symm ⟨k, hlt⟩ with hy
      have hey : (e y).val = k := by simp [hy]
      rw [← hey] at hg
      obtain ⟨-, ⟨-, -, -, -, -, -, hFr, -⟩, -⟩ := hd
      obtain ⟨f', hf', hR'⟩ := exists_forall₂_left_of_mem (hFr y) g hg
      have h0 := (hu.fringe_ok y f' hf').1
      rw [RTree.corners_eq_length, ← RTree.leaves_toCTree r.program nm, ← hR'.2.1.leaves, h0]
      rfl
  refine ⟨((r.stretches.lookup k).getD []).map (fun t => t.2.ritems), ?_, fun g hg => ?_⟩
  · rw [map_fix fun it hit => (sb_stretch_alone hI d hS hk it hit).2]
    unfold Record.stretchItems; rfl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    have hc : t.2.citems = t.2.ritems.map Sum.inl :=
      RTree.citems_of_cornerless (RTree.cornerNames_nil_of_corners (hfree t ht))
    refine Record.sb_runs_pre (Record.sb_stretch_mem_pre hk ht) ?_
    rw [hc, contourRuns_map_inl]
    exact List.mem_singleton_self _

/-- **An entry of a face across no edge of the bigon, re-keyed, is a concatenation of runs of the trees before the
normal forms**: the hanging trees of the stretch on the edge of its dart, then a run of a tree between two of its
corners. -/
theorem SbCorners.entry_runs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D} (C : SbCorners K r nm e st c e₀ pl)
    (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {fds : List D} {R : List ℕ → ℂ}
    {reading : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R reading)
    (hwhite : ∀ w ∈ fds, st.C.faceColour w = false) {k : ℕ} (hk : k < f.2.1.length)
    (hQ : f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbQ d)
    (hP : f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbP d)
    (havoid : ∀ a ∈ f.2.1[k], r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧ r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d)) :
    ∃ pieces : List (List RItem), (f.2.1[k]).map (r.sbRR d) = pieces.flatten ∧
      ∀ g ∈ pieces, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
  have hlen := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  obtain ⟨u, A, B, hu', -, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm hwhite k hk (by omega)
  set y := st.S.right ((dartsOf e f.1)[k]'(by omega)) with hy
  have hw : (e y).val = r.graph.R (f.1[k]'(by omega)) := by
    rw [hy, hd.2.1.2.1]
    congr 1
    have h1 := List.getElem_of_eq hval (i := k) (by simp; omega)
    simpa using h1
  have hkeep := sb_keep_R hI d hFS hdc hFd hRR hf (List.getElem_mem _) hQ hP
  rw [← hw] at hkeep
  have hS' := sb_stretch_alone hI d hS hkeep
  -- the hanging trees have no corner leaf
  have hfree : ∀ g ∈ (r.stretches.lookup (e y).val).getD [], g.2.corners = 0 := by
    intro g hg
    obtain ⟨-, ⟨-, -, -, -, -, -, hFr, -⟩, -⟩ := hd
    obtain ⟨f', hf', hR'⟩ := exists_forall₂_left_of_mem (hFr y) g hg
    have h0 := (hu.fringe_ok y f' hf').1
    rw [RTree.corners_eq_length, ← RTree.leaves_toCTree r.program nm, ← hR'.2.1.leaves, h0]
    rfl
  set L := (r.stretches.lookup (e y).val).getD [] with hL
  have hst : r.stretchItems (e y).val = (L.map fun t => t.2.ritems).flatten := by
    unfold Record.stretchItems; rfl
  have hSrr : (r.stretchItems (e y).val).map (r.sbRR d) = r.stretchItems (e y).val :=
    map_fix fun it hit => (hS' it hit).2
  -- the run of the tree
  have hGrun : G.map (r.sbRR d) ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
    by_cases hG0 : G = []
    · rw [hG0]; exact sb_nil_runs_pre
    have hav : ∀ a ∈ G, r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧ r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d) :=
      fun a ha => havoid a (by rw [hent]; exact List.mem_append_right _ ha)
    obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htr
    by_cases hix : i = (r.sbParts d).ix
    · obtain ⟨S₁, Le, Re, CA, c₁, heq, -, hparts, -, hLE⟩ := C.x_graft_parts hd hu hI hs he₀ hS
      have htrX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 = tr := by
        subst hix; rw [List.getD_eq_getElem _ _ hi, hti]
      rw [← htrX] at hDl
      have hcn := vertex_cornerNames_nodup hd hu (w := r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (by subst hix; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      obtain ⟨c₁', c₂', hD⟩ := sb_x_old_run hI d hS hDl hcn hparts hLE hG0 fun a ha =>
        ⟨fun hm => (hav a ha).1 (by rw [heq]; simp [hm]), fun hm => (hav a ha).1 (by rw [heq]; simp [hm])⟩
      exact sb_runs_pre (sbTx_mem_pre hS) hD.mem_runs
    · by_cases hiy : i = (r.sbParts d).iy
      · obtain ⟨S₂, Le, Re, CA, c₁, heq, -, hparts, -, hLE⟩ := C.y_graft_parts hd hu hI hs he₀ hS
        have htrY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 = tr := by
          subst hiy; rw [List.getD_eq_getElem _ _ hi, hti]
        rw [← htrY] at hDl
        have hcn := vertex_cornerNames_nodup hd hu (w := r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
          (by subst hiy; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        obtain ⟨c₁', c₂', hD⟩ := sb_y_old_run hI d hS hDl hcn hparts hLE hG0 fun a ha =>
          ⟨fun hm => (hav a ha).2 (by rw [heq]; simp [hm]), fun hm => (hav a ha).2 (by rw [heq]; simp [hm])⟩
        exact sb_runs_pre (sbTy_mem_pre hS) hD.mem_runs
      · have hGi : ∀ a ∈ G, a ∈ tr.ritems := mem_ritems_of_delim hDl
        have hGrr : G.map (r.sbRR d) = G := map_fix fun a ha => by
          have hat : a ∈ (r.vertexTrees[i]).2.ritems := by rw [hti]; exact hGi a ha
          exact (sb_vertex_alone hI d hS hi hix hiy a hat).2
        rw [hGrr]
        have hmem := Record.sb_vertex_mem_pre hi hix hiy
        rw [hti] at hmem
        exact sb_runs_pre hmem hDl.mem_runs
  refine ⟨L.map (fun t => t.2.ritems) ++ [G.map (r.sbRR d)], ?_, fun g hg => ?_⟩
  · rw [hent, List.map_append, hSrr, hst, List.flatten_append, List.flatten_singleton]
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
      have hc : t.2.citems = t.2.ritems.map Sum.inl :=
        RTree.citems_of_cornerless (RTree.cornerNames_nil_of_corners (hfree t ht))
      refine sb_runs_pre (sb_stretch_mem_pre hkeep ht) ?_
      rw [hc, contourRuns_map_inl]
      exact List.mem_singleton_self _
    · rw [List.mem_singleton.mp hg]; exact hGrun

/-- **The entries of the merged face before the normal forms, re-keyed, are concatenations of runs of the trees
before the normal forms**: the two new entries are a kept stretch, tree by tree, then a run of the tree of `x` or `y`
with its graft; the others are entries of the two faces across the bigon away from `Q_y` and `P_x`. -/
theorem SbCorners.merged_pieces (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    ∀ l ∈ (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast),
      ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
        ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
  have h₁ : r.sbF₁ d ∈ r.faces := by
    unfold Record.sbF₁; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]; exact List.getElem_mem _
  have h₂ : r.sbF₂ d ∈ r.faces := by
    unfold Record.sbF₂; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]; exact List.getElem_mem _
  have hPn : r.graph.sbP d ∉ (r.sbF₁ d).1 := fun hm =>
    hFS.ne (sb_face_idx_unique hI.facesNodup.1 ([], [], 0) hFS.i₁_lt hFS.i₂_lt hm hFS.p_mem)
  have hQn : r.graph.sbQ d ∉ (r.sbF₂ d).1 := fun hm =>
    hFS.ne (sb_face_idx_unique hI.facesNodup.1 ([], [], 0) hFS.i₁_lt hFS.i₂_lt hFS.q_mem hm)
  -- the items at distinct places, re-keyed, are distinct
  have hn := sb_rr_nodup hI hS hFS hdc hFd hRR
  rw [List.map_append, List.map_append] at hn
  have hB : ((sbB r d).map (RItem.keySide ∘ r.sbRR d)).Nodup := by
    rw [← List.map_map]; exact (List.nodup_append.mp hn).2.1
  unfold sbB at hB
  simp only [List.flatten_append, List.flatten_cons] at hB
  set E₁ := r.sbE₁' d
  set E₂ := r.sbE₂' d
  set M₁ := ((r.sbG₁ d).2.1.drop 1).dropLast
  set M₂ := ((r.sbG₂ d).2.1.drop 1).dropLast
  have notin : ∀ {a : RItem} {E : List RItem}, (∀ b ∈ E, (RItem.keySide ∘ r.sbRR d) a ≠ (RItem.keySide ∘ r.sbRR d) b) →
      r.sbRR d a ∉ E.map (r.sbRR d) := fun h hm => by
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact h b hb (by simp [Function.comp_def, e])
  have av₁ : ∀ l ∈ M₁, ∀ a ∈ l, r.sbRR d a ∉ E₁.map (r.sbRR d) ∧ r.sbRR d a ∉ E₂.map (r.sbRR d) := by
    intro l hl a ha
    have haM : a ∈ M₁.flatten := List.mem_flatten.mpr ⟨l, hl, ha⟩
    refine ⟨notin fun b hb => ?_, notin fun b hb => ?_⟩
    · have := map_nodup_apart (A := E₁) (B := M₁.flatten ++ (E₂ ++ M₂.flatten)) (by simpa [List.append_assoc] using hB) hb
        (List.mem_append_left _ haM)
      exact fun e => this e.symm
    · exact map_nodup_apart (A := E₁ ++ M₁.flatten) (B := E₂ ++ M₂.flatten) (by simpa [List.append_assoc] using hB)
        (List.mem_append_right _ haM) (List.mem_append_left _ hb)
  have av₂ : ∀ l ∈ M₂, ∀ a ∈ l, r.sbRR d a ∉ E₁.map (r.sbRR d) ∧ r.sbRR d a ∉ E₂.map (r.sbRR d) := by
    intro l hl a ha
    have haM : a ∈ M₂.flatten := List.mem_flatten.mpr ⟨l, hl, ha⟩
    refine ⟨notin fun b hb => ?_, notin fun b hb => ?_⟩
    · have := map_nodup_apart (A := E₁) (B := M₁.flatten ++ (E₂ ++ M₂.flatten)) (by simpa [List.append_assoc] using hB) hb
        (List.mem_append_right _ (List.mem_append_right _ haM))
      exact fun e => this e.symm
    · have := map_nodup_apart (A := E₁ ++ M₁.flatten ++ E₂) (B := M₂.flatten)
        (by simpa [List.append_assoc] using hB) (List.mem_append_right _ hb) haM
      exact fun e => this e.symm
  -- an entry of a face across the bigon
  have mid : ∀ {f : List ℕ × List (List RItem) × ℕ} {X₀ : ℕ}, f ∈ r.faces → X₀ ∈ f.1 →
      (∃ (fds : List D) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
        FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R reading ∧ ∀ w ∈ fds, st.C.faceColour w = false) →
      (∀ w ∈ f.1, w ≠ X₀ → w ≠ r.graph.sbQ d ∧ w ≠ r.graph.sbP d) →
      ∀ l ∈ ((f.2.1.rotate (f.1.idxOf X₀ + 1)).drop 1).dropLast,
        (∀ a ∈ l, r.sbRR d a ∉ E₁.map (r.sbRR d) ∧ r.sbRR d a ∉ E₂.map (r.sbRR d)) →
        ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
          ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
    intro f X₀ hf hX ⟨fds, R, reading, hm, hwhite⟩ hne l hl hav
    have hlen := hI.facesNodup.2.2 f hf
    have hq : f.1.idxOf X₀ < f.2.1.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hX
    obtain ⟨k, hk, hkq, rfl⟩ := rotate_middle_index f.2.1 _ hq hl
    have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
    have hX' : f.1[k]'(by omega) ≠ X₀ := fun e' => by
      have hq' : f.1.idxOf X₀ < f.1.length := List.idxOf_lt_length_of_mem hX
      have e2 : f.1[f.1.idxOf X₀] = X₀ := List.getElem_idxOf hq'
      exact hkq ((List.Nodup.getElem_inj_iff hndf).mp (e'.trans e2.symm))
    obtain ⟨hQ, hP⟩ := hne _ (List.getElem_mem _) hX'
    exact C.entry_runs hd hu hI hs he₀ hS hFS hdc hFd hRR hf hm hwhite hk hQ hP hav
  intro l hl
  simp only [List.mem_append, List.mem_cons] at hl
  rcases hl with (rfl | hl) | (rfl | hl)
  · -- the new entry of `w₁`
    obtain ⟨S₁, Le, Re, CA, c₁, heq, ⟨w, hw, hwF, hwQ⟩, -, htx, hLE⟩ :=
      C.x_graft_parts hd hu hI hs he₀ hS
    have hk := sb_keep_R hI d hFS hdc hFd hRR h₁ hwF hwQ (fun e' => hPn (e' ▸ hwF))
    obtain ⟨ps, hps, hpr⟩ := Record.sb_stretch_pieces hd hu hI hS hk
    have hS₁ : S₁ = ps.flatten := by
      rw [← hps, hw]; exact (map_fix fun a ha => (sb_stretch_alone hI d hS hk a ha).2).symm
    refine ⟨ps ++ [Le ++ (r.sbParts d).xg.ritems ++ Re], by rw [heq, hS₁]; simp, fun g hg => ?_⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hpr g hg
    · rw [List.mem_singleton.mp hg]
      have hD : Delim c₁ none (Le ++ (r.sbParts d).xg.ritems ++ Re) (r.sbTx₀ d).citems :=
        ⟨CA, [], by rw [htx]; simp, hLE, rfl⟩
      exact Record.sb_runs_pre (sbTx_mem_pre hS) hD.mem_runs
  · exact mid h₁ hFS.q_mem (C.face₁_match hd hu hI hs he₀)
      (fun w hw hne => ⟨hne, fun e' => hPn (e' ▸ hw)⟩) l hl (av₁ l hl)
  · obtain ⟨S₂, Le, Re, CA, c₁, heq, ⟨w, hw, hwF, hwP⟩, -, htx, hLE⟩ :=
      C.y_graft_parts hd hu hI hs he₀ hS
    have hk := sb_keep_R hI d hFS hdc hFd hRR h₂ hwF (fun e' => hQn (e' ▸ hwF)) hwP
    obtain ⟨ps, hps, hpr⟩ := Record.sb_stretch_pieces hd hu hI hS hk
    have hS₁ : S₂ = ps.flatten := by
      rw [← hps, hw]; exact (map_fix fun a ha => (sb_stretch_alone hI d hS hk a ha).2).symm
    refine ⟨ps ++ [Le ++ (r.sbParts d).yg.ritems ++ Re], by rw [heq, hS₁]; simp, fun g hg => ?_⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hpr g hg
    · rw [List.mem_singleton.mp hg]
      have hD : Delim c₁ none (Le ++ (r.sbParts d).yg.ritems ++ Re) (r.sbTy₀ d).citems :=
        ⟨CA, [], by rw [htx]; simp, hLE, rfl⟩
      exact Record.sb_runs_pre (sbTy_mem_pre hS) hD.mem_runs
  · exact mid h₂ hFS.p_mem (C.face₂_match hd hu hI hs he₀)
      (fun w hw hne => ⟨fun e' => hQn (e' ▸ hw), hne⟩) l hl (av₂ l hl)

end Pieces

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The entries of the merged face before the normal forms, re-keyed, are concatenations of runs of the trees
before the normal forms**, at a record of the run where the shaded bigon applies. -/
theorem merged_pieces (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    ∀ l ∈ (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast),
      ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
        ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits := by
  obtain ⟨k, hv⟩ := h.valid
  exact (h.bigonCorners hv).merged_pieces h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR

end SbAt

end SymPlGH.Paper.Section14Record
