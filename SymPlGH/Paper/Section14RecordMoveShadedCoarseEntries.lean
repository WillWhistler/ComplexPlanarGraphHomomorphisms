module

public import SymPlGH.Paper.Section14RecordMoveShadedCoarseOldRuns
public import SymPlGH.Paper.Section14RecordMoveShadedInvKeyed
public import SymPlGH.Paper.Section14RecordMoveShadedInvTrees
public import SymPlGH.Paper.Section14RecordMoveShadedFormsCount
public import SymPlGH.Paper.Section14RecordMoveShadedFacesGraftTx
public import SymPlGH.Paper.Section14RecordMoveShadedFacesEntry

/-!
# The entries of the merged face have the right shape (proof of Lemma 14.23, `Boxes`)

On a record that describes a state, an entry of one of the two faces across the bigon, at a dart other than `Q_y` and
`P_x`, none of whose items, re-keyed, stands in the two new entries, is the stretch of a kept edge followed by a run
of a vertex tree: of `x` or `y`, which away from the graft corners is a run of the grafted tree, or of another vertex,
left alone (`Record.sb_entry_ok`). The two new entries are the stretch of a kept edge and a run of a grafted tree
(`Record.sb_new₁_ok`, `Record.sb_new₂_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

mutual
/-- **The items of a tree with the key of a removed crossing are its sides.** -/
theorem RTree.dead_side : ∀ t : RTree, t.keys.Nodup → ∀ x ∈ t.deadCross, ∀ it ∈ t.ritems, it.key = x.1 →
    it.side.isSome = true
  | .equality cs, hnd, x, hx, it, hit, e => RForest.dead_side cs hnd x hx it hit e
  | .crossing key p inv c, hnd, x, hx, it, hit, e => by
    simp only [RTree.keys, List.nodup_cons] at hnd
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · rfl
    · simp only [RTree.deadCross, List.mem_append] at hx
      rcases hx with hx | hx
      · exact RTree.dead_side c hnd.2 x hx it hit e
      · split at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          have := RTree.key_mem_of_ritems_norm c it hit
          rw [e] at this
          exact absurd this hnd.1
        · simp at hx
    · rfl
  | .readout _ _ _ _, _, x, hx, _, _, _ => by simp [RTree.deadCross] at hx
  | .corner _, _, x, hx, _, _, _ => by simp [RTree.deadCross] at hx

theorem RForest.dead_side : ∀ cs : RForest, cs.keys.Nodup → ∀ x ∈ cs.deadCross, ∀ it ∈ cs.ritems, it.key = x.1 →
    it.side.isSome = true
  | .nil, _, x, hx, _, _, _ => by simp [RForest.deadCross] at hx
  | .cons t rest, hnd, x, hx, it, hit, e => by
    simp only [RForest.keys, List.nodup_append] at hnd
    simp only [RForest.deadCross, List.mem_append] at hx
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hx with hx | hx <;> rcases hit with hit | hit
    · exact RTree.dead_side t hnd.1 x hx it hit e
    · exact absurd e (fun e' => hnd.2.2 _ (RTree.mem_deadCross_keys (List.mem_map_of_mem hx)) _
        (e' ▸ RForest.key_mem_of_ritems_norm rest it hit) rfl)
    · exact absurd e (fun e' => hnd.2.2 _ (e' ▸ RTree.key_mem_of_ritems_norm t it hit) _
        (RForest.mem_deadCross_keys (List.mem_map_of_mem hx)) rfl)
    · exact RForest.dead_side rest hnd.2.1 x hx it hit e
end

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The corner leaves of a vertex tree are distinct.** -/
theorem vertex_cornerNames_nodup (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2.cornerNames.Nodup := by
  obtain ⟨vs, hvs, hF⟩ := hd.2.1.2.2.2.2.2.1
  obtain ⟨v, hv, -, hm⟩ := forall₂_exists_left hF w hw
  rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, ← hm.1.1, ← CTree.leaves_eq_items]
  exact (List.nodup_flatMap.mp hu.leaves_nodup).1 v (hvs.subset hv)


/-- **The face of `Q_y` is the face of a white region of the state.** -/
theorem sb_face₁_match (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ (fds : List D) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
      FaceMatch K r nm e st.frame.dc.entry st.ltr (r.sbF₁ d) fds R reading ∧ ∀ w ∈ fds, st.C.faceColour w = false := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  obtain ⟨⟨w₁, hw₁, j₁, hW₁, -⟩, -⟩ := bbW_link hu hp spot e₀ dat
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hxw₁ : S₀.bbRe₁ pl ∈ w₁.ds :=
    List.mem_rotate.mp (hW₁ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw₁
  have hm₀ := hm
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hQf : r.graph.sbQ d ∈ f.1 := by
    rw [← hQ]; rw [hds, List.mem_rotate] at hxw₁; exact mem_face_of_dartsOf e hxw₁
  have hff : r.sbF₁ d = f := (faceOf_getD hI.facesNodup.1 hf hQf).1
  rw [hff]
  exact ⟨_, _, _, hm₀, uinv_face_white hu (L := w₁.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₁))⟩

/-- **The face of `P_x` is the face of a white region of the state.** -/
theorem sb_face₂_match (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ (fds : List D) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
      FaceMatch K r nm e st.frame.dc.entry st.ltr (r.sbF₂ d) fds R reading ∧ ∀ w ∈ fds, st.C.faceColour w = false := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  obtain ⟨-, ⟨w₂, hw₂, j₂, hW₂, -⟩⟩ := bbW_link hu hp spot e₀ dat
  have hx₂ : S₀.bbRe₂ pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hxw₂ : S₀.bbRe₂ pl ∈ w₂.ds :=
    List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw₂
  have hm₀ := hm
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hPf : r.graph.sbP d ∈ f.1 := by
    rw [← hP]; rw [hds, List.mem_rotate] at hxw₂; exact mem_face_of_dartsOf e hxw₂
  have hff : r.sbF₂ d = f := (faceOf_getD hI.facesNodup.1 hf hPf).1
  rw [hff]
  exact ⟨_, _, _, hm₀, uinv_face_white hu (L := w₂.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₂))⟩

theorem rotate_middle_index {α : Type} (L : List α) (q : ℕ) (hq : q < L.length) {x : α}
    (hx : x ∈ ((L.rotate (q + 1)).drop 1).dropLast) :
    ∃ k, ∃ hk : k < L.length, k ≠ q ∧ x = L[k] := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_dropLast, List.length_drop, List.length_rotate] at hm
  refine ⟨(m + 1 + (q + 1)) % L.length, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · intro h
    by_cases hlt : m + 1 + (q + 1) < L.length
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · simp [List.getElem_dropLast, List.getElem_drop, List.getElem_rotate]

namespace Record

/-- **An entry of a face across the bigon has the right shape** (proof of Lemma 14.23, `Boxes`): at a dart other
than `Q_y` and `P_x`, when none of its items, re-keyed, stands in the two new entries. -/
theorem sb_entry_ok (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {fds : List D} {R : List ℕ → ℂ}
    {reading : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R reading)
    (hwhite : ∀ w ∈ fds, st.C.faceColour w = false) {k : ℕ} (hk : k < f.2.1.length)
    (hQ : f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbQ d)
    (hP : f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.sbP d)
    (havoid : ∀ a ∈ f.2.1[k], r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧ r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d)) :
    r.SbEntryOK d ((f.2.1[k]).map (r.sbRR d)) := by
  have hlen := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  obtain ⟨u, A, B, hu', -, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm hwhite k hk (by omega)
  have hw : (e (st.S.right ((dartsOf e f.1)[k]'(by omega)))).val = r.graph.R (f.1[k]'(by omega)) := by
    rw [hd.2.1.2.1]
    congr 1
    have h1 := List.getElem_of_eq hval (i := k) (by simp; omega)
    simpa using h1
  have hkeep := sb_keep_R hI d hFS hdc hFd hRR hf (List.getElem_mem _) hQ hP
  have hS' := sb_stretch_alone hI d hS hkeep
  have hav : ∀ a ∈ G, r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧ r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d) :=
    fun a ha => havoid a (by rw [hent]; exact List.mem_append_right _ ha)
  rw [hent, List.map_append, hw]
  refine ⟨_, G.map (r.sbRR d), rfl, fun it hit => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    rw [(hS' a ha).2]; exact (hS' a ha).1
  obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htr
  have hGi : ∀ a ∈ G, a ∈ tr.ritems := mem_ritems_of_delim hDl
  by_cases hix : i = (r.sbParts d).ix
  · by_cases hG0 : G = []
    · exact .inl (by simp [hG0])
    · refine .inr (.inl ?_)
      obtain ⟨S₁, Le, Re, CA, c₁, heq, -, hparts, -, hLE⟩ :=
        sb_x_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
      have htrX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 = tr := by
        subst hix; rw [List.getD_eq_getElem _ _ hi, hti]
      rw [← htrX] at hDl
      have hcn := vertex_cornerNames_nodup hd hu (w := r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (by subst hix; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      refine sb_x_old_run hI d hS hDl hcn hparts hLE hG0 fun a ha => ⟨fun hm => (hav a ha).1 ?_,
        fun hm => (hav a ha).1 ?_⟩
      · rw [heq]; simp [hm]
      · rw [heq]; simp [hm]
  · by_cases hiy : i = (r.sbParts d).iy
    · by_cases hG0 : G = []
      · exact .inl (by simp [hG0])
      · refine .inr (.inr ?_)
        obtain ⟨S₂, Le, Re, CA, c₁, heq, -, hparts, -, hLE⟩ :=
          sb_y_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
        have htrY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 = tr := by
          subst hiy; rw [List.getD_eq_getElem _ _ hi, hti]
        rw [← htrY] at hDl
        have hcn := vertex_cornerNames_nodup hd hu (w := r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
          (by subst hiy; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        refine sb_y_old_run hI d hS hDl hcn hparts hLE hG0 fun a ha => ⟨fun hm => (hav a ha).2 ?_,
          fun hm => (hav a ha).2 ?_⟩
        · rw [heq]; simp [hm]
        · rw [heq]; simp [hm]
    · refine .inl fun it hit => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      have hat : a ∈ (r.vertexTrees[i]).2.ritems := by rw [hti]; exact hGi a ha
      have := sb_vertex_alone hI d hS hi hix hiy a hat
      rw [this.2]; exact this.1

theorem map_nodup_apart {α β : Type} {g : α → β} {A B : List α} (h : ((A ++ B).map g).Nodup) {a b : α}
    (ha : a ∈ A) (hb : b ∈ B) : g a ≠ g b := by
  rw [List.map_append] at h
  exact (List.nodup_append.mp h).2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)

/-- **Every entry of the merged face before the normal forms has the right shape** (proof of Lemma 14.23, `Boxes`). -/
theorem sb_entries_ok (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    ∀ l ∈ (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast),
      r.SbEntryOK d (l.map (r.sbRR d)) := by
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
        (∀ a ∈ l, r.sbRR d a ∉ E₁.map (r.sbRR d) ∧ r.sbRR d a ∉ E₂.map (r.sbRR d)) → r.SbEntryOK d (l.map (r.sbRR d)) := by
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
    exact sb_entry_ok hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR hf hm hwhite hk hQ hP hav
  intro l hl
  simp only [List.mem_append, List.mem_cons] at hl
  rcases hl with (rfl | hl) | (rfl | hl)
  · -- the new entry of `w₁`
    obtain ⟨S₁, Le, Re, CA, c₁, heq, ⟨w, hw, hwF, hwQ⟩, -, htx, hLE⟩ :=
      sb_x_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
    have hk := sb_keep_R hI d hFS hdc hFd hRR h₁ hwF hwQ (fun e' => hPn (e' ▸ hwF))
    refine ⟨S₁, Le ++ (r.sbParts d).xg.ritems ++ Re, heq, fun it hit => ?_, .inr (.inl ⟨c₁, none, CA, [], ?_, hLE,
      rfl⟩)⟩
    · rw [hw] at hit; exact (sb_stretch_alone hI d hS hk it hit).1
    · rw [htx]; simp
  · exact mid h₁ hFS.q_mem (sb_face₁_match hd hu hp spot hI hs dat inv₁ he he₀)
      (fun w hw hne => ⟨hne, fun e' => hPn (e' ▸ hw)⟩) l hl (av₁ l hl)
  · obtain ⟨S₂, Le, Re, CA, c₁, heq, ⟨w, hw, hwF, hwP⟩, -, htx, hLE⟩ :=
      sb_y_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
    have hk := sb_keep_R hI d hFS hdc hFd hRR h₂ hwF (fun e' => hQn (e' ▸ hwF)) hwP
    refine ⟨S₂, Le ++ (r.sbParts d).yg.ritems ++ Re, heq, fun it hit => ?_, .inr (.inr ⟨c₁, none, CA, [], ?_, hLE,
      rfl⟩)⟩
    · rw [hw] at hit; exact (sb_stretch_alone hI d hS hk it hit).1
    · rw [htx]; simp
  · exact mid h₂ hFS.p_mem (sb_face₂_match hd hu hp spot hI hs dat inv₁ he he₀)
      (fun w hw hne => ⟨fun e' => hQn (e' ▸ hw), hne⟩) l hl (av₂ l hl)

/-- **The merged face after the normal forms reads the merged reading** (proof of Lemma 14.23, `Boxes`): the strings
of the items of the merged reading before the normal forms, without the removed crossings, are the strings after the
move of the reading of the merged face. -/
theorem sb_merged_words (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    (stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).flatMap (r.sbV d) =
      (Record.faceReading (r.sbMerged d)).flatMap (r.sb d).itemWord :=
  sb_merged_words_of_entries hI d hS (sb_entries_ok hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR)

/-- **No item of the merged reading before the normal forms that is not a side has the key of a removed crossing**
(proof of Lemma 14.23). -/
theorem sb_reading₀_stub_sides (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    ∀ x ∈ NormStep.stubs (r.sbParts d).steps, ∀ it ∈ r.sbReading₀ d, it.key = x.1 → it.side.isSome = true := by
  have hE := sb_entries_ok hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d hS)
  intro x hx it hit hkey
  rw [sb_stubs_dead] at hx
  have hxk : x.1 ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys ∨
      x.1 ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys := by
    rcases List.mem_append.mp hx with h | h
    · exact .inl (RTree.mem_deadCross_keys (List.mem_map_of_mem h))
    · exact .inr (RTree.mem_deadCross_keys (List.mem_map_of_mem h))
  unfold Record.sbReading₀ Record.faceReading at hit
  simp only [List.mem_flatten, List.mem_reverse, List.mem_map] at hit
  obtain ⟨_, ⟨l, hl, rfl⟩, hit⟩ := hit
  obtain ⟨S, G, heq, hS', hG⟩ := hE l hl
  have untouched : ∀ it, r.SbUntouched d it → it.key = x.1 → False := by
    intro it hu' e'
    obtain ⟨t, -, -, -, h₁, h₂⟩ := hu'
    rcases hxk with h | h
    · exact h₁ (e' ▸ h)
    · exact h₂ (e' ▸ h)
  rw [heq] at hit
  rcases List.mem_append.mp hit with h | h
  · exact absurd hkey (untouched it (hS' it h))
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · exact absurd hkey (untouched it (hG it h))
  · have hr := mem_ritems_of_delim hG it h
    rcases List.mem_append.mp hx with hx' | hx'
    · exact RTree.dead_side _ hknd.1 x hx' it hr hkey
    · exact absurd (hkey ▸ RTree.key_mem_of_ritems_norm _ it hr) fun hm =>
        hknd.2.2 _ hm _ (RTree.mem_deadCross_keys (List.mem_map_of_mem hx')) rfl
  · have hr := mem_ritems_of_delim hG it h
    rcases List.mem_append.mp hx with hx' | hx'
    · exact absurd (hkey ▸ RTree.key_mem_of_ritems_norm _ it hr) fun hm =>
        hknd.2.2 _ (RTree.mem_deadCross_keys (List.mem_map_of_mem hx')) _ hm rfl
    · exact RTree.dead_side _ hknd.2.1 x hx' it hr hkey

/-- **The merged face of the move with its forms reads the merged reading** (proof of Lemma 14.23, `Boxes`): as
`Record.sb_merged_words`, the strings after the move with its forms. -/
theorem sbF_merged_words (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) :
    (stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).flatMap (r.sbV d) =
      (Record.faceReading (r.sbMerged d)).flatMap (r.sbF d ops).itemWord := by
  rw [sb_merged_words hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR]
  refine List.flatMap_congr fun it hit => ?_
  have hmem : it ∈ (r.sb d).allItems :=
    List.mem_flatMap.mpr ⟨r.sbMerged d, sb_merged_mem r d, by simpa [Record.faceReading] using hit⟩
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (sb_itemsOfTrees hI hS it hmem)
  have hn := (RTree.mem_ritems t (sb_trees_fine hI d t ht).1 it hit').2
  rw [Record.itemWord_eq, Record.itemWord_eq]
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  show _ = wordOf (r.sbF d ops).program _ it
  rw [hm, wordOf_append _ hn]
  rfl

end Record

end Entries

end SymPlGH.Paper.Section14Record
