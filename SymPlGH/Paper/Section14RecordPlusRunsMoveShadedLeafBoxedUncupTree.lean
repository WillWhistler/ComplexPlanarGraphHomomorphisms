module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncups
public import SymPlGH.Paper.Section14RecordMoveShadedLeafRunInvFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsReroot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreFlip
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeReading

/-!
# The runs of the shaded doubled leaf: the items of the closed tree of the leaf (Lemma
14.39(d))

At a record of the run where the shaded doubled leaf applies, the white corner `S_u` of the leaf in `W` reads the items
of the tree of the leaf (`SlAt.slSegU_leaf`), whose corner in the bigon is its root, so the re-rooting renames none of
its keys. With the graft at that corner (`sb_xg_ritems`, `sb_yg_ritems`) the closed tree `tu₀` of the leaf has the items
`V G` of the reading of `W` before the box: `V` the block it reads first, `G` its graft part (`Record.slTu_items`), and
`V` is as long as the block `Record.slV` of its contour (`Record.slV_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The white corner of the leaf in `W` reads the items of the tree of the leaf.** -/
theorem slSegU_leaf (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfs : r.graph.slFinal d = true → r.graph.slSide d = true) :
    r.slSegU d = (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2.ritems := by
  have hs := h.stageInv
  have ha : Applies r .shadedLeaf (e y).val := by rw [h.dart]; exact h.applies
  by_cases hfin : r.graph.slFinal d = true
  · obtain ⟨dat, hWd⟩ := h.digon_case hfin (hfs hfin)
    have hd0 := h.dart
    subst hd0
    obtain ⟨-, p2, -, -, -, -, -, hmem, -⟩ :=
      sl_W_core_digon h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
    exact (sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid p2
      (fun it hit => hmem it (by simp [hit]))).2
  · have hf : r.graph.slFinal d = false := by simpa using hfin
    have hf' : r.graph.slFinal (e y).val = false := by rw [h.dart]; exact hf
    have hdeg := sl_deg_of_final h.den hf'
    have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
    obtain ⟨a, -, -, -, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
    rw [← h.dart]
    have hv := h.valid
    cases hv with
    | lx pl he fresh move₁ dat =>
      obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
        sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
      exact (sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK
        (fun it hit => hmem it (by simp [hit]))).2
    | lxo pl he fresh move₁ dat w L hWo =>
      obtain ⟨-, hK, -, -, -, hmem, -⟩ :=
        sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
      exact (sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK
        (fun it hit => hmem it (by simp [hit]))).2
    | ly pl he fresh move₁ dat =>
      obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
        sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
      exact (sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK
        (fun it hit => hmem it (by simp [hit]))).2
    | lyo pl he fresh move₁ dat w L hWo =>
      obtain ⟨-, hK, -, -, -, hmem, -⟩ :=
        sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
      exact (sl_segU_items h.den h.uinv h.run hs h.move h.black ha h.valid hK
        (fun it hit => hmem it (by simp [hit]))).2
    | lyd pl he fresh move₁ dat =>
      have hE := (lyd_unmarked h.uinv h.pieces h.spot laws hcp h.black h.move h.away dat fresh move₁).1
      exact (hE.false a.root).elim

end SlAt

/-! ## The items of the closed tree of the leaf -/

section Items

variable {K : RecordKit} {r : Record} {d : ℕ}

theorem ygNearCount_near_eq : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    ygNearCount fs ns = (sbStretchNear fs ks ns).length
  | [], _, _ => rfl
  | f :: fs, ks, ns => by
    unfold ygNearCount sbStretchNear
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte, List.length_append, RTree.contour_length, ygNearCount_near_eq fs ks ns]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases ns.headD none with
      | none => simp [ygNearCount_near_eq fs ks.tail ns.tail]
      | some p => simp [ygNearCount_near_eq fs ks.tail ns.tail]; omega

theorem sbStretchNear_key : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ sbStretchNear fs keys nodes, (∃ f ∈ fs, it ∈ f.2.ritems) ∨ it.key ∈ leftTaken fs keys
  | [], _, _, it, h => by simp [sbStretchNear] at h
  | f :: fs, keys, nodes, it, hit => by
    unfold sbStretchNear at hit
    unfold leftTaken
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte, List.mem_append] at hit ⊢
      rcases hit with hit | hit
      · exact .inl ⟨f, List.mem_cons_self, hit⟩
      · rcases sbStretchNear_key fs keys nodes it hit with ⟨g, hg, hit'⟩ | hk
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, hit'⟩
        · exact .inr hk
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hit ⊢
      cases hn : nodes.headD none with
      | none =>
        rw [hn] at hit
        rcases sbStretchNear_key fs keys.tail nodes.tail it hit with ⟨g, hg, hit'⟩ | hk
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, hit'⟩
        · exact .inr (List.mem_cons_of_mem _ hk)
      | some p =>
        rw [hn] at hit
        rcases List.mem_cons.mp hit with rfl | hit
        · exact .inr List.mem_cons_self
        · rcases sbStretchNear_key fs keys.tail nodes.tail it hit with ⟨g, hg, hit'⟩ | hk
          · exact .inl ⟨g, List.mem_cons_of_mem _ hg, hit'⟩
          · exact .inr (List.mem_cons_of_mem _ hk)

/-- **The closed tree of the leaf has the items `V G`** (see the head of the file), given that the white corner of the
leaf reads the items of the tree of the leaf. -/
theorem Record.slTu_items (hI : RunInv K r) (h : SLShape r d)
    (hseg : r.slSegU d = (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2.ritems) :
    (r.slTu₀ d).ritems = r.slBoxV d ++ r.slTuG d := by
  have hrl : ∀ it : RItem, it.key ∉ sbPath r d → r.slRl d it = it := by
    intro it hk
    show relabel r.sbKeyBound (r.sbRrKeys d) it = it
    unfold relabel
    rw [if_neg (fun hm => hk ((Record.sbRrKeys_iff r d it.key).mp hm))]
  have hpath := sl_path_lt hI h
  have hmap : ∀ l : List RItem, (∀ it ∈ l, r.slRl d it = it) → l.map (r.slRl d) = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left hl
  have h2b : ∀ c, ∀ it ∈ r.sbSide2b d c, r.slRl d it = it := by
    intro c it hit
    refine hrl it fun hk => ?_
    unfold Record.sbSide2b at hit
    split at hit
    · simp only [List.mem_singleton] at hit
      subst hit
      have := hpath _ hk
      simp only at this; omega
    · cases hit
  have hstr : ∀ f ∈ r.sbJI d, f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
    intro f hf'
    have hlk : ∀ E, f ∈ (r.stretches.lookup E).getD [] → f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
      intro E hE
      cases hl : r.stretches.lookup E with
      | none => rw [hl] at hE; cases hE
      | some l =>
        rw [hl] at hE
        exact List.mem_flatMap.mpr ⟨(E, l), mem_of_lookup' hl, List.mem_map_of_mem hE⟩
    rcases List.mem_append.mp hf' with h1 | h1
    · exact hlk _ h1
    · exact hlk _ h1
  have hL : ∀ it ∈ r.sbLeftItems d, r.slRl d it = it := by
    intro it hit
    refine hrl it fun hk => ?_
    unfold Record.sbLeftItems at hit
    obtain ⟨f, hf, hitf⟩ := List.mem_flatMap.mp hit
    exact sl_stretch_off hI h (hstr f (List.mem_filter.mp hf).1) _ (RTree.ritems_key_mem _ it hitf) hk
  have hN : ∀ x ∈ r.sbRrKeys d, x < 2 * r.sbKeyBound := by
    intro x hx
    unfold Record.sbRrKeys at hx
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp hx
    have := sl_path_lt hI h κ hκ; omega
  have hTk : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ r.sbLeftKeys d := by
    refine leftTaken_sub_keys _ _ ?_
    rw [Record.sbLeftKeys, List.length_map, List.length_range]
    exact (leftNodes_length _ _).2.symm.le
  have hnew : ∀ it : RItem, it.key ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d) → r.slRl d it = it := by
    intro it hk
    refine relabel_new hN ?_
    have := hTk _ hk
    simp only [Record.sbLeftKeys, List.mem_map, List.mem_range] at this
    obtain ⟨i, -, hi⟩ := this
    omega
  have hJI := slNearJI r d
  cases hs : r.graph.slSide d
  · -- the leaf at `x`
    have hcx : r.graph.slClosedX d = true := by simp [DartCode.slClosedX, hs]
    have hvx : (r.sbParts d).vx = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil), []) := by
      rw [Record.sbParts_vx]; unfold sbRerootAt; rw [if_pos (h.closedX hcx).1]
    have hvx' : (r.slParts d).vx = (r.sbParts d).vx := rfl
    rw [hs] at hseg
    simp only [Bool.false_eq_true, ↓reduceIte] at hseg
    have hU : ∀ it ∈ r.slSegU d, r.slRl d it = it := by
      intro it hit
      refine hrl it fun hk => ?_
      rw [hseg, hvx', hvx] at hit
      have hk' := RTree.ritems_key_mem _ it hit
      rcases List.mem_append.mp hk with hk | hk
      · rw [hvx] at hk; cases hk
      · exact sl_X_off_vy hI h _ hk' hk
    have htu : r.slTu₀ d = closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg := by
      unfold Record.slTu₀; rw [hs]; rfl
    rw [htu]
    simp only [closedWith, RTree.ritems, RForest.ritems, List.append_nil]
    rw [Record.sb_xg_ritems (r := r) d, ← hvx', ← hseg]
    simp only [slBoxV, slTuG, hs, Bool.false_eq_true, ↓reduceIte, List.map_append]
    simp only [slLI, slB2]
    rw [hmap _ hU, hmap _ (h2b false), hmap _ hL, hmap _ (h2b true)]
    simp
  · -- the leaf at `y`
    have hcy : r.graph.slClosedY d = true := by simp [DartCode.slClosedY, hs]
    have hvy : (r.sbParts d).vy = (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil), []) := by
      rw [Record.sbParts_vy]; unfold sbRerootAt; rw [if_pos (h.closedY hcy).1]
    have hvy' : (r.slParts d).vy = (r.sbParts d).vy := rfl
    rw [hs] at hseg
    simp only [↓reduceIte] at hseg
    have hU : ∀ it ∈ r.slSegU d, r.slRl d it = it := by
      intro it hit
      refine hrl it fun hk => ?_
      rw [hseg, hvy', hvy] at hit
      have hk' := RTree.ritems_key_mem _ it hit
      rcases List.mem_append.mp hk with hk | hk
      · exact sl_Y_off_vx hI h _ hk' hk
      · rw [hvy] at hk; cases hk
    have hnear : ∀ it ∈ sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1, r.slRl d it = it := by
      intro it hit
      rcases sbStretchNear_key _ _ _ it hit with ⟨f, hf, hitf⟩ | hk
      · exact hrl it fun hk => sl_stretch_off hI h (hstr f hf) _ (RTree.ritems_key_mem _ it hitf) hk
      · exact hnew it hk
    have hfar : ∀ it ∈ r.slFarL d, r.slRl d it = it := fun it hit => hnew it (sbStretchFar_keys _ _ _ it hit)
    have htu : r.slTu₀ d = closedWith (r.sbParts d).vy.1.2 (r.sbParts d).yg := by
      unfold Record.slTu₀; rw [hs]; rfl
    rw [htu]
    simp only [closedWith, RTree.ritems, RForest.ritems, List.append_nil]
    rw [Record.sb_yg_ritems (r := r) d, ← hvy', ← hseg, hJI]
    rw [hJI] at hnear
    simp only [slBoxV, slTuG, hs, ↓reduceIte, List.map_append]
    simp only [slNI, slFL]
    rw [hmap _ hU, hmap _ (fun it hit => hnear it (List.mem_append_left _ hit)),
      hmap _ (fun it hit => hnear it (List.mem_append_right _ hit)), hmap _ hfar]
    simp [slFarL]

/-- **The block `V` is as long as the entries of the contour of the closed tree of the leaf that read `S_u B`.** -/
theorem Record.slV_length
    (hseg : r.slSegU d = (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2.ritems)
    (htu : (r.slTu₀ d).ritems = r.slBoxV d ++ r.slTuG d) :
    (r.slV d).length = (r.slBoxV d).length := by
  unfold Record.slV
  rw [List.length_take, RTree.contour_length, htu, List.length_append]
  have hc : r.slCntU d = (r.slBoxV d).length := by
    unfold Record.slCntU slBoxV
    rw [RTree.contour_length]
    cases hs : r.graph.slSide d
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hseg ⊢
      rw [← hseg, List.length_map, List.length_append]
      unfold Record.sbSide2b
      have e : (r.slParts d).sI = (r.sbParts d).sI := rfl
      rw [e]
      cases (r.sbParts d).sI.1 <;> rfl
    · simp only [hs, ↓reduceIte] at hseg ⊢
      rw [← hseg, List.length_map, List.length_append, slNearJ, ygNearCount_near_eq _ (r.sbLeftKeys d)]
      rfl
  rw [hc]; omega

end Items

end SymPlGH.Paper.Section14Record
