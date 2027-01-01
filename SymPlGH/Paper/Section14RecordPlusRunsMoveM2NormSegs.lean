module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormMerge
public import SymPlGH.Paper.Section14RecordMoveM2RunItemsTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormGroups
public import SymPlGH.Paper.Section14RecordMoveM2FacesEnds

/-!
# The sides of the merged crossings stand in groups (Lemma 14.8, Lemma 14.23)

Before the steps of the normal form, the items of the readings of the contraction are those of the record at the
surviving darts, re-labelled, the moved interval and the two sides of `K₀` (`Record.m2Pre`); their keys and sides are
distinct (`M2Run.m2Pre_ks_nodup`), and the view reads exactly them (`m2Subdiv_allItems`). So the near side of `K₀`
read just before the near side of the crossing at the root of the re-rooted tree of `x`, and the far side of that
crossing just before the far side of `K₀`, are the only sides of the two crossings: every entry is in groups for the
merging (`m2_mergeSegs`), and likewise for the absorption (`m2_absorbSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {st : OState Dt} {r : Record} {nm : Naming} {d : ℕ}

/-- **The items before the steps have distinct keys and sides.** -/
theorem M2Run.m2Pre_ks_nodup (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) : ((r.m2Pre d).map RItem.kside).Nodup := by
  have hA := M2RotAgree.refl r
  obtain ⟨-, -, -, hz, -, -, -, hbc, -, -, -, -⟩ := R.geometry_of_agree hu hA
  have hloc : ∀ it ∈ r.m2OldKept d, it.key ∉ intervalKeys (r.m2Fz d) := by
    intro it hit
    unfold Record.m2OldKept at hit
    obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨H1, H2⟩ := M2IntervalItemsAt hu hI.toCore hD R hf
    rcases List.mem_append.mp hit with h1 | h2
    · obtain ⟨i, hi, hit⟩ := List.mem_flatMap.mp h1
      rw [List.mem_filter] at hi
      exact (H1 i hi.1 hi.2 it hit).1
    · split_ifs at h2 with hc
      · by_cases hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f.1
        · exact (H2 hrc it h2).1
        · rw [faceItems_of_not_mem (hI.facesNodup.2.2 f hf) hrc] at h2
          simp at h2
      · simp at h2
  exact m2Pre_nodup hI.toCore hloc (m2Fz_keys_nodup hI.toCore hz hbc)

/-- **The faces of the view read the surviving darts and the items of the faces of the record**, face by face. -/
theorem m2RotView_faces_keep (facts : M2Facts Kt K letters decs PM r nm d st) :
    (r.m2RotView ops d).faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f, f.2.2)) =
      (m2RotStage ops r d).faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f, f.2.2)) ∧
    (m2RotStage ops r d).faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) =
      r.faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) := by
  have hA := m2RotStage_agree ops r d
  refine ⟨?_, ?_⟩
  · rcases m2RotView_cases ops facts with h | ⟨fi, k, h, hfi, hnd, hlen, hk, hdrop⟩
    · rw [h]
    · rw [h]
      show ((m2RotStage ops r d).faces.modify fi _).map _ = _
      refine map_modify_of _ _ _ _ hfi ?_
      have hg : (m2RotStage ops r d).graph = r.graph := hA.graph
      have hz : (m2RotStage ops r d).m2z d = r.m2z d := hA.m2z d
      rw [hg, hz] at hdrop
      have hfilt : (((m2RotStage ops r d).faces[fi]).1.rotate k).filter (r.graph.m2Keep (r.m2z d)) =
          ((m2RotStage ops r d).faces[fi]).1.filter (r.graph.m2Keep (r.m2z d)) := by
        have h0 : (List.drop k ((m2RotStage ops r d).faces[fi]).1).filter (r.graph.m2Keep (r.m2z d)) = [] :=
          List.filter_eq_nil_iff.mpr (fun i hi => by simp [hdrop i hi])
        rw [List.rotate_eq_drop_append_take hk, List.filter_append, h0]
        conv_rhs => rw [← List.take_append_drop k ((m2RotStage ops r d).faces[fi]).1, List.filter_append, h0]
        simp
      simp only [hfilt]
      congr 2
      funext j
      exact faceItems_rotate _ hnd hlen k j
  · have hf := hA.faces
    have e : ∀ l : List (List ℕ × List (List RItem) × ℕ),
        l.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) =
          (l.map fun f => (f.1, f.2.1)).map (fun p => (p.1.filter (r.graph.m2Keep (r.m2z d)),
            faceItems (p.1, p.2, 0))) := by
      intro l
      rw [List.map_map]
      rfl
    rw [e, e, hf]

/-- The keys and sides of an entry do not depend on the node of the new crossing. -/
theorem m2Entry_kside (old : ℕ → List RItem) (Lb rc ra na nc : ℕ) (moved : List RItem) (K₀ Y Y' i : ℕ) :
    (m2Entry old Lb rc ra na nc moved K₀ Y i).map RItem.kside =
      (m2Entry old Lb rc ra na nc moved K₀ Y' i).map RItem.kside := by
  unfold m2Entry
  split_ifs <;> simp [List.map_take, List.map_drop, RItem.kside]

/-- **The view reads the items before the steps of the record**, up to the nodes of the two sides of `K₀`. -/
theorem m2Subdiv_allItems_ks (facts : M2Facts Kt K letters decs PM r nm d st) {rs : Record}
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ []) :
    rs.allItems.map RItem.kside = (r.m2Pre d).map RItem.kside := by
  obtain ⟨hg, -, -, hk, -⟩ := m2RotView_data ops facts
  obtain ⟨hz, hra, hfz, htx, htx', hsi⟩ := m2RotView_parts ops facts
  obtain ⟨h₁, h₂⟩ := m2RotView_faces_keep ops facts
  set V := r.m2RotView ops d with hV
  have hmap : V.faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) =
      r.faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) := by
    rw [← h₂]
    have := congrArg (List.map fun p : List ℕ × (ℕ → List RItem) × ℕ => (p.1, p.2.1)) h₁
    simp only [List.map_map] at this
    exact this
  obtain ⟨hfs, -⟩ := m2Subdiv_fields hs (m2Core_isSome V d).choose_spec
  set Ψ : List ℕ × (ℕ → List RItem) → List (ℕ × Option Bool) := fun p =>
    p.1.flatMap fun i => (m2Entry (fun j => (p.2 j).map (r.m2RelabItem d)) (r.graph.L (r.graph.R (r.m2z d)))
      (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d) (r.stretchItems (r.graph.R (r.m2Ra d))).length
      (r.stretchItems (r.graph.L (r.m2z d))).length (intervalItems (r.m2Fz d)) (2 * r.keyBound)
      (r.m2Wy d).2 i).map RItem.kside with hΨ
  have eL : rs.allItems.map RItem.kside =
      (V.faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f))).flatMap Ψ := by
    unfold Record.allItems
    rw [hfs, List.flatMap_map, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun f _ => ?_
    unfold Record.m2SubFace Record.m2SubE
    simp only [if_neg hps, hΨ, Record.m2RawE, ← List.flatMap_def, List.map_flatMap, hg, hz, hra, hk, htx, htx', hsi,
      hfz, Record.m2RelabItem]
    have hps' : intervalPieces (r.m2Fz d) ≠ [] := by rw [← hfz]; exact hps
    simp only [hps', ↓reduceIte]
    exact List.flatMap_congr fun i _ => m2Entry_kside _ _ _ _ _ _ _ _ _ _ _
  rw [eL, hmap]
  unfold Record.m2Pre
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun f _ => ?_
  rw [hΨ, List.map_flatMap]

/-! ## The entries at `ra` and at `L b` -/

theorem m2Entry_ra_ne {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y : ℕ} (h : ra ≠ Lb) :
    m2Entry old Lb rc ra na nc moved K₀ Y ra =
      (old ra).take na ++ moved ++ [⟨K₀, some false, Y⟩] ++ (old ra).drop na := by
  unfold m2Entry; simp [h]

theorem m2Entry_Lb_ne {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y : ℕ} (h : Lb ≠ ra) :
    m2Entry old Lb rc ra na nc moved K₀ Y Lb = old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc := by
  unfold m2Entry; simp [h]

theorem m2Entry_ra_eq_Lb {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y : ℕ} (h : ra = Lb)
    (hn : na ≤ (old ra).length) :
    m2Entry old Lb rc ra na nc moved K₀ Y ra = (old ra).take na ++ moved ++ [⟨K₀, some false, Y⟩] ++
      ((old ra).drop na ++ ⟨K₀, some true, Y⟩ :: (old rc).drop nc) := by
  subst h
  unfold m2Entry
  simp only [if_true]
  rw [List.append_assoc (old ra), List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
  simp

theorem allItems_eq_flatten (rs : Record) : rs.allItems = (rs.faces.flatMap fun f => f.2.1).flatten := by
  unfold Record.allItems
  induction rs.faces with
  | nil => rfl
  | cons f l ih => simp [List.flatMap_cons, List.flatten_append, ih]

/-- **The entries of the contraction before the normal form** are those of the surviving darts of the faces. -/
theorem m2Subdiv_entry_mem {V rs : Record} (hs : m2Subdiv V d = some rs) (hps : intervalPieces (V.m2Fz d) ≠ [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ V.faces) {i : ℕ} (hi : i ∈ f.1)
    (hk : V.graph.m2Keep (V.m2z d) i = true) : V.m2RawE d f i ∈ rs.faces.flatMap fun f => f.2.1 := by
  obtain ⟨hfs, -⟩ := m2Subdiv_fields hs (m2Core_isSome V d).choose_spec
  rw [hfs, List.flatMap_map]
  refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
  unfold Record.m2SubFace
  refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, hk⟩, ?_⟩
  unfold Record.m2SubE; rw [if_neg hps]

/-- **A face of the record has a face of the view** with the same surviving darts and items. -/
theorem m2RotView_face_of (facts : M2Facts Kt K letters decs PM r nm d st) {f₀ : List ℕ × List (List RItem) × ℕ}
    (hf₀ : f₀ ∈ r.faces) : ∃ f ∈ (r.m2RotView ops d).faces,
      f.1.filter (r.graph.m2Keep (r.m2z d)) = f₀.1.filter (r.graph.m2Keep (r.m2z d)) ∧ faceItems f = faceItems f₀ := by
  obtain ⟨h₁, h₂⟩ := m2RotView_faces_keep ops facts
  have hmap : (r.m2RotView ops d).faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) =
      r.faces.map (fun f => (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) := by
    rw [← h₂]
    have := congrArg (List.map fun p : List ℕ × (ℕ → List RItem) × ℕ => (p.1, p.2.1)) h₁
    simp only [List.map_map] at this
    exact this
  have hm := List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ =>
    (f.1.filter (r.graph.m2Keep (r.m2z d)), faceItems f)) hf₀
  rw [← hmap] at hm
  obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  exact ⟨f, hf, he.1, he.2⟩

/-! ## The groups of the merging and of the absorption -/

/-- **Every entry of the contraction before the normal form is in groups for the merging** of `K₀` with the crossing
at the root of the re-rooted tree of `x`. -/
theorem m2_mergeSegs (facts : M2Facts Kt K letters decs PM r nm d st) {rs : Record}
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ [])
    {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ : RTree} (htx : r.m2Tx d = .crossing k₂ p₂ inv₂ c₂) :
    ∀ f ∈ rs.faces, ∀ its ∈ f.2.1,
      MergeSegs (2 * (r.m2RotView ops d).keyBound) k₂ ((r.m2RotView ops d).m2Wy d).2 p₂ its := by
  have facts' := facts
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := facts'
  obtain ⟨hg, -, -, hk, -⟩ := m2RotView_data ops facts
  obtain ⟨hz, hra, hfz, htxv, htx'v, hsi⟩ := m2RotView_parts ops facts
  obtain ⟨hfresh, hmfresh, -, -⟩ := m2RotView_fresh ops facts
  have hnd : ((rs.faces.flatMap fun f => f.2.1).flatten.map RItem.kside).Nodup := by
    rw [← allItems_eq_flatten, m2Subdiv_allItems_ks ops facts hs hps]; exact R.m2Pre_ks_nodup hu hD hI
  rw [hk, htxv, htx'v] at hfresh
  rw [hk, hfz] at hmfresh
  rw [hk]
  set Y := ((r.m2RotView ops d).m2Wy d).2 with hY
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set Lb := r.graph.L (r.graph.R (r.m2z d)) with hLbd
  set rc := r.graph.R (r.graph.L (r.m2z d)) with hrcd
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  have hraw : ∀ f i, (r.m2RotView ops d).m2RawE d f i = m2Entry (fun j => (faceItems f j).map relab) Lb rc
      (r.m2Ra d) na nc (intervalItems (r.m2Fz d)) (2 * r.keyBound) Y i := by
    intro f i
    unfold Record.m2RawE
    rw [hg, hz, hra, hk, htxv, htx'v, hsi, hfz]
  have hkeepV : ∀ i, (r.m2RotView ops d).graph.m2Keep ((r.m2RotView ops d).m2z d) i = r.graph.m2Keep (r.m2z d) i := by
    intro i; rw [hg, hz]
  have mem_of : ∀ {f : List ℕ × List (List RItem) × ℕ}, f ∈ (r.m2RotView ops d).faces →
      ∀ {f₀ : List ℕ × List (List RItem) × ℕ},
      f.1.filter (r.graph.m2Keep (r.m2z d)) = f₀.1.filter (r.graph.m2Keep (r.m2z d)) → ∀ {i}, i ∈ f₀.1 →
      r.graph.m2Keep (r.m2z d) i = true → (r.m2RotView ops d).m2RawE d f i ∈ rs.faces.flatMap fun f => f.2.1 := by
    intro f hf f₀ hfl i hi hki
    have hi' : i ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) := by rw [hfl]; exact List.mem_filter.mpr ⟨hi, hki⟩
    exact m2Subdiv_entry_mem hs hps hf (List.mem_filter.mp hi').1 (by rw [hkeepV]; exact hki)
  obtain ⟨f₀, hf₀, hra₀⟩ := R.ra_face hu
  obtain ⟨f, hf, hfl, hfi⟩ := m2RotView_face_of ops facts hf₀
  have hN := mem_of hf hfl hra₀ (R.ra_keep hu)
  rw [hraw] at hN
  obtain ⟨R', hR'⟩ := R.ra_head hu hI.toCore hD hf₀ hra₀ htx
  rw [← hfi, List.map_drop] at hR'
  intro F hF its hits
  have he : its ∈ rs.faces.flatMap fun f => f.2.1 := List.mem_flatMap.mpr ⟨F, hF, hits⟩
  by_cases hLb : r.m2Ra d = Lb
  · have hLbf : r.graph.L (r.graph.R (r.m2z d)) ∈ f₀.1 := by
      have : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) := hLb
      rw [← this]; exact hra₀
    obtain ⟨M, hM⟩ := R.Lb_last hu hI.toCore hD hf₀ hLbf htx
    rw [← hfi, List.map_drop, ← hLbd, ← hLb] at hM
    have hR2 : ((faceItems f (r.m2Ra d)).map relab).drop na = M ++ [⟨k₂, some true, p₂⟩] := hM
    rw [hR'] at hR2
    have hn : na ≤ ((faceItems f (r.m2Ra d)).map relab).length := by
      by_contra hlt
      rw [List.drop_eq_nil_of_le (le_of_lt (not_le.mp hlt))] at hR'
      simp at hR'
    rw [m2Entry_ra_eq_Lb hLb hn, hR'] at hN
    obtain ⟨M', rfl, hR'eq⟩ : ∃ M', M = ⟨k₂, some false, p₂⟩ :: M' ∧ R' = M' ++ [⟨k₂, some true, p₂⟩] := by
      cases M with
      | nil => simp at hR2
      | cons m M' =>
        simp only [List.cons_append, List.cons.injEq] at hR2
        exact ⟨M', by rw [hR2.1], hR2.2⟩
    subst hR'eq
    set A := ((faceItems f (r.m2Ra d)).map relab).take na ++ intervalItems (r.m2Fz d) with hA
    set B := ((faceItems f rc).map relab).drop nc with hB
    have e₁ : ((faceItems f (r.m2Ra d)).map relab).take na ++ intervalItems (r.m2Fz d) ++
        [⟨2 * r.keyBound, some false, Y⟩] ++ ((⟨k₂, some false, p₂⟩ :: (M' ++ [⟨k₂, some true, p₂⟩])) ++
          ⟨2 * r.keyBound, some true, Y⟩ :: B) =
        A ++ ⟨2 * r.keyBound, some false, Y⟩ :: ⟨k₂, some false, p₂⟩ :: (M' ++ ⟨k₂, some true, p₂⟩ ::
          ⟨2 * r.keyBound, some true, Y⟩ :: B) := by simp [hA]
    rw [e₁] at hN
    refine mergeSegs_of_groups hnd hN hN rfl (AF := A ++ ⟨2 * r.keyBound, some false, Y⟩ ::
      ⟨k₂, some false, p₂⟩ :: M') (BF := B) (by simp) he fun h₁ _ => ⟨A, M', B, by rw [h₁]; simp⟩
  · obtain ⟨g₀, hg₀, hLb₀⟩ := R.face_of_Lb hu
    obtain ⟨g, hg', hgl, hgi⟩ := m2RotView_face_of ops facts hg₀
    have hF := mem_of hg' hgl hLb₀ R.Lb_keep
    rw [hraw, m2Entry_Lb_ne (Ne.symm hLb)] at hF
    obtain ⟨M, hM⟩ := R.Lb_last hu hI.toCore hD hg₀ hLb₀ htx
    rw [← hgi, List.map_drop] at hM
    set sL := (r.stretchItems (r.graph.R Lb)).length with hsL
    have hsplit : (faceItems g Lb).map relab = ((faceItems g Lb).map relab).take sL ++ M ++
        [⟨k₂, some true, p₂⟩] := by
      rw [List.append_assoc, ← hM, List.take_append_drop]
    rw [hsplit] at hF
    rw [m2Entry_ra_ne hLb, hR'] at hN
    have e₁ : ((faceItems g Lb).map relab).take sL ++ M ++ [⟨k₂, some true, p₂⟩] ++
        [⟨2 * r.keyBound, some true, Y⟩] ++ ((faceItems g rc).map relab).drop nc =
        (((faceItems g Lb).map relab).take sL ++ M) ++ ⟨k₂, some true, p₂⟩ :: ⟨2 * r.keyBound, some true, Y⟩ ::
          ((faceItems g rc).map relab).drop nc := by simp
    have e₂ : ((faceItems f (r.m2Ra d)).map relab).take na ++ intervalItems (r.m2Fz d) ++
        [⟨2 * r.keyBound, some false, Y⟩] ++ ⟨k₂, some false, p₂⟩ :: R' =
        (((faceItems f (r.m2Ra d)).map relab).take na ++ intervalItems (r.m2Fz d)) ++
          ⟨2 * r.keyBound, some false, Y⟩ :: ⟨k₂, some false, p₂⟩ :: R' := by simp
    rw [e₁] at hF
    rw [e₂] at hN
    refine mergeSegs_of_groups hnd hN hF rfl rfl he fun h₁ h₂ => ?_
    exfalso
    have hin : (⟨2 * r.keyBound, some false, Y⟩ : RItem) ∈ its := by rw [h₁]; simp
    rw [h₂] at hin
    have fr : ∀ (h : List ℕ × List (List RItem) × ℕ), h ∈ (r.m2RotView ops d).faces → ∀ j,
        ∀ x ∈ (faceItems h j).map relab, x.key ≠ 2 * r.keyBound := by
      intro h hh j x hx
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      exact hfresh h hh j x₀ hx₀
    simp only [List.mem_append, List.mem_cons] at hin
    rcases hin with (hin | hin) | hin | hin | hin
    · exact fr g hg' Lb _ (by rw [hsplit]; exact List.mem_append_left _ (List.mem_append_left _ hin)) rfl
    · exact fr g hg' Lb _ (by rw [hsplit]; exact List.mem_append_left _ (List.mem_append_right _ hin)) rfl
    · simp at hin
    · simp at hin
    · exact fr g hg' rc _ (List.mem_of_mem_drop hin) rfl

/-- **Every entry of the contraction before the normal form is in groups for the absorption** of `K₀` into the
readout leaf at the root of the re-rooted tree of `x`. -/
theorem m2_absorbSegs (facts : M2Facts Kt K letters decs PM r nm d st) {rs : Record}
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ [])
    {kr k z dd : ℕ} (htx : r.m2Tx d = .readout kr k z dd) :
    ∀ f ∈ rs.faces, ∀ its ∈ f.2.1,
      AbsorbSegs (2 * (r.m2RotView ops d).keyBound) kr ((r.m2RotView ops d).m2Wy d).2 z its := by
  have facts' := facts
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := facts'
  obtain ⟨hg, -, -, hk, -⟩ := m2RotView_data ops facts
  obtain ⟨hz, hra, hfz, htxv, htx'v, hsi⟩ := m2RotView_parts ops facts
  have hnd : ((rs.faces.flatMap fun f => f.2.1).flatten.map RItem.kside).Nodup := by
    rw [← allItems_eq_flatten, m2Subdiv_allItems_ks ops facts hs hps]; exact R.m2Pre_ks_nodup hu hD hI
  rw [hk]
  set Y := ((r.m2RotView ops d).m2Wy d).2 with hY
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set Lb := r.graph.L (r.graph.R (r.m2z d)) with hLbd
  set rc := r.graph.R (r.graph.L (r.m2z d)) with hrcd
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  have hraw : ∀ f i, (r.m2RotView ops d).m2RawE d f i = m2Entry (fun j => (faceItems f j).map relab) Lb rc
      (r.m2Ra d) na nc (intervalItems (r.m2Fz d)) (2 * r.keyBound) Y i := by
    intro f i
    unfold Record.m2RawE
    rw [hg, hz, hra, hk, htxv, htx'v, hsi, hfz]
  have hkeepV : ∀ i, (r.m2RotView ops d).graph.m2Keep ((r.m2RotView ops d).m2z d) i = r.graph.m2Keep (r.m2z d) i := by
    intro i; rw [hg, hz]
  obtain ⟨f₀, hf₀, hra₀⟩ := R.ra_face hu
  obtain ⟨f, hf, hfl, hfi⟩ := m2RotView_face_of ops facts hf₀
  have hi' : r.m2Ra d ∈ f.1.filter (r.graph.m2Keep (r.m2z d)) := by
    rw [hfl]; exact List.mem_filter.mpr ⟨hra₀, R.ra_keep hu⟩
  have hN := m2Subdiv_entry_mem hs hps hf (List.mem_filter.mp hi').1 (by rw [hkeepV]; exact R.ra_keep hu)
  rw [hraw] at hN
  obtain ⟨hLb, hR'⟩ := R.ra_absorb hu hI.toCore hD hf₀ hra₀ htx
  rw [← hfi, List.map_drop] at hR'
  have hn : na ≤ ((faceItems f (r.m2Ra d)).map relab).length := by
    by_contra hlt
    rw [List.drop_eq_nil_of_le (le_of_lt (not_le.mp hlt))] at hR'
    simp at hR'
  rw [m2Entry_ra_eq_Lb hLb hn, hR'] at hN
  have e₁ : ((faceItems f (r.m2Ra d)).map relab).take na ++ intervalItems (r.m2Fz d) ++
      [⟨2 * r.keyBound, some false, Y⟩] ++ ([⟨kr, none, z⟩] ++ ⟨2 * r.keyBound, some true, Y⟩ ::
        ((faceItems f rc).map relab).drop nc) =
      (((faceItems f (r.m2Ra d)).map relab).take na ++ intervalItems (r.m2Fz d)) ++
        ⟨2 * r.keyBound, some false, Y⟩ :: ⟨kr, none, z⟩ :: ⟨2 * r.keyBound, some true, Y⟩ ::
          ((faceItems f rc).map relab).drop nc := by simp
  rw [e₁] at hN
  intro F hF its hits
  exact absorbSegs_of_group hnd hN rfl (List.mem_flatMap.mpr ⟨F, hF, hits⟩)

end SymPlGH.Paper.Section14Record
