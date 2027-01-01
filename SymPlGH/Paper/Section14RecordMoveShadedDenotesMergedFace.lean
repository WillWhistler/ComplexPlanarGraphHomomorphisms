module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedEntries

/-!
# The entries of the merged face after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

The darts of the merged face of the record are, through the enumeration, the runs `w₁ L₁` and `w₂ L₂` of the two
faces across the bigon, all white and surviving the move (`SbAt.merged_darts`, `SbAt.merged_surv`); after the move
they are listed by the merged face of the record after the move (`SbAt.merged_dartsOf`). When the cleaning leaves on
the merged face the legs of the closings' reading, every dart of the merged face of the state after the move, with
the dart before it, reads the legs of the corresponding entry of the merged face of the record after the move
(`SbAt.merged_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

theorem dartsOf_dropLast_sb {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) :
    ∀ l : List ℕ, (∀ i ∈ l, i < m) → dartsOf e l.dropLast = (dartsOf e l).dropLast
  | [], _ => rfl
  | [a], h => by
    have ha := h a List.mem_cons_self
    simp [dartsOf, ha]
  | a :: b :: l, h => by
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := dartsOf_dropLast_sb e (b :: l) fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [List.dropLast_cons_cons]
    show (dartsOf e (a :: (b :: l).dropLast)) = (dartsOf e (a :: b :: l)).dropLast
    simp only [dartsOf, List.filterMap_cons, ha, hb, dif_pos] at ih ⊢
    rw [ih, List.dropLast_cons_cons]

theorem dartsOf_append_sb {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l l' : List ℕ) :
    dartsOf e (l ++ l') = dartsOf e l ++ dartsOf e l' := List.filterMap_append

/-- **The reading left by the closings** is the reading without the items of the removed crossings. -/
theorem stubCloses_snd_sb (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (a n : ℕ),
      (stubCloses ws l its a n).2.1 = its.filter fun it => decide (it.key ∉ l.map Prod.fst)
  | [], its, a, n => by simp [stubCloses]
  | (key, p, b) :: rest, its, a, n => by
    show (stubCloses ws rest (its.filter fun it => decide (it.key ≠ key)) n (n + 1)).2.1 = _
    rw [stubCloses_snd_sb ws rest, List.filter_filter]
    refine List.filter_congr fun it _ => ?_
    by_cases h₁ : it.key = key <;> simp [h₁]

theorem sbCl_snd_sb (r : Record) (d : ℕ) :
    (r.sbCl d).2.1 = (r.sbReading₀ d).filter fun it => decide (it.key ∉ r.sbStubKeys d) :=
  stubCloses_snd_sb _ _ _ _ _

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The darts of the merged face**: through the enumeration, the runs of the two faces across the bigon; each dart
lies on one of them, is neither corner of the bigon and is white. -/
theorem merged_darts (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) :
    dartsOf e (r.sbMdarts d) = k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂ ∧
      ∀ x ∈ k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂,
        ((e x).val ∈ (r.sbF₁ d).1 ∨ (e x).val ∈ (r.sbF₂ d).1) ∧ x ≠ st.S.right e₀ ∧
          x ≠ st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ∧ st.C.faceColour x = false := by
  have C := h.bigonCorners hv
  have he : k.pl.e₁ = e₀ := C.he
  obtain ⟨hQv, hPv⟩ := h.corner_vals
  set pl := k.pl with hpl
  set re₁ := st.S.right e₀ with hre₁
  set re₂ := st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) with hre₂
  have hr₁ : ((st.liftAt c).bbNorm e₀).bbRe₁ pl = re₁ := by
    show st.S.right pl.e₁ = _; rw [he]
  have hr₂ : ((st.liftAt c).bbNorm e₀).bbRe₂ pl = re₂ := by
    show st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S pl.e₁) = _; rw [he]
  have F₁ := C.face₁
  have F₂ := C.face₂
  rw [hr₁] at F₁
  rw [hr₂] at F₂
  have hcyc₁ : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) (pl.w₁ :: pl.L₁ ++ [re₁]) := by
    obtain ⟨-, -, -, -, hc⟩ := F₁; exact hc
  have hcyc₂ : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) (pl.w₂ :: pl.L₂ ++ [re₂]) := by
    obtain ⟨-, -, -, -, hc⟩ := F₂; exact hc
  obtain ⟨f₁, hf₁, hF₁, hD₁, ⟨fds₁, -, -, -, hwh₁, j₁, hrot₁⟩, -⟩ := h.across_data F₁ hQv
  obtain ⟨f₂, hf₂, hF₂, hD₂, ⟨fds₂, -, -, -, hwh₂, j₂, hrot₂⟩, -⟩ := h.across_data F₂ hPv
  have hmem₁ : ∀ x ∈ pl.w₁ :: pl.L₁ ++ [re₁], (e x).val ∈ (r.sbF₁ d).1 := by
    intro x hx
    rw [← hD₁] at hx
    have := mem_face_of_dartsOf e hx
    rw [show r.sbF₁ d = f₁ from hF₁]
    exact List.mem_rotate.mp this
  have hmem₂ : ∀ x ∈ pl.w₂ :: pl.L₂ ++ [re₂], (e x).val ∈ (r.sbF₂ d).1 := by
    intro x hx
    rw [← hD₂] at hx
    have := mem_face_of_dartsOf e hx
    rw [show r.sbF₂ d = f₂ from hF₂]
    exact List.mem_rotate.mp this
  have hdisj : ∀ x ∈ pl.w₁ :: pl.L₁ ++ [re₁], x ∉ pl.w₂ :: pl.L₂ ++ [re₂] := fun x h₁ h₂ =>
    h.faceShape.ne (sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) h.faceShape.i₁_lt
      h.faceShape.i₂_lt (hmem₁ x h₁) (hmem₂ x h₂))
  have hq₁ : re₁ ∉ pl.w₁ :: pl.L₁ := fun hm => by
    have := (List.nodup_append.mp hcyc₁.2.1).2.2 _ hm _ (List.mem_singleton_self _); exact this rfl
  have hq₂ : re₂ ∉ pl.w₂ :: pl.L₂ := fun hm => by
    have := (List.nodup_append.mp hcyc₂.2.1).2.2 _ hm _ (List.mem_singleton_self _); exact this rfl
  have hwh₁' : ∀ x ∈ pl.w₁ :: pl.L₁ ++ [re₁], st.C.faceColour x = false := fun x hx =>
    hwh₁ x (by rw [hrot₁] at hx; exact List.mem_rotate.mp hx)
  have hwh₂' : ∀ x ∈ pl.w₂ :: pl.L₂ ++ [re₂], st.C.faceColour x = false := fun x hx =>
    hwh₂ x (by rw [hrot₂] at hx; exact List.mem_rotate.mp hx)
  have hlt₁ : ∀ i ∈ (r.sbG₁ d).1, i < r.graph.count := by
    intro i hi
    unfold Record.sbG₁ at hi
    rw [show r.sbF₁ d = f₁ from hF₁] at hi
    exact h.run.facesNodup.2.1 f₁ hf₁ i (List.mem_rotate.mp hi)
  have hlt₂ : ∀ i ∈ (r.sbG₂ d).1, i < r.graph.count := by
    intro i hi
    unfold Record.sbG₂ at hi
    rw [show r.sbF₂ d = f₂ from hF₂] at hi
    exact h.run.facesNodup.2.1 f₂ hf₂ i (List.mem_rotate.mp hi)
  have hG₁ : r.sbG₁ d = endAt r.program f₁ (r.graph.sbQ d) := by
    unfold Record.sbG₁; rw [show r.sbF₁ d = f₁ from hF₁]
  have hG₂ : r.sbG₂ d = endAt r.program f₂ (r.graph.sbP d) := by
    unfold Record.sbG₂; rw [show r.sbF₂ d = f₂ from hF₂]
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Record.sbMdarts
    rw [dartsOf_append_sb, dartsOf_dropLast_sb e _ hlt₁, dartsOf_dropLast_sb e _ hlt₂, hG₁, hG₂, hD₁, hD₂,
      List.dropLast_concat, List.dropLast_concat]
  · rcases List.mem_append.mp (show x ∈ (pl.w₁ :: pl.L₁) ++ (pl.w₂ :: pl.L₂) from hx) with hx | hx
    · have hx' : x ∈ pl.w₁ :: pl.L₁ ++ [re₁] := List.mem_append_left _ hx
      refine ⟨.inl (hmem₁ x hx'), fun he' => hq₁ (he' ▸ hx), fun he' => hdisj x hx' ?_, hwh₁' x hx'⟩
      rw [he']; exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hx' : x ∈ pl.w₂ :: pl.L₂ ++ [re₂] := List.mem_append_left _ hx
      refine ⟨.inr (hmem₂ x hx'), fun he' => hdisj re₁ (List.mem_append_right _ (List.mem_singleton_self _))
        (he' ▸ hx'), fun he' => hq₂ (he' ▸ hx), hwh₂' x hx'⟩

/-- **The darts of the merged face survive the move.** -/
theorem merged_keep (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) :
    ∀ x ∈ k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂, ubKeep r.graph d (e x) = true := by
  intro x hx
  obtain ⟨hf, hx₁, hx₂, -⟩ := (h.merged_darts hv).2 x hx
  obtain ⟨hQv, hPv⟩ := h.corner_vals
  have hne : ∀ y : D, x ≠ y → (e x).val ≠ (e y).val := fun y hxy h' => hxy (e.injective (Fin.ext h'))
  obtain ⟨h₁, h₂⟩ := h.faces_mem
  have hout : (e x).val ≠ d ∧ (e x).val ≠ r.graph.F d := by
    rcases hf with hf | hf
    · exact ⟨fun e' => (h.faceShape.bigon_out _ h₁).1 (e' ▸ hf),
        fun e' => (h.faceShape.bigon_out _ h₁).2 (e' ▸ hf)⟩
    · exact ⟨fun e' => (h.faceShape.bigon_out _ h₂).1 (e' ▸ hf),
        fun e' => (h.faceShape.bigon_out _ h₂).2 (e' ▸ hf)⟩
  exact sb_keep_away h.faceShape.FF hout.1 hout.2 (by rw [← hQv]; exact hne _ hx₁) (by rw [← hPv]; exact hne _ hx₂)

/-- **The darts of the merged face survive the move**, as darts after the move. -/
theorem merged_surv (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) :
    ∀ x ∈ k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂, ∃ z, (k.move₁.cut k.S₀.C).flag z = x := fun x hx =>
  (SBCase.Valid.keep_iff hv h.den h.dart h.faceShape.FF x).2 (h.merged_keep hv x hx)

/-- **The merged face of the record after the move lists the darts of the merged face of the state after the
move.** -/
theorem merged_dartsOf (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) :
    dartsOf e' (r.sbMergedF d ops).1 =
      pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) := by
  obtain ⟨hD, -⟩ := h.merged_darts hv
  have hkeep := SBCase.Valid.keep_iff hv h.den h.dart h.faceShape.FF
  have hval := dartsOf_val_norm e (r.sbMdarts d) (by
    intro i hi
    unfold Record.sbMdarts at hi
    rcases List.mem_append.mp hi with hi | hi
    · have := List.dropLast_subset _ hi
      unfold Record.sbG₁ at this
      exact h.run.facesNodup.2.1 _ h.faces_mem.1 i (List.mem_rotate.mp this)
    · have := List.dropLast_subset _ hi
      unfold Record.sbG₂ at this
      exact h.run.facesNodup.2.1 _ h.faces_mem.2 i (List.mem_rotate.mp this))
  rw [hD] at hval
  have hdarts : ∀ i ∈ r.sbMdarts d, i < r.graph.count ∧ ubKeep r.graph d i = true := by
    intro i hi
    rw [← hval] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact ⟨(e x).isLt, h.merged_keep hv x hx⟩
  have hLD := dartsOf_rank e e' (k.move₁.cut k.S₀.C).flag (rankBelow (ubKeep r.graph d)) he' (ubKeep r.graph d)
    hkeep (r.sbMdarts d) hdarts
  rw [hD] at hLD
  have hL'map := pullList_map_of_surv (k.move₁.cut k.S₀.C).flag (h.merged_surv hv)
  rw [← hL'map] at hLD
  exact List.map_injective_iff.mpr (k.move₁.cut k.S₀.C).flag.injective hLD

/-- **The merged face after the shaded bigon, entry by entry**: when the cleaning leaves on the merged face the legs
of its reading after the black bigon without the legs of the closings, every dart of the merged face of the state
after the move, with the dart before it, reads the legs of the corresponding entry of the merged face of the record
after the move with its forms. -/
theorem merged_entries (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen)
    (H : SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl))
    (hLm : pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) ∈
      (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces)
    (hFL : itemLegs ((k.final Kt).deco.reading
        (pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂))) =
      readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbCl d).2.1) :
    List.Forall₂ (fun (ww : k.Dart × k.Dart) (its : List RItem) =>
        (k.final Kt).frame.dc.entry ww.1 ww.2 =
          (readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) its).map Sum.inl)
      ((pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂)).zip
        ((pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂)).rotate
          ((pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂)).length - 1)))
      (r.sbMergedF d ops).2.1 := by
  set K' := k.move₁.cut k.S₀.C with hK'
  set Wm := k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂ with hWm
  set Lm := pullList K'.flag Wm with hLmdef
  set nm' := sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  set CN := closeNames (r.sb d).program nm' (NormStep.stubs (r.sbParts d).steps) with hCNdef
  set pre := (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast)
    with hpre
  have C := h.bigonCorners hv
  have hLmap : Lm.map K'.flag = Wm := pullList_map_of_surv _ (h.merged_surv hv)
  obtain ⟨-, hWd⟩ := h.merged_darts hv
  -- the colours and the invariants after the move
  have hUs := SBCase.Valid.strip_uinv laws h.uinv h.pieces h.spot h.bigon h.black hv
  have hUf := (hv.final_spec laws h.uinv h.pieces h.spot h.bigon h.black).1
  have hcolF : ∀ y, (k.final Kt).C.faceColour y = st.C.faceColour (K'.flag y) := final_colour hv
  have hcolS : ∀ y, (k.next Kt).strip.C.faceColour y = st.C.faceColour (K'.flag y) := fun y => by
    rw [← hcolF]; exact ((clean₃_kept Kt (k.next Kt).strip).2.2.2.2.2.2.2 y).symm
  have hwhite : ∀ z ∈ Lm, st.C.faceColour (K'.flag z) = false := fun z hz =>
    (hWd _ ((mem_pullList K'.flag).mp hz)).2.2.2
  -- the pairs, carried along the cut
  have hpairs : (Lm.zip (Lm.rotate (Lm.length - 1))).map (Prod.map K'.flag K'.flag) =
      Wm.zip (Wm.rotate (Wm.length - 1)) := by
    have hlen : Lm.length = Wm.length := by rw [← hLmap, List.length_map]
    rw [zip_rotate_map_sb, hLmap, hlen]
  have hP := h.merged_pre_pairs hv H
  rw [← hpairs, List.forall₂_map_left_iff] at hP
  have hzw : ∀ pr ∈ Lm.zip (Lm.rotate (Lm.length - 1)), pr.2 ∈ Lm := fun pr hpr =>
    List.mem_rotate.mp (List.of_mem_zip hpr).2
  -- the entries of the stripped state are legs
  have hlegsS : ∀ pr ∈ Lm.zip (Lm.rotate (Lm.length - 1)),
      ∀ x ∈ (k.next Kt).strip.deco.entry pr.1 pr.2, ∃ n, x = Sum.inl n := by
    intro pr hpr x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
    · refine hUs.seg_legs _ ?_ x hx
      show (k.next Kt).strip.black ((k.next Kt).strip.S.right pr.2) = false
      rw [OState.black_right, hcolS]; exact hwhite _ (hzw pr hpr)
  have hlegsF : ∀ pr ∈ Lm.zip (Lm.rotate (Lm.length - 1)),
      ∀ x ∈ (k.final Kt).deco.entry pr.1 pr.2, ∃ n, x = Sum.inl n := by
    intro pr hpr x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
    · refine hUf.seg_legs _ ?_ x hx
      show (k.final Kt).black ((k.final Kt).S.right pr.2) = false
      rw [OState.black_right, hcolF]; exact hwhite _ (hzw pr hpr)
  -- the reading of the stripped state is the merged reading before the normal forms
  have hrdS : (k.next Kt).strip.frame.dc.reading Lm =
      (readingLegs (r.sb d).program nm' (r.sbReading₀ d)).map Sum.inl := by
    have hent : List.Forall₂ (fun (ww : k.Dart × k.Dart) (its : List RItem) =>
        (k.next Kt).strip.frame.dc.entry ww.1 ww.2 = (readingLegs (r.sb d).program nm' its).map Sum.inl)
        (Lm.zip (Lm.rotate (Lm.length - 1))) (pre.map fun E => E.map (r.sbRR d)) := by
      rw [List.forall₂_map_right_iff]
      refine (forall₂_and_mem_sb hP).imp fun pr E ⟨hE, hpr, _⟩ => ?_
      show (k.next Kt).strip.deco.entry pr.1 pr.2 = _
      rw [SymPlGH.Decision.Even.Open.eq_map_inl_of_legs (hlegsS pr hpr)]
      exact congrArg (List.map Sum.inl) (hE pr.1 pr.2 rfl rfl)
    rw [reading_of_entries _ _ _ hent]
    rfl
  have hnd : (itemLegs ((k.next Kt).strip.deco.reading Lm)).Nodup := uinv_reading_legs_nodup hUs hLm
  have hSL : itemLegs ((k.next Kt).strip.deco.reading Lm) = readingLegs (r.sb d).program nm' (r.sbReading₀ d) := by
    show itemLegs ((k.next Kt).strip.frame.dc.reading Lm) = _
    rw [hrdS, itemLegs_map_inl]
  have hnd₀ : (readingLegs (r.sb d).program nm' (r.sbReading₀ d)).Nodup := by
    rw [← hSL]; exact hnd
  have hCN : itemLegs ((k.final Kt).deco.reading Lm) = (itemLegs ((k.next Kt).strip.deco.reading Lm)).filter
      fun n => decide (n ∉ CN) := by
    rw [hFL, sbCl_snd_sb, sb_filter_legs (r.sb d).program nm' h.blocks hnd₀ _ (fun _ hit => hit), hSL]
  -- the fringes kept by the cleaning
  have hfr : ∀ x, ((k.next Kt).strip.clean₃ Kt).fringes x = (k.next Kt).strip.fringes x := fun x => by
    have h₁ := SBCase.Valid.final_fringes hv h.den h.run h.uinv h.clean x
    have h₂ : (k.next Kt).strip.fringes x = st.fringes (K'.flag x) := by cases hv <;> rfl
    exact h₁.trans h₂.symm
  have hcl := clean_entries_filter Kt (k.next Kt).strip hfr hnd _ hCN
  have hok := C.entries_ok h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR
  -- the entries of the merged face of the record after the move
  have hM : (r.sbMergedF d ops).2.1 = pre.map fun E =>
      (NormStep.applyAll (r.sbParts d).steps (E.map (r.sbRR d))).filter fun it => decide (it.key ∉ r.sbStubKeys d) := by
    show ((r.sbMents d).map fun e => e.filter fun it =>
      decide (it.key ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst)) = _
    unfold Record.sbMents
    rw [List.map_map]
    rfl
  rw [hM, List.forall₂_map_right_iff]
  refine (forall₂_and_mem_sb hP).imp fun pr E ⟨hE, hpr, hEm⟩ => ?_
  have hEr : ∀ it ∈ E.map (r.sbRR d), it ∈ r.sbReading₀ d := fun it hit => by
    unfold Record.sbReading₀ Record.faceReading
    exact List.mem_flatten.mpr ⟨E.map (r.sbRR d), List.mem_reverse.mpr (List.mem_map_of_mem hEm), hit⟩
  have hallF : ∀ it ∈ (NormStep.applyAll (r.sbParts d).steps (E.map (r.sbRR d))).filter
      (fun it => decide (it.key ∉ r.sbStubKeys d)), it ∈ (r.sb d).allItems := by
    intro it hit
    refine List.mem_flatMap.mpr ⟨r.sbMerged d, Record.sb_merged_mem r d, List.mem_flatten.mpr ⟨_, ?_, hit⟩⟩
    show _ ∈ (r.sbMents d).map _
    unfold Record.sbMents
    rw [List.map_map]
    exact List.mem_map_of_mem hEm
  show (k.final Kt).deco.entry pr.1 pr.2 = _
  rw [SymPlGH.Decision.Even.Open.eq_map_inl_of_legs (hlegsF pr hpr)]
  refine congrArg (List.map Sum.inl) ?_
  show itemLegs (((k.next Kt).strip.clean₃ Kt).deco.entry pr.1 pr.2) = _
  rw [hcl pr hpr, hE pr.1 pr.2 rfl rfl,
    ← sb_filter_legs (r.sb d).program nm' h.blocks hnd₀ _ hEr,
    ← Record.sb_entry_steps_legs_off h.run d h.shape nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (hok E hEm),
    sb_legs_extend h.run h.shape nm' (ws' := (r.sbF d ops).program) (Record.sbF_program r d ops |>.imp fun _ h' => by exact h'.1) hallF]

end SbAt

end SymPlGH.Paper.Section14Record
