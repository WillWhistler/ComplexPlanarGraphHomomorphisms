module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedAvoid

/-!
# The entries of the merged face before the normal forms (Lemma 14.9(a), proof of Lemma 14.23)

Each dart of the merged face of the state after the black bigon, the marks stripped, with the dart before it, reads
the legs that the corresponding entry of the merged face of the record before the normal forms reads, re-keyed, under
the naming after the move (`SbAt.merged_pre_pairs`): an entry away from the two new entries is an old entry of a face
across the bigon; the new entry of `w₁` reads the old entry of `w₁`, the graft at `P_x` and the old corner of `x` in
`W₂`, and that of `w₂` likewise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- A member of the middle of a list is at an inner place. -/
theorem mem_mid_sb {α : Type} {L : List α} {x : α} (h : x ∈ (L.drop 1).dropLast) :
    ∃ i, ∃ hi : i < L.length, 0 < i ∧ i + 1 < L.length ∧ L[i] = x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  have hj' : j + 1 < L.length - 1 := by simp at hj; omega
  refine ⟨j + 1, by omega, by omega, by omega, ?_⟩
  simp [List.getElem_dropLast, List.getElem_drop]

/-- **The data of a face across the bigon listed to end at its corner**: the record's face so listed, its darts and
entries matched dart by dart, its first and last entries and the middle ones, and its darts on the face of the
record. -/
theorem across_data (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {L : List D} {w q : D}
    (hF : SbFace K r nm e st (w :: L ++ [q])) {X : ℕ} (hXq : (e q).val = X) :
    ∃ f ∈ r.faces, r.faces.getD (faceOf r X) ([], [], 0) = f ∧
      dartsOf e (endAt r.program f X).1 = w :: L ++ [q] ∧
      (∃ fds R rd, FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd ∧ (∀ x ∈ fds, st.C.faceColour x = false)
        ∧ ∃ j, w :: L ++ [q] = fds.rotate j) ∧
      ∃ t₀ T₁ t₁, (endAt r.program f X).2.1 = t₀ :: (T₁ ++ [t₁]) ∧
        st.frame.dc.entry w q = (readingLegs r.program nm t₀).map Sum.inl ∧
        List.Forall₂ (fun (ww : D × D) (its : List RItem) =>
          st.frame.dc.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl) (L.zip (w :: L).dropLast) T₁ ∧
        st.frame.dc.entry q ((w :: L).getLast (List.cons_ne_nil w L)) = (readingLegs r.program nm t₁).map Sum.inl := by
  obtain ⟨W, ⟨j, hW⟩, ⟨f, hf, R, rd, hm⟩, hwh, -⟩ := hF
  have hl : (w :: L ++ [q]).getLast? = some q := List.getLast?_concat
  obtain ⟨hF', -⟩ := fm_endAt h.den h.run hf hm ⟨j, hW⟩ hl
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => h.run.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp h.run.facesNodup.1).1 f hf
  have hlen : f.2.1.length = f.1.length := h.run.facesNodup.2.2 f hf
  obtain ⟨hD, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program ⟨j, hW⟩ hl
  rw [zip_rotate_one_sb] at hent
  obtain ⟨t₀, T₁, t₁, hT, h₀, hM, h₁⟩ := forall₂_one_split_sb hent
  subst hXq
  exact ⟨f, hf, hF', hD, ⟨W, R, rd, hm, hwh, j, hW⟩, t₀, T₁, t₁, hT, h₀, hM, h₁⟩

/-- The legs of an entry: the fringe of the edge, then the corner before the dart. -/
theorem itemLegs_entry_sb {E : Type} [Fintype E] [DecidableEq E] (t : OState E) (u u' : E) :
    itemLegs (t.frame.dc.entry u u') = t.deco.fringeLegs (t.S.right u) ++ itemLegs (t.seg (t.S.right u')) := by
  show itemLegs ((t.deco.fringeLegs (t.S.right u)).map Sum.inl ++ t.seg (t.S.right u')) = _
  rw [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]

/-- The darts of a face listed to end at a dart, by their numbers. -/
theorem endAt_darts_sb (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {X : ℕ} {W : List D} (hD : dartsOf e (endAt r.program f X).1 = W) :
    (endAt r.program f X).1 = W.map fun x => (e x).val := by
  rw [← hD]
  refine (dartsOf_val_norm e _ fun i hi => h.run.facesNodup.2.1 f hf i ?_).symm
  exact List.mem_rotate.mp hi

/-- **The middle entries of a face across the bigon keep their legs**: after the black bigon with the marks stripped,
each such dart with the dart before it reads the legs its entry, re-keyed, reads under the naming after the move. -/
theorem mid_pairs (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {w q : D} {L : List D} {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {X : ℕ} (hD : dartsOf e (endAt r.program f X).1 = w :: L ++ [q])
    {fds : List D} {R : List ℕ → ℂ} {rd : List (ℕ ⊕ ℕ)}
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd) (hwh : ∀ x ∈ fds, st.C.faceColour x = false)
    (hcyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) (w :: L ++ [q]))
    {t₀ t₁ : List RItem} {T₁ : List (List RItem)} (hT : (endAt r.program f X).2.1 = t₀ :: (T₁ ++ [t₁]))
    (hM : List.Forall₂ (fun (ww : D × D) (its : List RItem) =>
      st.frame.dc.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl) (L.zip (w :: L).dropLast) T₁)
    (hL : ∀ u ∈ L, u ≠ st.S.right e₀ ∧ u ≠ st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) :
    List.Forall₂ (fun (uu : D × D) (E : List RItem) => ∀ z z' : k.Dart, (k.move₁.cut k.S₀.C).flag z = uu.1 →
        (k.move₁.cut k.S₀.C).flag z' = uu.2 →
        itemLegs ((k.next Kt).strip.deco.entry z z') =
          readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (E.map (r.sbRR d)))
      (L.zip (w :: L).dropLast) T₁ := by
  have he : k.pl.e₁ = e₀ := (h.bigonCorners hv).he
  obtain ⟨hS, -, -, -⟩ := SBCase.Valid.base hv
  obtain ⟨hQv, hPv⟩ := h.corner_vals
  have hH₁ : k.S₀.bbH₁ k.pl = st.S.left⁻¹ (st.S.right e₀) := by
    show k.S₀.S.left⁻¹ (k.S₀.S.right k.pl.e₁) = _; rw [hS, he]
  have hH₂ : k.S₀.bbH₂ k.pl = st.S.left⁻¹ (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) := by
    show k.S₀.S.left⁻¹ (k.S₀.S.right (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁)) = _; rw [hS, he]
  have hseg : ∀ x, itemLegs (k.S₀.seg x) = itemLegs (st.seg x) := by
    intro x
    have : k.S₀.seg = (st.liftAt c).seg := by cases hv <;> rfl
    rw [this]; exact itemLegs_liftSeg_sb st c x
  have hlen : f.2.1.length = f.1.length := h.run.facesNodup.2.2 f hf
  have hDv := endAt_darts_sb h hf hD
  have hWl : (endAt r.program f X).2.1.length = (w :: L ++ [q]).length := by
    have h1 : (endAt r.program f X).1.length = (w :: L ++ [q]).length := by rw [hDv, List.length_map]
    simp only [endAt, List.length_rotate] at h1 ⊢; omega
  refine (forall₂_and_mem_sb hM).imp fun pr E ⟨hR, hpr, hE⟩ => ?_
  intro z z' hz hz'
  rw [SBCase.Valid.strip_entry_legs h.uinv h.pieces h.spot h.bigon h.black hv, hz, hz']
  have hpr' : pr ∈ (w :: L ++ [q]).zip ((w :: L ++ [q]).rotate ((w :: L ++ [q]).length - 1)) := by
    rw [zip_rotate_one_sb]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hpr)
  have hpred := cycle_pairs_pred_sb hcyc pr hpr'
  have hu : pr.1 ∈ L := (List.of_mem_zip hpr).1
  have n₁ : st.S.right pr.2 ≠ k.S₀.bbH₁ k.pl := by
    intro he'
    apply (hL _ hu).1
    rw [← hpred]
    show st.S.left (st.S.right pr.2) = _
    rw [he', hH₁]; simp
  have n₂ : st.S.right pr.2 ≠ k.S₀.bbH₂ k.pl := by
    intro he'
    apply (hL _ hu).2
    rw [← hpred]
    show st.S.left (st.S.right pr.2) = _
    rw [he', hH₂]; simp
  rw [bbSeg_off' _ _ n₁ n₂, hseg]
  have hR' := congrArg itemLegs hR
  rw [itemLegs_entry_sb, itemLegs_map_inl] at hR'
  rw [hR']
  -- the old legs
  have hET : E ∈ ((endAt r.program f X).2.1.drop 1).dropLast := by rw [hT]; simpa using hE
  have hall : ∀ it ∈ E, it ∈ r.allItems := fun it hit =>
    mem_allItems_of_endAt hf r.program X (List.mem_flatten.mpr ⟨E,
      List.mem_of_mem_drop (List.dropLast_subset _ hET), hit⟩)
  refine (sb_old_legs h.run d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy E hall fun n hn => ?_).symm
  obtain ⟨i, hi, hi₀, hi₁, rfl⟩ := mem_mid_sb hET
  have hiW : i < (w :: L ++ [q]).length := by omega
  have hdart : (endAt r.program f X).1[i]'(by simp only [endAt, List.length_rotate] at hi ⊢; omega) =
      (e ((w :: L ++ [q])[i])).val := by
    simp only [hDv, List.getElem_map]
  have hmemL : (w :: L ++ [q])[i] ∈ L := by
    have hl2 : (endAt r.program f X).2.1.length = L.length + 2 := by rw [hWl]; simp
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hiL : i' < L.length := by omega
    have : (w :: L ++ [q])[i' + 1] = L[i'] := by
      show (w :: (L ++ [q]))[i' + 1] = _
      rw [List.getElem_cons_succ, List.getElem_append_left hiL]
    rw [this]; exact List.getElem_mem _
  obtain ⟨hx₁, hx₂⟩ := hL _ hmemL
  have hne : ∀ y : D, (w :: L ++ [q])[i] ≠ y → (e ((w :: L ++ [q])[i])).val ≠ (e y).val := fun y hy h' =>
    hy (e.injective (Fin.ext h'))
  refine (sb_endAt_avoid h.den h.uinv h.run h.stage h.shape h.faceShape h.lt h.F_lt h.RR hf hm hwh r.program X hi).2
    ?_ ?_ n hn
  · rw [hdart, ← hQv]; exact hne _ hx₁
  · rw [hdart, ← hPv]; exact hne _ hx₂

/-- **The merged face after the black bigon, the marks stripped, entry by entry**: each dart of the merged face
with the dart before it reads the legs that the corresponding entry of the merged face of the record before the normal
forms, re-keyed, reads under the naming after the move. -/
theorem merged_pre_pairs (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k)
    (H : SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl)) :
    List.Forall₂ (fun (uu : D × D) (E : List RItem) => ∀ z z' : k.Dart, (k.move₁.cut k.S₀.C).flag z = uu.1 →
        (k.move₁.cut k.S₀.C).flag z' = uu.2 →
        itemLegs ((k.next Kt).strip.deco.entry z z') =
          readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (E.map (r.sbRR d)))
      ((k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂).zip
        ((k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂).rotate ((k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂).length - 1)))
      ((r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast)) := by
  have C := h.bigonCorners hv
  have he : k.pl.e₁ = e₀ := C.he
  obtain ⟨hS, -, -, -⟩ := SBCase.Valid.base hv
  obtain ⟨hQv, hPv⟩ := h.corner_vals
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => h.den.2.1.2.1 z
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
  obtain ⟨f₁, hf₁, hF₁, hD₁, ⟨fds₁, R₁, rd₁, hm₁, hwh₁, hrot₁⟩, t₀, T₁, t₁, hT₁, h₀₁, hM₁, h₁₁⟩ := h.across_data F₁ hQv
  obtain ⟨f₂, hf₂, hF₂, hD₂, ⟨fds₂, R₂, rd₂, hm₂, hwh₂, hrot₂⟩, s₀, T₂, s₁, hT₂, h₀₂, hM₂, h₁₂⟩ := h.across_data F₂ hPv
  have hG₁ : r.sbG₁ d = endAt r.program f₁ (r.graph.sbQ d) := by
    unfold Record.sbG₁; rw [show r.sbF₁ d = f₁ from hF₁]
  have hG₂ : r.sbG₂ d = endAt r.program f₂ (r.graph.sbP d) := by
    unfold Record.sbG₂; rw [show r.sbF₂ d = f₂ from hF₂]
  -- the darts of the two faces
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
  have hnd₁ := hcyc₁.2.1
  have hnd₂ := hcyc₂.2.1
  have hq₁ : re₁ ∉ pl.w₁ :: pl.L₁ := fun hm => by
    have := (List.nodup_append.mp hnd₁).2.2 _ hm _ (List.mem_singleton_self _); exact this rfl
  have hq₂ : re₂ ∉ pl.w₂ :: pl.L₂ := fun hm => by
    have := (List.nodup_append.mp hnd₂).2.2 _ hm _ (List.mem_singleton_self _); exact this rfl
  have hre₂W₂ : re₂ ∈ pl.w₂ :: pl.L₂ ++ [re₂] := List.mem_append_right _ (List.mem_singleton_self _)
  have hre₁W₁ : re₁ ∈ pl.w₁ :: pl.L₁ ++ [re₁] := List.mem_append_right _ (List.mem_singleton_self _)
  have hL₁ : ∀ u ∈ pl.L₁, u ≠ re₁ ∧ u ≠ re₂ := fun u hu =>
    ⟨fun he' => hq₁ (he' ▸ List.mem_cons_of_mem _ hu),
     fun he' => hdisj u (List.mem_append_left _ (List.mem_cons_of_mem _ hu)) (he' ▸ hre₂W₂)⟩
  have hL₂ : ∀ u ∈ pl.L₂, u ≠ re₁ ∧ u ≠ re₂ := fun u hu =>
    ⟨fun he' => hdisj re₁ hre₁W₁ (he' ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hu)),
     fun he' => hq₂ (he' ▸ List.mem_cons_of_mem _ hu)⟩
  -- the corners of the bigon and the old corners
  have hH₁ : k.S₀.bbH₁ pl = st.S.left⁻¹ re₁ := by
    show k.S₀.S.left⁻¹ (k.S₀.S.right pl.e₁) = _; rw [hS, he]
  have hH₂ : k.S₀.bbH₂ pl = st.S.left⁻¹ re₂ := by
    show k.S₀.S.left⁻¹ (k.S₀.S.right (SymPlGH.Decision.Even.Open.facePerm k.S₀.S pl.e₁)) = _; rw [hS, he]
  have hE₂ : k.S₀.bbE₂ pl = SymPlGH.Decision.Even.Open.facePerm st.S e₀ := by
    show SymPlGH.Decision.Even.Open.facePerm k.S₀.S pl.e₁ = _; rw [hS, he]
  have hseg : ∀ x, itemLegs (k.S₀.seg x) = itemLegs (st.seg x) := by
    intro x
    have : k.S₀.seg = (st.liftAt c).seg := by cases hv <;> rfl
    rw [this]; exact itemLegs_liftSeg_sb st c x
  have hlY : st.S.right ((pl.w₂ :: pl.L₂).getLast (List.cons_ne_nil _ _)) = st.S.left⁻¹ re₂ := by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq]; exact hcyc₂.run_last.symm
  have hlX : st.S.right ((pl.w₁ :: pl.L₁).getLast (List.cons_ne_nil _ _)) = st.S.left⁻¹ re₁ := by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq]; exact hcyc₁.run_last.symm
  have hXY : (pl.w₁ :: pl.L₁).getLast (List.cons_ne_nil _ _) ≠ (pl.w₂ :: pl.L₂).getLast (List.cons_ne_nil _ _) :=
    fun he' => hdisj _ (List.mem_append_left _ (List.getLast_mem _))
      (by rw [he']; exact List.mem_append_left _ (List.getLast_mem _))
  have hH₁₂ : k.S₀.bbH₁ pl ≠ k.S₀.bbH₂ pl := by
    rw [hH₁, hH₂, ← hlX, ← hlY]
    exact fun he' => hXY (st.S.right.injective he')
  -- the old legs of an entry that avoids the hanging trees
  have old : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
      (∀ n ∈ readingLegs r.program nm l, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) →
      readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (l.map (r.sbRR d)) =
        readingLegs r.program nm l := fun l hl hσ => sb_old_legs h.run d nm pl.zpx pl.zpy pl.zLx pl.zLy l hl hσ
  have hne : ∀ x y : D, x ≠ y → (e x).val ≠ (e y).val := fun x y hxy h' => hxy (e.injective (Fin.ext h'))
  -- the first entry of a face across the bigon avoids the hanging trees
  have first : ∀ {f : List ℕ × List (List RItem) × ℕ} {X : ℕ} {w q : D} {L : List D} {fds : List D}
      {R : List ℕ → ℂ} {rd : List (ℕ ⊕ ℕ)} {a : List RItem} {T : List (List RItem)} {b : List RItem},
      f ∈ r.faces → FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd →
      (∀ x ∈ fds, st.C.faceColour x = false) → dartsOf e (endAt r.program f X).1 = w :: L ++ [q] →
      (endAt r.program f X).2.1 = a :: (T ++ [b]) → w ≠ re₁ → w ≠ re₂ →
      ∀ n ∈ readingLegs r.program nm a, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro f X w q L fds R rd a T b hf hm hwh hD hT hw₁ hw₂ n hn
    have hDv := endAt_darts_sb h hf hD
    have h0 : 0 < (endAt r.program f X).2.1.length := by rw [hT]; simp
    have hd0 : (endAt r.program f X).1[0]'(by
        have h1 := h.run.facesNodup.2.2 f hf
        simp only [endAt, List.length_rotate] at h0 ⊢; omega) = (e w).val := by
      simp only [hDv, List.getElem_map]; rfl
    have ha : (endAt r.program f X).2.1[0] = a := by simp [hT]
    refine (sb_endAt_avoid h.den h.uinv h.run h.stage h.shape h.faceShape h.lt h.F_lt h.RR hf hm hwh r.program X
      h0).2 ?_ ?_ n (by rw [ha]; exact hn)
    · rw [hd0, ← hQv]; exact hne _ _ hw₁
    · rw [hd0, ← hPv]; exact hne _ _ hw₂
  -- the rest of the last entry of a face across the bigon
  have last : ∀ {f : List ℕ × List (List RItem) × ℕ} {X : ℕ} {w q : D} {L : List D} {fds : List D}
      {R : List ℕ → ℂ} {rd : List (ℕ ⊕ ℕ)} {a : List RItem} {T : List (List RItem)} {b : List RItem},
      f ∈ r.faces → FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd →
      (∀ x ∈ fds, st.C.faceColour x = false) → (∃ j, w :: L ++ [q] = fds.rotate j) →
      dartsOf e (endAt r.program f X).1 = w :: L ++ [q] → (e q).val = X →
      (endAt r.program f X).2.1 = a :: (T ++ [b]) →
      st.frame.dc.entry q ((w :: L).getLast (List.cons_ne_nil w L)) = (readingLegs r.program nm b).map Sum.inl →
      (∀ it ∈ b.drop (r.stretchItems (e (st.S.right q)).val).length, it ∈ r.allItems) ∧
      readingLegs r.program nm (b.drop (r.stretchItems (e (st.S.right q)).val).length) =
        itemLegs (st.seg (st.S.right ((w :: L).getLast (List.cons_ne_nil w L)))) ∧
      ∀ n ∈ readingLegs r.program nm (b.drop (r.stretchItems (e (st.S.right q)).val).length),
        n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro f X w q L fds R rd a T b hf hm hwh hW hD hX hT hb
    have hqf : q ∈ fds := by
      obtain ⟨j, hj⟩ := hW
      exact List.mem_rotate.mp (hj ▸ List.mem_append_right _ (List.mem_singleton_self _))
    have hpre := fm_last_prefix h.den h.run hf hm hqf
    rw [hX, hT] at hpre
    simp only [List.getLastD_cons, List.getLastD_concat] at hpre
    obtain ⟨rest, hrest⟩ := hpre
    have hdrop : b.drop (r.stretchItems (e (st.S.right q)).val).length = rest := by
      rw [← hrest, List.drop_left]
    have hall : ∀ it ∈ b, it ∈ r.allItems := fun it hit =>
      mem_allItems_of_endAt hf r.program X (List.mem_flatten.mpr ⟨b, by rw [hT]; simp, hit⟩)
    refine ⟨fun it hit => hall it (List.mem_of_mem_drop hit), ?_, ?_⟩
    · have hb' := congrArg itemLegs hb
      rw [itemLegs_entry_sb, itemLegs_map_inl, ← hrest, readingLegs_append] at hb'
      rw [hdrop]
      have hfr : st.deco.fringeLegs (st.S.right q) = readingLegs r.program nm (r.stretchItems (e (st.S.right q)).val) :=
        fringe_legs h.den h.stage (st.S.right q)
      rw [hfr] at hb'
      exact (List.append_cancel_left hb').symm
    · have hlast : (endAt r.program f X).2.1.length - 1 < (endAt r.program f X).2.1.length := by rw [hT]; simp
      have hDv := endAt_darts_sb h hf hD
      have hbl : (endAt r.program f X).2.1[(endAt r.program f X).2.1.length - 1] = b := by simp [hT]
      have hdl : (endAt r.program f X).1[(endAt r.program f X).2.1.length - 1]'(by
          have h1 := h.run.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at hlast ⊢; omega) = (e q).val := by
        have hl1 : (endAt r.program f X).2.1.length = (w :: L ++ [q]).length := by
          have h2 : (endAt r.program f X).1.length = (w :: L ++ [q]).length := by rw [hDv, List.length_map]
          have h1 := h.run.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at h2 ⊢; omega
        simp only [hDv, List.getElem_map]
        congr 2
        rw [List.getElem_append_right (by simp [hl1])]
        simp [hl1]
      have hav := (sb_endAt_avoid h.den h.uinv h.run h.stage h.shape h.faceShape h.lt h.F_lt h.RR hf hm hwh
        r.program X hlast).1
      rw [hbl, hdl, ← hRx] at hav
      exact hav
  -- the pairs
  rw [show pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂ = (pl.w₁ :: pl.L₁) ++ (pl.w₂ :: pl.L₂) from rfl, zip_rotate_two_sb]
  rw [show (r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast) =
    r.sbE₁' d :: (((r.sbG₁ d).2.1.drop 1).dropLast ++ r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast) from rfl]
  have hmid₁ : ((r.sbG₁ d).2.1.drop 1).dropLast = T₁ := by rw [hG₁, hT₁]; simp
  have hmid₂ : ((r.sbG₂ d).2.1.drop 1).dropLast = T₂ := by rw [hG₂, hT₂]; simp
  rw [hmid₁, hmid₂]
  refine .cons ?_ (List.rel_append (mid_pairs h hv hf₁ hD₁ hm₁ hwh₁ hcyc₁ hT₁ hM₁ hL₁) (.cons ?_
    (mid_pairs h hv hf₂ hD₂ hm₂ hwh₂ hcyc₂ hT₂ hM₂ hL₂)))
  · -- the new entry of `w₁`
    intro z z' hz hz'
    rw [SBCase.Valid.strip_entry_legs h.uinv h.pieces h.spot h.bigon h.black hv, hz, hz']
    simp only
    rw [hlY, ← hH₂, bbSeg_h₂, SymPlGH.Decision.Even.Open.itemLegs_append,
      SymPlGH.Decision.Even.Open.itemLegs_append, hseg, hseg, hH₂]
    have hE : r.sbE₁' d = t₀ ++ (r.sbParts d).xg.ritems ++ s₁.drop (stretchItemsOf (r.sbParts d).J).length := by
      unfold Record.sbE₁'
      rw [hG₁, hG₂, hT₁, hT₂, List.headD_cons, List.getLastD_cons, List.getLastD_concat]
    have hJ : stretchItemsOf (r.sbParts d).J = r.stretchItems (e (st.S.right re₂)).val := by
      rw [hRx, hPv, h.R₂]; rfl
    rw [hE, List.map_append, List.map_append, readingLegs_append, readingLegs_append, Record.sb_xg_legs h.run d H]
    obtain ⟨la, lb, lc⟩ := last hf₂ hm₂ hwh₂ hrot₂ hD₂ hPv hT₂ h₁₂
    rw [hJ, old _ la lc, lb, hlY]
    have ht₀ : ∀ it ∈ t₀, it ∈ r.allItems := fun it hit =>
      mem_allItems_of_endAt hf₁ r.program _ (List.mem_flatten.mpr ⟨t₀, by rw [hT₁]; simp, hit⟩)
    have hw₁₁ : pl.w₁ ≠ re₁ := fun he' => hq₁ (he' ▸ List.mem_cons_self)
    have hw₁₂ : pl.w₁ ≠ re₂ := fun he' => hdisj _ (List.mem_append_left _ List.mem_cons_self) (he' ▸ hre₂W₂)
    rw [old t₀ ht₀ (first hf₁ hm₁ hwh₁ hD₁ hT₁ hw₁₁ hw₁₂)]
    have h₀' := congrArg itemLegs h₀₁
    rw [itemLegs_entry_sb, itemLegs_map_inl] at h₀'
    rw [← h₀', hre₁, hinv, ← he]
    simp only [List.append_assoc]
    rfl
  · -- the new entry of `w₂`
    intro z z' hz hz'
    rw [SBCase.Valid.strip_entry_legs h.uinv h.pieces h.spot h.bigon h.black hv, hz, hz']
    simp only
    rw [hlX, ← hH₁, bbSeg_h₁ _ _ hH₁₂, SymPlGH.Decision.Even.Open.itemLegs_append,
      SymPlGH.Decision.Even.Open.itemLegs_append, hseg, hseg, hH₁, hE₂]
    have hE : r.sbE₂' d = s₀ ++ (r.sbParts d).yg.ritems ++ t₁.drop (stretchItemsOf (r.sbParts d).I).length := by
      unfold Record.sbE₂'
      rw [hG₁, hG₂, hT₁, hT₂, List.headD_cons, List.getLastD_cons, List.getLastD_concat]
    have hI : stretchItemsOf (r.sbParts d).I = r.stretchItems (e (st.S.right re₁)).val := by
      rw [hRx, hQv, h.R₁]; rfl
    rw [hE, List.map_append, List.map_append, readingLegs_append, readingLegs_append, Record.sb_yg_legs h.run d H]
    obtain ⟨la, lb, lc⟩ := last hf₁ hm₁ hwh₁ hrot₁ hD₁ hQv hT₁ h₁₁
    rw [hI, old _ la lc, lb, hlX]
    have hs₀ : ∀ it ∈ s₀, it ∈ r.allItems := fun it hit =>
      mem_allItems_of_endAt hf₂ r.program _ (List.mem_flatten.mpr ⟨s₀, by rw [hT₂]; simp, hit⟩)
    have hw₂₂ : pl.w₂ ≠ re₂ := fun he' => hq₂ (he' ▸ List.mem_cons_self)
    have hw₂₁ : pl.w₂ ≠ re₁ := fun he' => hdisj _ hre₁W₁ (he' ▸ List.mem_append_left _ List.mem_cons_self)
    rw [old s₀ hs₀ (first hf₂ hm₂ hwh₂ hD₂ hT₂ hw₂₁ hw₂₂)]
    have h₀' := congrArg itemLegs h₀₂
    rw [itemLegs_entry_sb, itemLegs_map_inl] at h₀'
    rw [← h₀', hre₂, hinv]
    simp only [List.append_assoc]
    rfl

end SbAt

end SymPlGH.Paper.Section14Record
