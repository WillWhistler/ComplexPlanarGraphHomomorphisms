module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesOtherLegs
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesOtherStrip
public import SymPlGH.Paper.Section14RecordFaceCarried
public import SymPlGH.Paper.Section14RecordCleanSurvive
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCleanForm
public import SymPlGH.Paper.Section14RecordMoveM2FacesTrees
public import SymPlGH.Paper.Section14RecordMoveWLPFaces

/-!
# The faces away from the shaded bigon after it (Lemma 14.9(a), proof of Lemma 14.23)

The inner white faces of the state that hold neither corner `Q_y`, `P_x` of the bigon are, on the surviving darts and
with their maps, the inner white faces of the stripped state after the move other than the merged face
(`SBCase.Valid.strip_whites`). An inner white face of the record other than the two faces across the bigon, matched
before the move by an inner white face of the state, is matched after the move, its entries carried through the move,
by the corresponding inner white face of the state after the move (`SbAt.other_face_match_at`): the stripped state
reads its entries as before (`SbAt.strip_entry_off`), the cleaning keeps a face whose legs survive
(`FaceForm.eq_of_survive`), the legs read by the faces of the record after the move are legs of the state after the
move (`SbAt.face_legs_survive`), and the record reads its entries, carried through the move, as before
(`SbCorners.other_entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Helpers

theorem exists_map_eq_sb {legs : List ℕ} (hn : legs.Nodup) {A : List ℕ} (hl : A.length = legs.length) :
    ∃ ℓ : ℕ → ℕ, legs.map ℓ = A := by
  refine ⟨fun n => A.getD (legs.idxOf n) 0, ?_⟩
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getD_eq_getElem?_getD]
  rw [List.Nodup.idxOf_getElem hn, List.getElem?_eq_getElem h₂]
  rfl

theorem entry_eq_of_sb {E : Type} [Fintype E] [DecidableEq E] (t t' : OState E) (hS : t'.S.right = t.S.right)
    (hfr : ∀ x, t'.fringes x = t.fringes x) (z z' : E) (hseg : t'.seg (t.S.right z') = t.seg (t.S.right z')) :
    t'.frame.dc.entry z z' = t.frame.dc.entry z z' := by
  show Deco.entry t'.deco z z' = Deco.entry t.deco z z'
  simp only [Deco.entry, Deco.fringeLegs, OState.deco, hS, hfr, hseg]

theorem entry_sub_chain_sb {E : Type} (dc : Deco E) : ∀ (p : E) (L : List E),
    ∀ pr ∈ SymPlGH.Decision.Even.Open.pairsOf p L, ∀ x ∈ dc.entry pr.1 pr.2, x ∈ dc.chain p L
  | _, [], pr, h, _, _ => absurd h List.not_mem_nil
  | p, w :: L, pr, h, x, hx => by
    rw [Deco.chain_cons]
    simp only [SymPlGH.Decision.Even.Open.pairsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ (entry_sub_chain_sb dc w L pr h x hx)

theorem pairsOf_eq_zip_sb {E : Type} : ∀ (p : E) (L : List E),
    SymPlGH.Decision.Even.Open.pairsOf p L = L.zip (p :: L.dropLast)
  | _, [] => rfl
  | p, [w] => rfl
  | p, w :: w' :: L => by
    rw [show SymPlGH.Decision.Even.Open.pairsOf p (w :: w' :: L) =
      (w, p) :: SymPlGH.Decision.Even.Open.pairsOf w (w' :: L) from rfl, pairsOf_eq_zip_sb w (w' :: L)]
    simp [List.dropLast_cons_cons]

/-- **The white corner at `right x` is read by the face of `x`.** -/
theorem seg_sub_reading_sb {E : Type} [Fintype E] [DecidableEq E] {t : OState E} {L : List E}
    (hc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm t.S) L) {x : E} (hx : x ∈ L) :
    ∀ y ∈ t.seg (t.S.right x), y ∈ t.deco.reading L := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hpos := hc.length_pos
  set i' := (i + 1) % L.length with hi'
  have hi'lt : i' < L.length := Nat.mod_lt _ hpos
  have hstep : SymPlGH.Decision.Even.Open.facePerm t.S L[i] = L[i'] := hc.2.2 i hi
  have hpred : (L.rotate (L.length - 1))[i']'(by simp; omega) = L[i] := by
    rw [cycle_rotate_pred_sl hc i' hi'lt, ← hstep]; simp
  obtain ⟨g, hg⟩ : ∃ g, L.getLast? = some g := by
    cases h : L.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hc.ne_nil
    | some g => exact ⟨g, rfl⟩
  have hrot : L.rotate (L.length - 1) = g :: L.dropLast := rotate_length_sub_one L g hg
  have hmem : (L[i'], L[i]) ∈ SymPlGH.Decision.Even.Open.pairsOf g L := by
    rw [pairsOf_eq_zip_sb, ← hrot]
    have : (L.zip (L.rotate (L.length - 1)))[i']'(by simp; omega) = (L[i'], L[i]) := by
      rw [List.getElem_zip]; simp only [hpred]
    rw [← this]; exact List.getElem_mem _
  unfold Deco.reading
  rw [hg]
  exact entry_sub_chain_sb t.deco g L _ hmem y (List.mem_append_right _ hy)

/-- **No dart of the outer face is a dart of an inner white face.** -/
theorem uinv_white_not_outer {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D] {st : OState D}
    (hu : UInv Kt letters decs PM st) {x : D} (hx : st.OuterP x) {w : WRec D} (hw : w ∈ st.whites) :
    x ∉ w.ds := by
  intro hxw
  obtain ⟨L, hL, hxL⟩ := hx
  have hnd := hu.records.faceNodup
  have hsub : [w.ds, L].Sublist (st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces) := by
    have h₁ : [w.ds].Sublist (st.whites.map (·.ds)) := List.singleton_sublist.mpr (List.mem_map_of_mem hw)
    have h₂ : [L].Sublist (facePieces st.pieces) := List.singleton_sublist.mpr hL
    have h₃ : ([w.ds] ++ [L]).Sublist (st.whites.map (·.ds) ++ facePieces st.pieces) := h₁.append h₂
    rw [List.append_assoc]
    exact h₃.trans (List.sublist_append_right _ _)
  have := (List.Sublist.flatten hsub).nodup hnd
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at this
  exact List.disjoint_of_nodup_append this hxw hxL

end Helpers

section Darts

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {c e₀ : D}

/-- **The darts that survive the shaded bigon are those the code keeps.** -/
theorem SBCase.Valid.keep_iff {d : ℕ} {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k)
    (hde : DenotesE Kt K r nm e st) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hFF : r.graph.F (r.graph.F d) = d) :
    ∀ x : D, (∃ z, (k.move₁.cut k.S₀.C).flag z = x) ↔ ubKeep r.graph d (e x) = true := by
  obtain ⟨-, ⟨hL, hR, -, -, -, -⟩, -⟩ := hde
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  cases h with
  | inner pl move₁ _ _ _ _ he => ?_
  | out₁ pl move₁ _ _ _ _ _ _ _ _ he => ?_
  | out₂ pl move₁ _ _ _ _ _ _ _ _ he => ?_
  all_goals
    subst he
    have hd : (e pl.e₁).val = d ∨ (e (SymPlGH.Decision.Even.Open.facePerm st.S pl.e₁)).val = d := by
      rw [hF, he₀]
      unfold DartCode.sbE₁
      split
      · exact Or.inr hFF
      · exact Or.inl rfl
    exact ubKeep_flag move₁ r.graph e hL hR hd

/-- **A dart of a face away from the bigon is kept**: neither a dart of the bigon nor one of its two corners. -/
theorem sb_keep_away {r : Record} {d x : ℕ} (hFF : r.graph.F (r.graph.F d) = d) (h₁ : x ≠ d) (h₂ : x ≠ r.graph.F d)
    (hQ : x ≠ r.graph.sbQ d) (hP : x ≠ r.graph.sbP d) : ubKeep r.graph d x = true := by
  rw [ubKeep_iff]
  cases hs : r.graph.shore.getD d false <;>
    simp only [DartCode.sbQ, DartCode.sbP, DartCode.sbE₂, DartCode.sbE₁,
      hs, Bool.false_eq_true, ↓reduceIte, hFF] at hQ hP
  · exact ⟨h₁, h₂, hQ, hP⟩
  · exact ⟨h₁, h₂, hP, hQ⟩

end Darts

section Whites

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {c e₀ : D}

omit [Fintype D] [DecidableEq D] in
theorem WRec.rotate_zero_sb (dc : Deco D) (w : WRec D) : w.rotate dc 0 = w := by
  obtain ⟨ds, R⟩ := w
  have htb : dc.tailBlock (ds.take 0) (ds.drop 0) = [] := by
    unfold Deco.tailBlock; split <;> rfl
  simp only [WRec.rotate, htb]
  simp [itemLegs]

/-- The inner white faces away from the bigon, listed as before. -/
abbrev sbAway (st : OState D) (e₀ : D) : List (WRec D) :=
  st.whites.filter fun w => !listHas (st.S.right e₀) w.ds && !listHas (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) w.ds

theorem bbWs_away (st : OState D) (c e₀ : D) :
    ((st.liftAt c).bbWs e₀).filter (fun w => !listHas (st.S.right e₀) w.ds &&
      !listHas (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) w.ds) = sbAway st e₀ := by
  show (st.whites.map fun w => w.rotate (st.liftAt c).deco (bbTurn st.S e₀ w.ds)).filter _ = _
  have hp : ∀ w : WRec D, (!listHas (st.S.right e₀) (w.rotate (st.liftAt c).deco (bbTurn st.S e₀ w.ds)).ds &&
      !listHas (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))
        (w.rotate (st.liftAt c).deco (bbTurn st.S e₀ w.ds)).ds) =
      (!listHas (st.S.right e₀) w.ds && !listHas (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) w.ds) := by
    intro w
    simp only [listHas, (WRec.rotate_ds_perm (st.liftAt c).deco w (bbTurn st.S e₀ w.ds)).mem_iff]
  rw [List.filter_map]
  simp only [Function.comp_def, hp]
  unfold sbAway
  conv_rhs => rw [← List.map_id (st.whites.filter _)]
  refine List.map_congr_left fun w hw => ?_
  have hw' := (List.mem_filter.mp hw).2
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, listHas, decide_eq_false_iff_not] at hw'
  have ht : bbTurn st.S e₀ w.ds = 0 := by unfold bbTurn; rw [if_neg hw'.1, if_neg hw'.2]
  simp only [ht, WRec.rotate_zero_sb, id]

theorem filter_filter_sb {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter p).filter q = l.filter fun a => p a && q a := by
  rw [List.filter_filter]
  congr 1
  funext a
  exact Bool.and_comm _ _

open Classical in
/-- **The inner white faces of the stripped state after the shaded bigon**: the merged face first when both faces
across the bigon are inner, then, on the surviving darts and with their maps, the inner white faces of the state away
from the bigon. -/
theorem SBCase.Valid.strip_whites (hu : UInv Kt letters decs PM st) {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) :
    ∃ pre : List (WRec k.Dart),
      pre.length = (if st.OuterP (st.S.right e₀) ∨ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) then 0 else 1) ∧
      (k.next Kt).strip.whites = pre ++ (sbAway st e₀).map fun w => ⟨pullList (k.move₁.cut k.S₀.C).flag w.ds, w.R⟩ := by
  cases h with
  | inner pl move₁ h₁ h₂ dat fresh he =>
    have hW := dat.whites
    have hr : pl.restW = sbAway st e₀ := by
      have e₁ : ((st.liftAt c).bbNorm e₀).whites = (st.liftAt c).bbW₁ e₀ :: (st.liftAt c).bbW₂ e₀ ::
          (st.liftAt c).bbWRest₂ e₀ := rfl
      rw [e₁] at hW
      have := (List.cons.inj (List.cons.inj hW).2).2
      rw [← this, ← bbWs_away st c e₀]
      unfold OState.bbWRest₂ OState.bbWRest₁
      rw [filter_filter_sb]
      rfl
    refine ⟨[⟨pullList (move₁.cut ((st.liftAt c).bbNorm e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂),
      ((st.liftAt c).bbNorm e₀).bbMap pl⟩], by rw [if_neg (fun h' => h'.elim h₁ h₂)]; rfl, ?_⟩
    rw [← hr]; rfl
  | out₁ pl move₁ h₁ h₂ dat fresh A B ho ho' he =>
    have hW := dat.whites
    have hr : pl.restW = sbAway st e₀ := by
      have e₁ : ((st.liftAt c).bbNormO₁ e₀).whites = (st.liftAt c).bbW₂ e₀ :: (st.liftAt c).bbWRest₂ e₀ := rfl
      rw [e₁] at hW
      have := (List.cons.inj hW).2
      rw [← this, ← bbWs_away st c e₀]
      unfold OState.bbWRest₂ OState.bbWRest₁
      rw [filter_filter_sb]
      rfl
    refine ⟨[], by rw [if_pos (.inl h₁)]; rfl, ?_⟩
    rw [← hr]; rfl
  | out₂ pl move₁ h₁ h₂ dat fresh A B ho ho' he =>
    have hW := dat.whites
    have hr : pl.restW = sbAway st e₀ := by
      have e₁ : ((st.liftAt c).bbNormO₂ e₀).whites = (st.liftAt c).bbW₁ e₀ :: (st.liftAt c).bbWRest₁ e₀ := rfl
      rw [e₁] at hW
      have := (List.cons.inj hW).2
      rw [← this, ← bbWs_away st c e₀]
      unfold OState.bbWRest₁
      show ((st.liftAt c).bbWs e₀).filter _ = _
      refine List.filter_congr fun w hw => ?_
      have hnot : st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ∉ w.ds := by
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
        exact fun hx => uinv_white_not_outer hu h₂ hw₀
          ((WRec.rotate_ds_perm (st.liftAt c).deco w₀ (bbTurn st.S e₀ w₀.ds)).mem_iff.mp hx)
      have hd : decide (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ∈ w.ds) = false :=
        decide_eq_false hnot
      show (!listHas ((st.liftAt c).S.right e₀) w.ds) = (!listHas (st.S.right e₀) w.ds &&
        !listHas (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) w.ds)
      unfold listHas
      rw [hd, Bool.not_false, Bool.and_true]
      rfl
    refine ⟨[], by rw [if_pos (.inr h₂)]; rfl, ?_⟩
    rw [← hr]; rfl

end Whites

section Match

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **A face of the record away from the bigon after the shaded bigon**: its darts renumbered, its entries re-keyed
and carried through the steps of the normal forms. -/
def Record.sbFi (r : Record) (d : ℕ) (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  renumberFace (ubKeep r.graph d) (f.1, f.2.1.map fun l => NormStep.applyAll (r.sbParts d).steps (l.map (r.sbRR d)),
    f.2.2)

/-- **The stripped state after the shaded bigon keeps the invariant.** -/
theorem SBCase.Valid.strip_uinv (laws : KitLaws Kt letters decs) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (move : BigonAt st.S st.OuterP e₀)
    (hb : st.C.faceColour e₀ = true) {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) :
    UInv Kt letters decs PM (k.next Kt).strip := by
  cases h with
  | inner pl move₁ hout₁ hout₂ dat fresh _ =>
    exact (bb_inner_unmarked hu hp spot laws move hb hout₁ hout₂ dat fresh move₁).1
  | out₁ pl move₁ hout₁ hout₂ dat fresh A B ho ho' _ =>
    exact (bb_out₁_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho').1
  | out₂ pl move₁ hout₁ hout₂ dat fresh A B ho ho' _ =>
    exact (bb_out₂_unmarked hu hp spot laws hb hout₁ hout₂ dat fresh move₁ ho ho').1

namespace SbAt

/-- **The corners of the bigon read by the record**: the mate of the bigon's dart is `Q_y`, the mate of the next dart
of its face is `P_x`. -/
theorem corner_vals (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    (e (st.S.right e₀)).val = r.graph.sbQ d ∧
      (e (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))).val = r.graph.sbP d := by
  have hR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := fun z => h.den.2.1.2.1 z
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) :=
    sb_enum_face h.den.2.1.1 h.den.2.1.2.1
  refine ⟨?_, ?_⟩
  · rw [hR, h.dart]; rfl
  · rw [hR, hF, h.dart]; rfl

/-- **A white face matched by a face of the record away from the bigon holds neither corner of the bigon.** -/
theorem corners_off (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {j : ℕ} (hj : j < r.faces.length)
    (hj₁ : j ≠ faceOf r (r.graph.sbQ d)) (hj₂ : j ≠ faceOf r (r.graph.sbP d)) {L : List D}
    (hL : ∃ i, L = (dartsOf e (r.faces[j]).1).rotate i) :
    st.S.right e₀ ∉ L ∧ st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ∉ L := by
  obtain ⟨i, rfl⟩ := hL
  obtain ⟨hQ, hP⟩ := h.corner_vals
  have hgj : r.faces.getD j ([], [], 0) = r.faces[j] := List.getD_eq_getElem _ _ hj
  refine ⟨fun hm => hj₁ ?_, fun hm => hj₂ ?_⟩
  · have h₁ := mem_face_of_dartsOf e (List.mem_rotate.mp hm)
    rw [hQ] at h₁
    exact sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) hj h.faceShape.i₁_lt
      (by rw [hgj]; exact h₁) h.faceShape.q_mem
  · have h₁ := mem_face_of_dartsOf e (List.mem_rotate.mp hm)
    rw [hP] at h₁
    exact sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) hj h.faceShape.i₂_lt
      (by rw [hgj]; exact h₁) h.faceShape.p_mem

/-- **The darts of a face of the record away from the bigon survive.** -/
theorem face_darts_keep (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {j : ℕ} (hj : j < r.faces.length)
    (hj₁ : j ≠ faceOf r (r.graph.sbQ d)) (hj₂ : j ≠ faceOf r (r.graph.sbP d)) :
    ∀ i ∈ (r.faces[j]).1, i < r.graph.count ∧ ubKeep r.graph d i = true := by
  intro i hi
  have hfm : r.faces[j] ∈ r.faces := List.getElem_mem hj
  have hgj : r.faces.getD j ([], [], 0) = r.faces[j] := List.getD_eq_getElem _ _ hj
  refine ⟨h.run.facesNodup.2.1 _ hfm i hi, sb_keep_away h.faceShape.FF
    (fun e₁ => (h.faceShape.bigon_out _ hfm).1 (e₁ ▸ hi)) (fun e₁ => (h.faceShape.bigon_out _ hfm).2 (e₁ ▸ hi))
    (fun e₁ => hj₁ (sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) hj h.faceShape.i₁_lt
      (by rw [hgj]; exact hi) (e₁ ▸ h.faceShape.q_mem)))
    (fun e₁ => hj₂ (sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) hj h.faceShape.i₂_lt
      (by rw [hgj]; exact hi) (e₁ ▸ h.faceShape.p_mem)))⟩

/-- **The record after the shaded bigon with its forms extends the record.** -/
theorem sbF_extends (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {Kt₂ : OpenKit} {letters₂ : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt₂ letters₂ bank Gen) :
    r.Extends (r.sbF d ops) := by
  obtain ⟨m₁, h₁⟩ := (Record.sb_extends h.run d).program
  obtain ⟨m₂, h₂, -⟩ := Record.sbF_program r d ops
  obtain ⟨n, hn, -⟩ := Record.sbF_exprs r d ops
  exact ⟨⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩, ⟨n, hn⟩⟩

/-- **The legs of the entries of a face away from the bigon, before and after the move.** -/
theorem other_legs (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {Kt₂ : OpenKit} {letters₂ : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt₂ letters₂ bank Gen) {j : ℕ}
    (hj : j < r.faces.length) (hj₁ : j ≠ faceOf r (r.graph.sbQ d)) (hj₂ : j ≠ faceOf r (r.graph.sbP d)) :
    ∀ its ∈ (r.faces[j]).2.1, readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (NormStep.applyAll (r.sbParts d).steps (its.map (r.sbRR d))) = readingLegs r.program nm its := by
  intro its hits
  have C := h.bigonCorners hv
  obtain ⟨m, hm, -⟩ := Record.sbF_program r d ops
  exact C.other_entry_legs h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR h.blocks
    k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy ⟨m, hm⟩ hj hj₁ hj₂ hits

/-- **The legs read by a face of the record after the move, read on the record after the move with its forms**, are
the legs read before. -/
theorem other_reading_legs (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {Kt₂ : OpenKit} {letters₂ : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt₂ letters₂ bank Gen) {j : ℕ}
    (hj : j < r.faces.length) (hj₁ : j ≠ faceOf r (r.graph.sbQ d)) (hj₂ : j ≠ faceOf r (r.graph.sbP d)) :
    readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (Record.faceReading (r.sbFi d (r.faces[j]))) = readingLegs r.program nm (Record.faceReading (r.faces[j])) := by
  simp only [Record.sbFi, renumberFace, Record.faceReading, readingLegs_flatten, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left fun its hits => h.other_legs hv ops hj hj₁ hj₂ its hits

/-- **An inner white face of the record away from the bigon after the shaded bigon**: matched before the move by an
inner white face of the state, it is matched after the move, its entries carried through the move, by the
corresponding inner white face of the state after the move, when the legs it reads after the move survive the
cleaning. -/
theorem other_face_match_at (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (hK : K.DetachedLocal)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) (laws : KitLaws Kt letters decs)
    {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z)))
    {j : ℕ} (hj : j < r.faces.length) (hj₁ : j ≠ faceOf r (r.graph.sbQ d)) (hj₂ : j ≠ faceOf r (r.graph.sbP d))
    {w : WRec D} (hw : w ∈ st.whites)
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[j]) w.ds w.R (st.frame.dc.reading w.ds))
    (hsurv : ∀ n ∈ readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (Record.faceReading (r.sbFi d (r.faces[j]))), n ∈ (k.final Kt).legs)
    (w₁ w' : WRec k.Dart) (hw₁ds : w₁.ds = pullList (k.move₁.cut k.S₀.C).flag w.ds) (hw₁R : ∀ l, w₁.R l = w.R l)
    (hw'ds : w'.ds = w₁.ds)
    (hFF : FaceForm Kt (k.next Kt).strip ((k.next Kt).strip.clean₃ Kt) w₁.ds w₁.R w'.R) :
    FaceMatch K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
      (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.sbFi d (r.faces[j])) w'.ds w'.R
      ((k.final Kt).frame.dc.reading w'.ds) := by
  set f := r.faces[j] with hfdef
  have hfm : f ∈ r.faces := List.getElem_mem hj
  set K' := k.move₁.cut k.S₀.C with hK'
  have hu := h.uinv
  have hm₀ := hm
  obtain ⟨-, j₀, t₀, hds, hrd₀, -⟩ := hm
  have hcyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) w.ds :=
    (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
  have hwh : ∀ x ∈ w.ds, st.C.faceColour x = false := (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).2
  obtain ⟨hQ, hP⟩ := h.corners_off hj hj₁ hj₂ ⟨j₀, hds⟩
  have hentS := h.strip_entry_off hv hcyc hwh hQ hP
  have hkeep := SBCase.Valid.keep_iff hv h.den h.dart h.faceShape.FF
  have hdarts := h.face_darts_keep hj hj₁ hj₂
  have hsurvD : ∀ x ∈ w.ds, ∃ z, K'.flag z = x := by
    intro x hx
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    exact (hkeep x).2 (hdarts _ (mem_face_of_dartsOf e this)).2
  rw [hw₁ds] at hw'ds hFF
  set L' := pullList K'.flag w.ds with hL'
  have hL'map : L'.map K'.flag = w.ds := pullList_map_of_surv _ hsurvD
  obtain ⟨hS₀, -⟩ := SBCase.Valid.base hv
  have hmemL' : ∀ z, z ∈ L' ↔ K'.flag z ∈ w.ds := fun z => mem_pullList K'.flag
  have hR' : k.S₀.S.right = st.S.right := by rw [hS₀]
  have hmate : ∀ e : K'.Dart, K'.flag (K'.map.right e) = st.deco.right (K'.flag e) := fun e =>
    (K'.mate e).trans (by rw [hR']; rfl)
  have hrdS : (k.next Kt).strip.frame.dc.reading L' = st.frame.dc.reading w.ds := by
    have hcm : (st.deco.comap K'.flag K'.map.right K'.colouring.shore).reading L' = st.deco.reading w.ds := by
      rw [Deco.comap_reading st.deco K'.flag hmate, hL'map]
    show (k.next Kt).strip.deco.reading L' = st.deco.reading w.ds
    rw [← hcm]
    unfold Deco.reading
    cases hg : L'.getLast? with
    | none => rfl
    | some g =>
      refine Deco.chain_congr _ _ g L' fun z hz z' hz' => ?_
      have hz'' : K'.flag z' ∈ w.ds := by
        rcases hz' with rfl | hz'
        · exact (hmemL' z').mp (List.mem_of_getLast? hg)
        · exact (hmemL' z').mp hz'
      rw [Deco.comap_entry st.deco K'.flag hmate]
      exact hentS z z' hz''
  -- the legs of the entries, before and after the move
  set G : List RItem → List RItem := fun its =>
    NormStep.applyAll (r.sbParts d).steps (its.map (r.sbRR d)) with hGdef
  have hlegs := h.other_legs hv ops hj hj₁ hj₂
  have hread := h.other_reading_legs hv ops hj hj₁ hj₂
  -- the legs read by the face survive the cleaning
  have hfin' : k.final Kt = (k.next Kt).strip.clean₃ Kt := rfl
  have hsurvSt : ∀ n ∈ itemLegs (st.deco.reading w.ds), n ∈ (k.final Kt).legs := by
    intro n hn
    refine hsurv n ?_
    rw [hread]
    have h₁ : Sum.inl n ∈ st.frame.dc.reading w.ds := mem_itemLegs'.mp hn
    rw [hrd₀, List.mem_rotate] at h₁
    obtain ⟨n', hn', e₁⟩ := List.mem_map.mp h₁
    cases e₁; exact hn'
  have hsurvS : ∀ n ∈ itemLegs ((k.next Kt).strip.deco.reading L'), n ∈ ((k.next Kt).strip.clean₃ Kt).legs := by
    intro n hn
    have : (k.next Kt).strip.deco.reading L' = st.deco.reading w.ds := hrdS
    rw [this] at hn
    exact hsurvSt n hn
  obtain ⟨hrdF, hRF⟩ := FaceForm.eq_of_survive hFF hsurvS
  -- the entries after the cleaning
  have hfrS : ∀ z : k.Dart, (k.next Kt).strip.fringes z = st.fringes (K'.flag z) := by intro z; cases hv <;> rfl
  have hfrF := SBCase.Valid.final_fringes hv h.den h.run hu h.clean
  have hSF : (k.final Kt).S = (k.next Kt).strip.S := (clean₃_kept Kt (k.next Kt).strip).1
  have hentF : ∀ z z' : k.Dart, K'.flag z' ∈ w.ds →
      (k.final Kt).frame.dc.entry z z' = st.frame.dc.entry (K'.flag z) (K'.flag z') := by
    intro z z' hz'
    rw [← hentS z z' hz']
    have hsegeq : (k.next Kt).strip.seg ((k.next Kt).strip.S.right z') = st.seg (st.S.right (K'.flag z')) := by
      have h₀ := hentS z z' hz'
      change Deco.entry (k.next Kt).strip.deco z z' = Deco.entry st.deco (K'.flag z) (K'.flag z') at h₀
      unfold Deco.entry at h₀
      have hf₀ : (k.next Kt).strip.deco.fringeLegs ((k.next Kt).strip.deco.right z) =
          st.deco.fringeLegs (st.deco.right (K'.flag z)) := by
        show ((k.next Kt).strip.fringes ((k.next Kt).strip.S.right z)).flatMap (fun f => f.2.legs) =
          (st.fringes (st.S.right (K'.flag z))).flatMap (fun f => f.2.legs)
        rw [hfrS, show K'.flag ((k.next Kt).strip.S.right z) = st.S.right (K'.flag z) from hmate z]
      rw [hf₀] at h₀
      exact List.append_cancel_left h₀
    have hseg : (k.final Kt).seg ((k.next Kt).strip.S.right z') =
        (k.next Kt).strip.seg ((k.next Kt).strip.S.right z') := by
      rw [hfin']
      refine clean₃_seg_of_survive Kt _ _ fun n hn => ?_
      rw [hsegeq] at hn
      exact hsurvSt n (mem_itemLegs'.mpr (seg_sub_reading_sb hcyc hz' _ hn))
    exact entry_eq_of_sb _ _ (by rw [hSF]) (fun x => (hfrF x).trans (hfrS x).symm) z z' hseg
  -- the content
  have hcont : contentMap K (r.sbF d ops) f.2.2 = contentMap K r f.2.2 := by
    obtain ⟨fm, hfm', hfmn⟩ := h.forms.2 f hfm
    have hlt₂ : f.2.2 < r.exprs.length := hfmn ▸ (h.forms.1 fm hfm').1
    unfold contentMap
    rw [nodeValue_extend hK (h.sbF_extends ops) h.run.backward h.run.exprsBelow f.2.2 hlt₂]
  -- the map
  have hX : itemLegs ((k.next Kt).strip.deco.reading L') = itemLegs (st.deco.reading w.ds) := by
    have : (k.next Kt).strip.deco.reading L' = st.deco.reading w.ds := hrdS
    rw [this]
  have hXlen : (itemLegs (st.deco.reading w.ds)).length =
      (readingLegs r.program nm (Record.faceReading f)).length := by
    have : st.deco.reading w.ds = st.frame.dc.reading w.ds := rfl
    rw [this, hrd₀, itemLegs_rotate, itemLegs_map_inl, List.length_rotate]
  have hXnd : (itemLegs (st.deco.reading w.ds)).Nodup :=
    uinv_reading_legs_nodup hu (List.mem_append_left _ (List.mem_map_of_mem hw))
  have hR : ∀ l : List ℕ, l.length = (readingLegs r.program nm (Record.faceReading f)).length → w'.R l = w.R l := by
    intro l hl
    obtain ⟨ℓ, hℓ⟩ := exists_map_eq_sb hXnd (by rw [hl, hXlen])
    rw [← hℓ, ← hX, hRF ℓ, hX, hw₁R]
  -- the face after the move
  have hcar := faceMatch_carried e e' K'.flag (rankBelow (ubKeep r.graph d)) he' (ubKeep r.graph d) hkeep
    (entry' := (k.final Kt).frame.dc.entry) (R' := w'.R) hm₀ hdarts (fun p hp => hentF p.1 p.2 ?_) G hlegs hcont hR
  · have hltr : (k.final Kt).ltr = st.ltr := SBCase.Valid.final_ltr hv
    rw [hltr, hw'ds]
    have hrdF' : (k.final Kt).frame.dc.reading L' = st.frame.dc.reading w.ds := by
      show ((k.next Kt).strip.clean₃ Kt).deco.reading L' = st.deco.reading w.ds
      rw [hrdF]; exact hrdS
    rw [hrdF']
    exact hcar
  · have hLD := dartsOf_rank e e' K'.flag (rankBelow (ubKeep r.graph d)) he' (ubKeep r.graph d) hkeep f.1 hdarts
    have h₂ := (List.of_mem_zip hp).2
    rw [List.mem_rotate] at h₂
    have : K'.flag p.2 ∈ dartsOf e f.1 := by rw [← hLD]; exact List.mem_map_of_mem h₂
    rw [hds, List.mem_rotate]; exact this

end SbAt

end Match

end SymPlGH.Paper.Section14Record
