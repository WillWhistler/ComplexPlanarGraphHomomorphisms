module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesOtherList
public import SymPlGH.Paper.Section14OpenUnmarkedLiftAlike
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondOuter

/-!
# The outer face after the shaded bigon, both faces across it inner (Lemma 14.9(a), proof of Lemma 14.23)

When both faces across the bigon are inner, the outer face of the record is away from the bigon; matched before the
move by the outer face of the state, it is matched after the move, its entries carried through the move, by the
outer face of the state after the move (`SbAt.outer_match_inner`): the outer face keeps its darts and its reading,
the outer map keeps its values on the legs, and the legs it reads survive the cleaning.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Outer

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- The outer map of a state with one face piece, rotated to the reading of the face, read on the legs. -/
theorem outerR_legs_sb (t : OState D) {L : List D} (hp : t.pieces = [.face L]) (ℓ : ℕ → ℕ) :
    SymPlGH.Decision.Even.Open.outerR t L ((itemLegs (t.deco.reading L)).map ℓ) =
      t.outerMap ((itemLegs t.frame.outerReading).map ℓ) := by
  rw [OState.outerReading_face hp]
  unfold SymPlGH.Decision.Even.Open.outerR afterMark
  rw [itemLegs_rotate]
  have := rotMap_apply t.outerMap (i := 0)
    (legShift (t.deco.reading L) ((t.deco.reading L).idxOf (Sum.inr markOne) + 1))
    (N := itemLegs (t.deco.reading L)) (Nat.zero_le _) ℓ
  simpa using this

namespace SbAt

/-- **The outer face of the record after the shaded bigon, both faces across the bigon inner**: matched before the
move by the outer face of the state, it is matched after the move, its entries carried through the move, by the
outer face of the state after the move. -/
theorem outer_match_inner (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (hK : K.DetachedLocal)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) (laws : KitLaws Kt letters decs)
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hfit : ∀ t ∈ (r.sbF d ops).rtrees, t.ReadoutsFit (r.sbF d ops).program)
    {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z)))
    (h₁ : ¬ st.OuterP (st.S.right e₀)) (h₂ : ¬ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)))
    (h0 : 0 < r.faces.length)
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[0]) ds st.outerMap st.frame.outerReading) :
    (k.final Kt).pieces = [.face (pullList (k.move₁.cut k.S₀.C).flag ds)] ∧
    FaceMatch K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
      (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.sbFi d (r.faces[0]))
      (pullList (k.move₁.cut k.S₀.C).flag ds) (k.final Kt).outerMap (k.final Kt).frame.outerReading := by
  set f := r.faces[0] with hfdef
  have hfm : f ∈ r.faces := List.getElem_mem h0
  set K' := k.move₁.cut k.S₀.C with hK'
  have hu := h.uinv
  have hp := h.pieces
  have spot := h.spot
  have hm₀ := hm
  obtain ⟨-, j₀, t₀, hds, hrd₀, -⟩ := hm
  have hds₀ : ds ∈ facePieces st.pieces := by rw [hp]; simp [facePieces]
  have hcyc := (hu.records.outerCycle ds hds₀).1
  have hwhite := (hu.records.outerCycle ds hds₀).2
  have hQ : st.S.right e₀ ∉ ds := fun hm' => h₁ ⟨ds, hds₀, hm'⟩
  have hP : st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ∉ ds := fun hm' => h₂ ⟨ds, hds₀, hm'⟩
  -- the outer face is away from the bigon
  obtain ⟨hQv, hPv⟩ := h.corner_vals
  have hgj : r.faces.getD 0 ([], [], 0) = f := List.getD_eq_getElem _ _ h0
  have hj₁ : 0 ≠ faceOf r (r.graph.sbQ d) := by
    intro he
    apply hQ
    have := h.faceShape.q_mem
    unfold Record.sbF₁ at this
    rw [← he, hgj, ← hQv] at this
    rw [hds, List.mem_rotate]; exact mem_dartsOf_sb e this
  have hj₂ : 0 ≠ faceOf r (r.graph.sbP d) := by
    intro he
    apply hP
    have := h.faceShape.p_mem
    unfold Record.sbF₂ at this
    rw [← he, hgj, ← hPv] at this
    rw [hds, List.mem_rotate]; exact mem_dartsOf_sb e this
  have hentS := h.strip_entry_off hv hcyc hwhite hQ hP
  have hkeep := SBCase.Valid.keep_iff hv h.den h.dart h.faceShape.FF
  have hdarts := h.face_darts_keep h0 hj₁ hj₂
  have hsurvD : ∀ x ∈ ds, ∃ z, K'.flag z = x := by
    intro x hx
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    exact (hkeep x).2 (hdarts _ (mem_face_of_dartsOf e this)).2
  have hUs := SBCase.Valid.strip_uinv laws hu hp spot h.bigon h.black hv
  obtain ⟨hS₀, -⟩ := SBCase.Valid.base hv
  set L' := pullList K'.flag ds with hL'
  have hL'map : L'.map K'.flag = ds := pullList_map_of_surv _ hsurvD
  -- the pieces, the outer map and the decorations along the way
  have hcase : k.ps = k.S₀.pieces ∧ k.S₀.pieces = [.face ds] ∧ k.om = (st.liftAt c).outerMap ∧
      k.S₀.deco = (st.liftAt c).deco := by
    cases hv with
    | inner pl move₁ _ _ _ _ _ => exact ⟨rfl, hp, rfl, rfl⟩
    | out₁ pl move₁ h₁' => exact absurd h₁' h₁
    | out₂ pl move₁ _ h₂' => exact absurd h₂' h₂
  have hpN : (k.next Kt).pieces = [.face L'] := by
    show k.ps.map (Piece.pullTo K'.flag) = _
    rw [hcase.1, hcase.2.1]; rfl
  have hpS : (k.next Kt).strip.pieces = [.face L'] := hpN
  have hpF : (k.final Kt).pieces = [.face L'] := by
    rw [show k.final Kt = (k.next Kt).strip.clean₃ Kt from rfl, (clean₃_kept Kt _).2.2.1]; exact hpS
  have hdecoS₀ : k.S₀.deco = (st.liftAt c).deco := hcase.2.2.2
  have hR' : k.S₀.S.right = st.S.right := by rw [hS₀]
  have hmate : ∀ e : K'.Dart, K'.flag (K'.map.right e) = st.deco.right (K'.flag e) := fun e =>
    (K'.mate e).trans (by rw [hR']; rfl)
  have hmateB : ∀ e : K'.Dart, K'.flag (K'.map.right e) = (k.S₀.bbDeco k.pl Kt).right (K'.flag e) :=
    fun e => K'.mate e
  -- the reading of the library's state after the move is that of the lift
  obtain ⟨-, -, he, -, -, -⟩ := SBCase.Valid.inv_core hu hp spot h.bigon h.black hv
  have hRe : k.S₀.bbRe₁ k.pl ∉ ds ∧ k.S₀.bbRe₂ k.pl ∉ ds := by
    have hRe₂ : k.S₀.bbRe₂ k.pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
      show k.S₀.S.right (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hS₀, he]
    have hRe₁ : k.S₀.bbRe₁ k.pl = st.S.right e₀ := by
      show k.S₀.S.right k.pl.e₁ = _; rw [hS₀, he]
    rw [hRe₁, hRe₂]; exact ⟨hQ, hP⟩
  have hsegB : ∀ x' ∈ ds, k.S₀.bbSeg k.pl Kt (k.S₀.S.right x') = k.S₀.seg (k.S₀.S.right x') := by
    intro x' hx'
    have hφx : SymPlGH.Decision.Even.Open.facePerm k.S₀.S x' ∈ ds := by rw [hS₀]; exact hcyc.apply_mem hx'
    exact OState.bbSeg_off k.S₀ k.pl Kt (w := SymPlGH.Decision.Even.Open.facePerm k.S₀.S x') (w' := x') rfl
      (fun e => hRe.1 (e ▸ hφx)) (fun e => hRe.2 (e ▸ hφx))
  have hrdN : (k.next Kt).deco.reading L' = (st.liftAt c).deco.reading ds := by
    show ((k.S₀.bbDeco k.pl Kt).comap K'.flag K'.map.right K'.colouring.shore).reading L' = _
    rw [Deco.comap_reading _ K'.flag hmateB, hL'map, ← hdecoS₀]
    unfold Deco.reading
    cases hg : ds.getLast? with
    | none => rfl
    | some g =>
      refine Deco.chain_congr _ _ g ds fun x hx x' hx' => ?_
      have hx'' : x' ∈ ds := by
        rcases hx' with rfl | hx'
        · exact List.mem_of_getLast? hg
        · exact hx'
      show (k.S₀.deco.fringeLegs (k.S₀.S.right x)).map Sum.inl ++ k.S₀.bbSeg k.pl Kt (k.S₀.S.right x') =
        (k.S₀.deco.fringeLegs (k.S₀.S.right x)).map Sum.inl ++ k.S₀.seg (k.S₀.S.right x')
      rw [hsegB x' hx'']
  -- the reading of the stripped state is that of the state
  obtain ⟨A₀, B₀, hl, hrdA, hrdL, -⟩ := spot.outerReading_lift hu hp
  have hfil : ((st.liftAt c).deco.reading ds).filter notMark = st.deco.reading ds := by
    rw [hrdL, hrdA]
    have : A₀ ++ (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) ++ B₀ =
        A₀ ++ [Sum.inr markOne, Sum.inr markTwo] ++ (st.seg c ++ B₀) := by simp
    rw [this, List.filter_append, List.filter_append]
    have hA : A₀.filter notMark = A₀ := filter_notMark_of_legs fun x hx => hl x (by simp [hx])
    have hB : (st.seg c ++ B₀).filter notMark = st.seg c ++ B₀ := filter_notMark_of_legs fun x hx => hl x (by
      rcases List.mem_append.mp hx with h | h <;> simp [h])
    rw [hA, hB]
    simp [notMark]
  have hpLift : (st.liftAt c).pieces = [.face ds] := hp
  have hsmN : (k.next Kt).strip.outerMap = (st.liftAt c).strip.outerMap := by
    show (k.next Kt).stripMap = (st.liftAt c).stripMap
    unfold OState.stripMap
    rw [hpN, hpLift]
    show rotMap k.om _ _ = rotMap (st.liftAt c).outerMap _ _
    rw [hrdN, hcase.2.2.1]
  have horS : (k.next Kt).strip.frame.outerReading = st.frame.outerReading := by
    rw [strip_outerReading _ hpN, hrdN, hfil, OState.outerReading_face hp]
  have horL : (st.liftAt c).strip.frame.outerReading = st.frame.outerReading := by
    rw [strip_outerReading _ hpLift, hfil, OState.outerReading_face hp]
  have hrdS : (k.next Kt).strip.deco.reading L' = st.deco.reading ds := by
    show ((k.next Kt).deco.stripSeg).reading L' = _
    rw [Deco.stripSeg_reading, hrdN, hfil]
  -- the legs of the entries, before and after the move
  set G : List RItem → List RItem := fun its =>
    NormStep.applyAll (r.sbParts d).steps (its.map (r.sbRR d)) with hGdef
  have hlegs := h.other_legs hv ops h0 hj₁ hj₂
  have hread := h.other_reading_legs hv ops h0 hj₁ hj₂
  -- the legs read by the face survive the cleaning
  have hmemF : r.sbFi d f ∈ (r.sbF d ops).faces := by
    rw [Record.sbF_faces_eq, Record.sbOthers_eq h.run h.faceShape]
    have hpf : r.graph.sbQ d ∉ f.1 ∧ r.graph.sbP d ∉ f.1 := by
      refine ⟨fun hm' => hj₁ ?_, fun hm' => hj₂ ?_⟩
      · exact sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) h0 h.faceShape.i₁_lt
          (by rw [hgj]; exact hm') h.faceShape.q_mem
      · exact sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) h0 h.faceShape.i₂_lt
          (by rw [hgj]; exact hm') h.faceShape.p_mem
    have : r.sbFi d f ∈ (r.faces.filter fun f => decide (r.graph.sbQ d ∉ f.1 ∧ r.graph.sbP d ∉ f.1)).map
        (r.sbFi d) := List.mem_map_of_mem (List.mem_filter.mpr ⟨hfm, by simp [hpf]⟩)
    split
    · exact List.mem_cons_of_mem _ this
    · exact List.mem_append_left _ this
  have hsurv := h.face_legs_survive laws hv ops hfit _ hmemF
  have hfin' : k.final Kt = (k.next Kt).strip.clean₃ Kt := rfl
  have hsurvSt : ∀ n ∈ itemLegs (st.deco.reading ds), n ∈ (k.final Kt).legs := by
    intro n hn
    refine hsurv n ?_
    rw [hread]
    have h₁' : Sum.inl n ∈ st.frame.outerReading := by
      rw [OState.outerReading_face hp]
      unfold afterMark
      exact List.mem_rotate.mpr (mem_itemLegs'.mp hn)
    rw [hrd₀, List.mem_rotate] at h₁'
    obtain ⟨n', hn', e₁⟩ := List.mem_map.mp h₁'
    cases e₁; exact hn'
  have hsurvS : ∀ n ∈ itemLegs ((k.next Kt).strip.deco.reading L'), n ∈ ((k.next Kt).strip.clean₃ Kt).legs := by
    intro n hn
    rw [hrdS] at hn
    exact hsurvSt n hn
  have hFF := outer_clean₃_form laws hUs hpS
  obtain ⟨hrdF, hRF⟩ := FaceForm.eq_of_survive hFF hsurvS
  have horF : (k.final Kt).frame.outerReading = st.frame.outerReading := by
    rw [OState.outerReading_face hpF, OState.outerReading_face hp]
    show afterMark (((k.next Kt).strip.clean₃ Kt).deco.reading L') markOne = _
    rw [hrdF, hrdS]
  -- the entries after the cleaning
  have hfrS : ∀ z : k.Dart, (k.next Kt).strip.fringes z = st.fringes (K'.flag z) := by intro z; cases hv <;> rfl
  have hfrF := SBCase.Valid.final_fringes hv h.den h.run hu h.clean
  have hSF : (k.final Kt).S = (k.next Kt).strip.S := (clean₃_kept Kt (k.next Kt).strip).1
  have hentF : ∀ z z' : k.Dart, K'.flag z' ∈ ds →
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
  -- the outer map
  have hYnd : (itemLegs st.frame.outerReading).Nodup := by
    rw [OState.outerReading_legs hp]
    exact (uinv_reading_legs_nodup hu (L := ds) (List.mem_append_right _ hds₀)) |> List.nodup_rotate.mpr
  have hYlen : (itemLegs st.frame.outerReading).length =
      (readingLegs r.program nm (Record.faceReading f)).length := by
    rw [hrd₀, itemLegs_rotate, itemLegs_map_inl, List.length_rotate]
  have hR : ∀ l : List ℕ, l.length = (readingLegs r.program nm (Record.faceReading f)).length →
      (k.final Kt).outerMap l = st.outerMap l := by
    intro l hl
    obtain ⟨ℓ, hℓ⟩ := exists_map_eq_sb hYnd (by rw [hl, hYlen])
    rw [← hℓ, ← horF, ← outerR_legs_sb _ hpF ℓ]
    show SymPlGH.Decision.Even.Open.outerR ((k.next Kt).strip.clean₃ Kt) L'
      ((itemLegs (((k.next Kt).strip.clean₃ Kt).deco.reading L')).map ℓ) = _
    rw [hrdF, hRF ℓ, outerR_legs_sb _ hpS ℓ, horS, hsmN, ← horL, spot.strip_outerMap_legs hu hp ℓ, horF]
  -- the face after the move
  have hcar := faceMatch_carried e e' K'.flag (rankBelow (ubKeep r.graph d)) he' (ubKeep r.graph d) hkeep
    (entry' := (k.final Kt).frame.dc.entry) (R' := (k.final Kt).outerMap) hm₀ hdarts (fun p hp' => hentF p.1 p.2 ?_)
    G hlegs hcont hR
  · have hltr : (k.final Kt).ltr = st.ltr := SBCase.Valid.final_ltr hv
    refine ⟨hpF, ?_⟩
    rw [hltr, horF]
    exact hcar
  · have hLD := dartsOf_rank e e' K'.flag (rankBelow (ubKeep r.graph d)) he' (ubKeep r.graph d) hkeep f.1 hdarts
    have h₂' := (List.of_mem_zip hp').2
    rw [List.mem_rotate] at h₂'
    have : K'.flag p.2 ∈ dartsOf e f.1 := by rw [← hLD]; exact List.mem_map_of_mem h₂'
    rw [hds, List.mem_rotate]; exact this

end SbAt

end Outer

end SymPlGH.Paper.Section14Record
