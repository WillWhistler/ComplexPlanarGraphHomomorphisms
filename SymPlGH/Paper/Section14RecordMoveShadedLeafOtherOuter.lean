module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherMatch
public import SymPlGH.Paper.Section14OpenUnmarkedLiftAlike
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondOuter

/-!
# The outer face after the shaded doubled leaf, `W` inner (Lemma 14.9(b), proof of Lemma 14.23)

When the face `W` across the leaf is an inner face, the outer face of the record is a face away from the doubled
leaf. Its entries read as before in the stripped state after the move (`SLCase.Valid.strip_entry_off`); the outer map
of the stripped state after the move is the outer map of the stripped lift, which reads the outer map of the state
(`LiftSpot.strip_outerMap_legs`); and the cleaning keeps a face whose legs survive (`FaceForm.eq_of_survive`). So the
outer face of the record after the move is matched by the outer face of the state after the move
(`SLCase.Valid.other_outer_match`).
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
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- The outer map of a state with one face piece, rotated to the reading of the face, read on the legs. -/
theorem outerR_legs_sl (t : OState D) {L : List D} (hp : t.pieces = [.face L]) (ℓ : ℕ → ℕ) :
    SymPlGH.Decision.Even.Open.outerR t L ((itemLegs (t.deco.reading L)).map ℓ) =
      t.outerMap ((itemLegs t.frame.outerReading).map ℓ) := by
  rw [OState.outerReading_face hp]
  unfold SymPlGH.Decision.Even.Open.outerR afterMark
  rw [itemLegs_rotate]
  have := rotMap_apply t.outerMap (i := 0)
    (legShift (t.deco.reading L) ((t.deco.reading L).idxOf (Sum.inr markOne) + 1))
    (N := itemLegs (t.deco.reading L)) (Nat.zero_le _) ℓ
  simpa using this

/-- **The outer face of the record after the shaded doubled leaf, `W` inner**: matched before the move by the outer
face of the state, it is matched after the move, its entries carried through the move, by the outer face of the
state after the move, when the legs it reads after the move survive the cleaning. -/
theorem SLCase.Valid.other_outer_match (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hs : StageInv K letters r)
    (hcl : st.Clean) {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) (ha : Applies r .shadedLeaf (e y).val)
    (hf : r.graph.slFinal (e y).val = false) (hFsd : r.FormsSound K Kt) {r' : Record} (hext : r.Extends r')
    (hprog : ∃ m, r'.program = r.slProgram (e y).val ++ m) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z)))
    (h0 : 0 < r.faces.length) (hW0 : 0 ≠ faceOf r (r.graph.L (e y).val))
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[0]) ds st.outerMap st.frame.outerReading)
    (hsurv : ∀ n ∈ readingLegs r'.program (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (Record.faceReading (r.slFi (e y).val (r.faces[0]))), n ∈ (k.final Kt).legs) :
    (k.final Kt).pieces = [.face (pullList (k.move₁.cut k.S₀.C).flag ds)] ∧
    FaceMatch K r' (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
      (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.slFi (e y).val (r.faces[0]))
      (pullList (k.move₁.cut k.S₀.C).flag ds) (k.final Kt).outerMap (k.final Kt).frame.outerReading := by
  set f := r.faces[0] with hfdef
  have hfm : f ∈ r.faces := List.getElem_mem h0
  set K' := k.move₁.cut k.S₀.C with hK'
  set nm' := slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  have hFS := slFaceShape_of_denotes hd hu hrun ha hf
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hm₀ := hm
  obtain ⟨-, j₀, t₀, hds, hrd₀, -⟩ := hm
  have hds₀ : ds ∈ facePieces st.pieces := by rw [hp]; simp [facePieces]
  have hcyc := (hu.records.outerCycle ds hds₀).1
  have hwhite := (hu.records.outerCycle ds hds₀).2
  -- the face does not hold the mate of the tip, and its darts survive
  have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := by
    obtain ⟨M, -, hM⟩ := hFS.ends
    exact List.mem_rotate.mp (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val)
      (r.graph.L (e y).val)).1 by rw [hM]; simp)
  have hW' : r.faces.getD (faceOf r (r.graph.L (e y).val)) ([], [], 0) = r.slW (e y).val := rfl
  have hgj : r.faces.getD 0 ([], [], 0) = f := List.getD_eq_getElem _ _ h0
  have huq : ∀ {x : ℕ}, x ∈ f.1 → x ∈ (r.slW (e y).val).1 → False := fun hx hx' => hW0
    (sb_face_idx_unique (ds := Prod.fst) hrun.facesNodup.1 ([], [], 0) h0 hFS.W_lt (by rw [hgj]; exact hx)
      (by rw [hW']; exact hx'))
  have hny : st.S.right y ∉ ds := by
    intro hm'
    rw [hds, List.mem_rotate] at hm'
    have h₁ := mem_face_of_dartsOf e hm'
    rw [hR] at h₁
    exact huq h₁ hRW
  have hentS := SymPlGH.Decision.Even.Open.SLCase.Valid.strip_entry_off h hu move hcyc hwhite hny
  have hkeep := SLCase.Valid.keep_iff h hd
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hrun.facesNodup.2.1 f hfm i hi
  have hdarts : ∀ i ∈ f.1, i < r.graph.count ∧ ubKeep r.graph (e y) i = true := by
    intro i hi
    refine ⟨hlt i hi, ?_⟩
    rw [ubKeep_iff, hFS.RF]
    exact ⟨fun e₁ => (hFS.bigon_out f hfm).1 (e₁ ▸ hi), fun e₁ => (hFS.bigon_out f hfm).2 (e₁ ▸ hi),
      fun e₁ => huq hi (e₁ ▸ hRW), fun e₁ => huq hi (e₁ ▸ hFS.L_mem)⟩
  have hsurvD : ∀ x ∈ ds, ∃ z, K'.flag z = x := by
    intro x hx
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    exact (hkeep x).2 (hdarts _ (mem_face_of_dartsOf e this)).2
  have hne : Nonempty k.Dart := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ ds := by
      rcases hds' : ds with _ | ⟨x, _⟩
      · exact absurd hds' hcyc.ne_nil
      · exact ⟨x, List.mem_cons_self⟩
    exact ⟨(hsurvD x hx).choose⟩
  obtain ⟨hUs, -, -⟩ := SLCase.Valid.strip_uinv laws hcp hu hp spot hb move hcd h hne
  obtain ⟨hS₀, -⟩ := SLCase.Valid.base h
  set L' := pullList K'.flag ds with hL'
  have hL'map : L'.map K'.flag = ds := pullList_map_of_surv _ hsurvD
  -- the pieces, the outer map and the decorations along the way
  have hturn : blTurn (st.S.right y) ds = 0 := by unfold blTurn; simp [hny]
  have hps₀ : k.S₀.pieces = [.face ds] := by
    have key : ∀ s : Bool, ((st.liftAt c).blNorm y s).pieces = [.face ds] := by
      intro s
      rw [blNorm_pieces_lift, hp, pieces_rotateBy_face, hturn]
      simp
    cases h <;> exact key _
  have hcase : k.ps = k.S₀.pieces ∧ k.om = (st.liftAt c).outerMap := by
    cases h with
    | lx pl he fresh move₁ dat => exact ⟨rfl, rfl⟩
    | ly pl he fresh move₁ dat => exact ⟨rfl, rfl⟩
    | lxo pl he fresh move₁ dat w L hWo =>
      exfalso
      rw [hps₀, List.mem_singleton] at hWo
      cases hWo
      apply hny
      have : ((st.liftAt c).blNorm y false).S.right (((st.liftAt c).blNorm y false).blU pl false) = st.S.right y := by
        rw [he]; rfl
      rw [← this]; exact List.mem_cons_self
    | lyo pl he fresh move₁ dat w L hWo =>
      exfalso
      rw [hps₀, List.mem_singleton] at hWo
      cases hWo
      apply hny
      have : ((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).blU pl true) = st.S.right y := by
        rw [he]; rfl
      rw [← this]; exact List.mem_cons_self
    | lyd pl he fresh move₁ dat =>
      exfalso
      obtain ⟨hE, -⟩ := lyd_unmarked hu hp spot laws hcp hb move hcd dat fresh move₁
      exact hE.false hne.some
  have hpN : (k.next Kt).pieces = [.face L'] := by
    show k.ps.map (Piece.pullTo K'.flag) = _
    rw [hcase.1, hps₀]; rfl
  have hpS : (k.next Kt).strip.pieces = [.face L'] := hpN
  have hpF : (k.final Kt).pieces = [.face L'] := by
    rw [show k.final Kt = (k.next Kt).strip.clean₃ Kt from rfl, (clean₃_kept Kt _).2.2.1]; exact hpS
  have hdecoS₀ : k.S₀.deco = (st.liftAt c).deco := by cases h <;> rfl
  have hR' : k.S₀.S.right = st.S.right := by rw [hS₀]
  have hmate : ∀ e : K'.Dart, K'.flag (K'.map.right e) = st.deco.right (K'.flag e) := fun e =>
    (K'.mate e).trans (by rw [hR']; rfl)
  have hmateB : ∀ e : K'.Dart, K'.flag (K'.map.right e) = (k.S₀.bbDeco k.pl Kt).right (K'.flag e) :=
    fun e => K'.mate e
  -- the reading of the library's state after the move is that of the lift
  have hsegB := SymPlGH.Decision.Even.Open.SLCase.Valid.bbSeg_off_L h hu move hcyc hwhite hny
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
    rw [hrdN, hcase.2]
  have horS : (k.next Kt).strip.frame.outerReading = st.frame.outerReading := by
    rw [strip_outerReading _ hpN, hrdN, hfil, OState.outerReading_face hp]
  have horL : (st.liftAt c).strip.frame.outerReading = st.frame.outerReading := by
    rw [strip_outerReading _ hpLift, hfil, OState.outerReading_face hp]
  have hrdS : (k.next Kt).strip.deco.reading L' = st.deco.reading ds := by
    show ((k.next Kt).deco.stripSeg).reading L' = _
    rw [Deco.stripSeg_reading, hrdN, hfil]
  -- the legs of the entries, before and after the move
  set G : List RItem → List RItem := fun its =>
    NormStep.applyAll (r.slParts (e y).val).steps (its.map (r.slRR (e y).val)) with hGdef
  have hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' (G its) = readingLegs r.program nm its := by
    intro its hits
    obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hits
    exact sl_other_entry_legs hd hu hrun hs ha hf k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy hprog h0 hW0 hk₁
  have hslFi : r.slFi (e y).val f = (f.1.map (rankBelow (ubKeep r.graph (e y))), f.2.1.map G, f.2.2) := rfl
  have hread : readingLegs r'.program nm' (Record.faceReading (r.slFi (e y).val f)) =
      readingLegs r.program nm (Record.faceReading f) := by
    rw [hslFi]
    simp only [Record.faceReading, readingLegs_flatten, List.map_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun its hits => hlegs its hits
  -- the legs read by the face survive the cleaning
  have hfin' : k.final Kt = (k.next Kt).strip.clean₃ Kt := rfl
  have hsurvSt : ∀ n ∈ itemLegs (st.deco.reading ds), n ∈ (k.final Kt).legs := by
    intro n hn
    refine hsurv n ?_
    rw [hread]
    have h₁ : Sum.inl n ∈ st.frame.outerReading := by
      rw [OState.outerReading_face hp]
      unfold afterMark
      exact List.mem_rotate.mpr (mem_itemLegs'.mp hn)
    rw [hrd₀, List.mem_rotate] at h₁
    obtain ⟨n', hn', e₁⟩ := List.mem_map.mp h₁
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
  have hfrS : ∀ z : k.Dart, (k.next Kt).strip.fringes z = st.fringes (K'.flag z) := by intro z; cases h <;> rfl
  have hfrF := SLCase.Valid.final_fringes h hd hrun hu hcl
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
    have hseg : (k.final Kt).seg ((k.next Kt).strip.S.right z') = (k.next Kt).strip.seg ((k.next Kt).strip.S.right z') := by
      rw [hfin']
      refine clean₃_seg_of_survive Kt _ _ fun n hn => ?_
      rw [hsegeq] at hn
      exact hsurvSt n (mem_itemLegs'.mpr (seg_sub_reading_sl hcyc hz' _ hn))
    exact entry_eq_of_sl _ _ (by rw [hSF]) (fun x => (hfrF x).trans (hfrS x).symm) z z' hseg
  -- the content
  have hcont : contentMap K r' f.2.2 = contentMap K r f.2.2 := by
    obtain ⟨fm, hfm', hfmn⟩ := hFsd.2 f hfm
    have hlt₂ : f.2.2 < r.exprs.length := hfmn ▸ (hFsd.1 fm hfm').1
    unfold contentMap
    rw [nodeValue_extend hK hext hrun.backward hrun.exprsBelow f.2.2 hlt₂]
  -- the outer map
  have hYnd : (itemLegs st.frame.outerReading).Nodup := by
    rw [OState.outerReading_legs hp]
    exact (uinv_reading_legs_nodup hu (L := ds) (List.mem_append_right _ hds₀)) |> List.nodup_rotate.mpr
  have hYlen : (itemLegs st.frame.outerReading).length = (readingLegs r.program nm (Record.faceReading f)).length := by
    rw [hrd₀, itemLegs_rotate, itemLegs_map_inl, List.length_rotate]
  have hR : ∀ l : List ℕ, l.length = (readingLegs r.program nm (Record.faceReading f)).length →
      (k.final Kt).outerMap l = st.outerMap l := by
    intro l hl
    obtain ⟨ℓ, hℓ⟩ := exists_map_eq_sl hYnd (by rw [hl, hYlen])
    rw [← hℓ, ← horF, ← outerR_legs_sl _ hpF ℓ]
    show SymPlGH.Decision.Even.Open.outerR ((k.next Kt).strip.clean₃ Kt) L'
      ((itemLegs (((k.next Kt).strip.clean₃ Kt).deco.reading L')).map ℓ) = _
    rw [hrdF, hRF ℓ, outerR_legs_sl _ hpS ℓ, horS, hsmN, ← horL, spot.strip_outerMap_legs hu hp ℓ, horF]
  -- the face after the move
  have hcar := faceMatch_carried e e' K'.flag (rankBelow (ubKeep r.graph (e y))) he' (ubKeep r.graph (e y)) hkeep
    (entry' := (k.final Kt).frame.dc.entry) (R' := (k.final Kt).outerMap) hm₀ hdarts (fun p hp' => hentF p.1 p.2 ?_)
    G hlegs hcont hR
  · have hltr : (k.final Kt).ltr = st.ltr := by
      show ((k.next Kt).strip.clean₃ Kt).ltr = st.ltr
      rw [(clean₃_kept Kt (k.next Kt).strip).2.2.2.2.2.1]; cases h <;> rfl
    refine ⟨hpF, ?_⟩
    rw [hltr, hslFi, horF]
    exact hcar
  · have hLD := dartsOf_rank e e' K'.flag (rankBelow (ubKeep r.graph (e y))) he' (ubKeep r.graph (e y)) hkeep f.1 hdarts
    have h₂ := (List.of_mem_zip hp').2
    rw [List.mem_rotate] at h₂
    have : K'.flag p.2 ∈ dartsOf e f.1 := by rw [← hLD]; exact List.mem_map_of_mem h₂
    rw [hds, List.mem_rotate]; exact this

end Outer

end SymPlGH.Paper.Section14Record
