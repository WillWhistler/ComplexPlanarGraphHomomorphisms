module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherStrip
public import SymPlGH.Paper.Section14RecordFaceCarried
public import SymPlGH.Paper.Section14RecordCleanSurvive
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFringes
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs

/-!
# The faces away from `W` after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

An inner white face of the record other than `W`, matched before the move by an inner white face of the state, is
matched after the move by the corresponding inner white face of the state after the move, on the surviving darts,
when the legs it reads survive the cleaning (`SLCase.Valid.other_face_match`): the stripped state reads its entries
as before (`SLCase.Valid.other_strip`), the cleaning keeps a face whose legs survive (`FaceForm.eq_of_survive`,
`clean₃_seg_of_survive`), and the record reads its entries, carried through the move, as before
(`sl_other_entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Match

theorem exists_map_eq_sl {legs : List ℕ} (hn : legs.Nodup) {A : List ℕ} (hl : A.length = legs.length) :
    ∃ ℓ : ℕ → ℕ, legs.map ℓ = A := by
  refine ⟨fun n => A.getD (legs.idxOf n) 0, ?_⟩
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getD_eq_getElem?_getD]
  rw [List.Nodup.idxOf_getElem hn, List.getElem?_eq_getElem h₂]
  rfl

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **The surviving darts after the shaded doubled leaf** are those the code keeps. -/
theorem SLCase.Valid.keep_iff {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hde : DenotesE Kt K r nm e st) :
    ∀ x : D, (∃ z, (k.move₁.cut k.S₀.C).flag z = x) ↔ ubKeep r.graph (e y) (e x) = true := by
  obtain ⟨-, ⟨hL, hR, hS, hC, -⟩, -⟩ := hde
  cases h with
  | lx pl he fresh move₁ dat => ?_
  | lxo pl he fresh move₁ dat w L hWo => ?_
  | ly pl he fresh move₁ dat => ?_
  | lyo pl he fresh move₁ dat w L hWo => ?_
  | lyd pl he fresh move₁ dat => ?_
  all_goals
    obtain ⟨-, -, -, -, -, -, h6⟩ := ubCode_leaf_cut' (C := ((st.liftAt c).blNorm y _).C) e hL hR hS hC move₁
      (n := (e y).val) (by rw [he])
    exact h6

/-- **The stripped state after the shaded doubled leaf keeps the invariant, with one face piece**, when it has a
dart. -/
theorem SLCase.Valid.strip_uinv (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c)
    {y : D} (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k) (hne : Nonempty k.Dart) :
    UInv Kt letters decs PM (k.next Kt).strip ∧ ∃ ds' : List k.Dart, (k.next Kt).strip.pieces = [.face ds'] := by
  have hpcs : ∀ (s : Bool) {K : OpenCut ((st.liftAt c).blNorm y s).S ((st.liftAt c).blNorm y s).C},
      ∃ ds' : List K.Dart, (((st.liftAt c).blNorm y s).pieces).map (Piece.pullTo K.flag) = [.face ds'] := by
    intro s K
    rw [blNorm_pieces_lift, hp, pieces_rotateBy_face]
    exact ⟨_, rfl⟩
  cases h with
  | lx pl _ fresh move₁ dat =>
    refine ⟨(lx_unmarked hu hp spot laws hcl hb move hcd dat fresh move₁).1, ?_⟩
    exact hpcs false
  | lxo pl _ fresh move₁ dat w L hWo =>
    refine ⟨(lxo_unmarked hu hp spot laws hcl hb move hcd dat hWo fresh move₁).1, ?_⟩
    exact hpcs false
  | ly pl _ fresh move₁ dat =>
    refine ⟨(ly_unmarked hu hp spot laws hcl hb move hcd dat fresh move₁).1, ?_⟩
    exact hpcs true
  | lyo pl _ fresh move₁ dat w L hWo =>
    refine ⟨(lyo_unmarked hu hp spot laws hcl hb move hcd dat hWo fresh move₁).1, ?_⟩
    exact hpcs true
  | lyd pl _ fresh move₁ dat =>
    obtain ⟨hE, -⟩ := lyd_unmarked hu hp spot laws hcl hb move hcd dat fresh move₁
    exact (hE.false hne.some).elim

theorem entry_eq_of_sl {E : Type} [Fintype E] [DecidableEq E] (t t' : OState E) (hS : t'.S.right = t.S.right)
    (hfr : ∀ x, t'.fringes x = t.fringes x) (z z' : E) (hseg : t'.seg (t.S.right z') = t.seg (t.S.right z')) :
    t'.frame.dc.entry z z' = t.frame.dc.entry z z' := by
  show Deco.entry t'.deco z z' = Deco.entry t.deco z z'
  simp only [Deco.entry, Deco.fringeLegs, OState.deco, hS, hfr, hseg]

theorem entry_sub_chain_sl {E : Type} (dc : Deco E) : ∀ (p : E) (L : List E), ∀ pr ∈ SymPlGH.Decision.Even.Open.pairsOf p L,
    ∀ x ∈ dc.entry pr.1 pr.2, x ∈ dc.chain p L
  | _, [], pr, h, _, _ => absurd h List.not_mem_nil
  | p, w :: L, pr, h, x, hx => by
    rw [Deco.chain_cons]
    simp only [SymPlGH.Decision.Even.Open.pairsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ (entry_sub_chain_sl dc w L pr h x hx)

theorem pairsOf_eq_zip_sl {E : Type} : ∀ (p : E) (L : List E), SymPlGH.Decision.Even.Open.pairsOf p L = L.zip (p :: L.dropLast)
  | _, [] => rfl
  | p, [w] => rfl
  | p, w :: w' :: L => by
    rw [show SymPlGH.Decision.Even.Open.pairsOf p (w :: w' :: L) = (w, p) :: SymPlGH.Decision.Even.Open.pairsOf w (w' :: L) from rfl, pairsOf_eq_zip_sl w (w' :: L)]
    simp [List.dropLast_cons_cons]

/-- **The white corner at `right x` is read by the face of `x`.** -/
theorem seg_sub_reading_sl {E : Type} [Fintype E] [DecidableEq E] {t : OState E} {L : List E}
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
    rw [pairsOf_eq_zip_sl, ← hrot]
    have : (L.zip (L.rotate (L.length - 1)))[i']'(by simp; omega) = (L[i'], L[i]) := by
      rw [List.getElem_zip]; simp only [hpred]
    rw [← this]; exact List.getElem_mem _
  unfold Deco.reading
  rw [hg]
  exact entry_sub_chain_sl t.deco g L _ hmem y (List.mem_append_right _ hy)

/-- **An inner white face of the record other than `W` after the shaded doubled leaf**: matched before the move by
an inner white face of the state, it is matched after the move, its entries carried through the move, by an inner
white face of the state after the move, when the legs it reads after the move survive the cleaning. -/
theorem SLCase.Valid.other_face_match_at (hK : K.DetachedLocal) {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hs : StageInv K letters r)
    (hcl : st.Clean) (move : LeafAt st.S st.OuterP (fun _ => False) y) (ha : Applies r .shadedLeaf (e y).val)
    (hf : r.graph.slFinal (e y).val = false) (hFsd : r.FormsSound K Kt) {r' : Record} (hext : r.Extends r')
    (hprog : ∃ m, r'.program = r.slProgram (e y).val ++ m) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z)))
    {j : ℕ} (hj : j < r.faces.length) (hjW : j ≠ faceOf r (r.graph.L (e y).val)) {w : WRec D}
    (hw : w ∈ st.whites)
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[j]) w.ds w.R (st.frame.dc.reading w.ds))
    (hsurv : ∀ n ∈ readingLegs r'.program (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (Record.faceReading (r.slFi (e y).val (r.faces[j]))), n ∈ (k.final Kt).legs)
    (w₁ w' : WRec k.Dart) (hw₁ds : w₁.ds = pullList (k.move₁.cut k.S₀.C).flag w.ds) (hw₁R : ∀ l, w₁.R l = w.R l)
    (hw'ds : w'.ds = w₁.ds)
    (hFF : FaceForm Kt (k.next Kt).strip ((k.next Kt).strip.clean₃ Kt) w₁.ds w₁.R w'.R) :
    FaceMatch K r' (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
      (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.slFi (e y).val (r.faces[j])) w'.ds w'.R
      ((k.final Kt).frame.dc.reading w'.ds) := by
  set f := r.faces[j] with hfdef
  have hfm : f ∈ r.faces := List.getElem_mem hj
  set K' := k.move₁.cut k.S₀.C with hK'
  set nm' := slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  have hFS := slFaceShape_of_denotes hd hu hrun ha hf
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  -- the face does not hold the mate of the tip
  have hm₀ := hm
  obtain ⟨-, j₀, t₀, hds, hrd₀, -⟩ := hm
  have hny : st.S.right y ∉ w.ds := by
    intro hm'
    rw [hds, List.mem_rotate] at hm'
    have h₁ := mem_face_of_dartsOf e hm'
    have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := by
      obtain ⟨M, -, hM⟩ := hFS.ends
      exact List.mem_rotate.mp (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val)
        (r.graph.L (e y).val)).1 by rw [hM]; simp)
    rw [hR] at h₁
    exact hjW (sb_face_idx_unique (ds := Prod.fst) hrun.facesNodup.1 ([], [], 0) hj hFS.W_lt
      (by rw [List.getD_eq_getElem _ _ hj]; exact h₁) hRW)
  have hentS := SymPlGH.Decision.Even.Open.SLCase.Valid.strip_entry_off h hu move
    (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1 (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).2 hny
  -- the darts of the face survive
  have hkeep := SLCase.Valid.keep_iff h hd
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hrun.facesNodup.2.1 f hfm i hi
  have hdarts : ∀ i ∈ f.1, i < r.graph.count ∧ ubKeep r.graph (e y) i = true := by
    intro i hi
    refine ⟨hlt i hi, ?_⟩
    obtain ⟨M, -, hM⟩ := hFS.ends
    have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := List.mem_rotate.mp
      (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val) (r.graph.L (e y).val)).1 by rw [hM]; simp)
    have hW' : r.faces.getD (faceOf r (r.graph.L (e y).val)) ([], [], 0) = r.slW (e y).val := rfl
    have hgj : r.faces.getD j ([], [], 0) = f := List.getD_eq_getElem _ _ hj
    have huq : ∀ {x : ℕ}, x ∈ f.1 → x ∈ (r.slW (e y).val).1 → False := fun hx hx' => hjW
      (sb_face_idx_unique (ds := Prod.fst) hrun.facesNodup.1 ([], [], 0) hj hFS.W_lt (by rw [hgj]; exact hx)
        (by rw [hW']; exact hx'))
    rw [ubKeep_iff, hFS.RF]
    exact ⟨fun e₁ => (hFS.bigon_out f hfm).1 (e₁ ▸ hi), fun e₁ => (hFS.bigon_out f hfm).2 (e₁ ▸ hi),
      fun e₁ => huq hi (e₁ ▸ hRW), fun e₁ => huq hi (e₁ ▸ hFS.L_mem)⟩
  have hsurvD : ∀ x ∈ w.ds, ∃ z, K'.flag z = x := by
    intro x hx
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    exact (hkeep x).2 (hdarts _ (mem_face_of_dartsOf e this)).2
  have hne : Nonempty k.Dart := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ w.ds := by
      rcases hw' : w.ds with _ | ⟨x, _⟩
      · exact absurd hw' (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1.ne_nil
      · exact ⟨x, List.mem_cons_self⟩
    exact ⟨(hsurvD x hx).choose⟩
  rw [hw₁ds] at hw'ds hFF
  set L' := pullList K'.flag w.ds with hL'
  have hL'map : L'.map K'.flag = w.ds := pullList_map_of_surv _ hsurvD
  obtain ⟨hS₀, -⟩ := SLCase.Valid.base h
  -- the reading of the stripped state
  have hcyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) w.ds :=
    (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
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
    NormStep.applyAll (r.slParts (e y).val).steps (its.map (r.slRR (e y).val)) with hGdef
  have hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' (G its) = readingLegs r.program nm its := by
    intro its hits
    obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hits
    exact sl_other_entry_legs hd hu hrun hs ha hf k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy hprog hj hjW hk₁
  have hslFi : r.slFi (e y).val f = (f.1.map (rankBelow (ubKeep r.graph (e y))), f.2.1.map G, f.2.2) := rfl
  have hread : readingLegs r'.program nm' (Record.faceReading (r.slFi (e y).val f)) =
      readingLegs r.program nm (Record.faceReading f) := by
    rw [hslFi]
    simp only [Record.faceReading, readingLegs_flatten, List.map_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun its hits => hlegs its hits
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
  have hfrS : ∀ z : k.Dart, (k.next Kt).strip.fringes z = st.fringes (K'.flag z) := by intro z; cases h <;> rfl
  have hfrF := SLCase.Valid.final_fringes h hd hrun hu hcl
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
  -- the map
  have hX : itemLegs ((k.next Kt).strip.deco.reading L') = itemLegs (st.deco.reading w.ds) := by
    have : (k.next Kt).strip.deco.reading L' = st.deco.reading w.ds := hrdS
    rw [this]
  have hXlen : (itemLegs (st.deco.reading w.ds)).length = (readingLegs r.program nm (Record.faceReading f)).length := by
    have : st.deco.reading w.ds = st.frame.dc.reading w.ds := rfl
    rw [this, hrd₀, itemLegs_rotate, itemLegs_map_inl, List.length_rotate]
  have hXnd : (itemLegs (st.deco.reading w.ds)).Nodup :=
    uinv_reading_legs_nodup hu (List.mem_append_left _ (List.mem_map_of_mem hw))
  have hR : ∀ l : List ℕ, l.length = (readingLegs r.program nm (Record.faceReading f)).length → w'.R l = w.R l := by
    intro l hl
    obtain ⟨ℓ, hℓ⟩ := exists_map_eq_sl hXnd (by rw [hl, hXlen])
    rw [← hℓ, ← hX, hRF ℓ, hX, hw₁R]
  -- the face after the move
  have hcar := faceMatch_carried e e' K'.flag (rankBelow (ubKeep r.graph (e y))) he' (ubKeep r.graph (e y)) hkeep
    (entry' := (k.final Kt).frame.dc.entry) (R' := w'.R) hm₀ hdarts (fun p hp => hentF p.1 p.2 ?_) G hlegs hcont hR
  · have hltr : (k.final Kt).ltr = st.ltr := by
      show ((k.next Kt).strip.clean₃ Kt).ltr = st.ltr
      rw [(clean₃_kept Kt (k.next Kt).strip).2.2.2.2.2.1]; cases h <;> rfl
    rw [hltr, hslFi, hw'ds]
    have hrdF' : (k.final Kt).frame.dc.reading L' = st.frame.dc.reading w.ds := by
      show ((k.next Kt).strip.clean₃ Kt).deco.reading L' = st.deco.reading w.ds
      rw [hrdF]; exact hrdS
    rw [hrdF']
    exact hcar
  · have hLD := dartsOf_rank e e' K'.flag (rankBelow (ubKeep r.graph (e y))) he' (ubKeep r.graph (e y)) hkeep f.1 hdarts
    have h₂ := (List.of_mem_zip hp).2
    rw [List.mem_rotate] at h₂
    have : K'.flag p.2 ∈ dartsOf e f.1 := by rw [← hLD]; exact List.mem_map_of_mem h₂
    rw [hds, List.mem_rotate]; exact this

/-- **An inner white face of the record other than `W` after the shaded doubled leaf**: matched before the move by
an inner white face of the state, it is matched after the move, its entries carried through the move, by an inner
white face of the state after the move, when the legs it reads after the move survive the cleaning. -/
theorem SLCase.Valid.other_face_match (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hs : StageInv K letters r)
    (hcl : st.Clean) {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) (ha : Applies r .shadedLeaf (e y).val)
    (hf : r.graph.slFinal (e y).val = false) (hFsd : r.FormsSound K Kt) {r' : Record} (hext : r.Extends r')
    (hprog : ∃ m, r'.program = r.slProgram (e y).val ++ m) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z)))
    {j : ℕ} (hj : j < r.faces.length) (hjW : j ≠ faceOf r (r.graph.L (e y).val)) {w : WRec D}
    (hw : w ∈ st.whites)
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[j]) w.ds w.R (st.frame.dc.reading w.ds))
    (hsurv : ∀ n ∈ readingLegs r'.program (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (Record.faceReading (r.slFi (e y).val (r.faces[j]))), n ∈ (k.final Kt).legs) :
    ∃ w' ∈ (k.final Kt).whites, FaceMatch K r' (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
      (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.slFi (e y).val (r.faces[j])) w'.ds w'.R
      ((k.final Kt).frame.dc.reading w'.ds) := by
  have hm₁ := hm
  have hFS := slFaceShape_of_denotes hd hu hrun ha hf
  obtain ⟨-, j₀, -, hds, -⟩ := hm
  have hny : st.S.right y ∉ w.ds := by
    intro hm'
    rw [hds, List.mem_rotate] at hm'
    have h₁ := mem_face_of_dartsOf e hm'
    have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := by
      obtain ⟨M, -, hM⟩ := hFS.ends
      exact List.mem_rotate.mp (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val)
        (r.graph.L (e y).val)).1 by rw [hM]; simp)
    rw [hd.2.1.2.1] at h₁
    exact hjW (sb_face_idx_unique (ds := Prod.fst) hrun.facesNodup.1 ([], [], 0) hj hFS.W_lt
      (by rw [List.getD_eq_getElem _ _ hj]; exact h₁) hRW)
  obtain ⟨-, w₁, hw₁, hw₁ds, hw₁R⟩ := SymPlGH.Decision.Even.Open.SLCase.Valid.other_strip h hu move hw hny
  set f := r.faces[j] with hfdef
  have hfm : f ∈ r.faces := List.getElem_mem hj
  set K' := k.move₁.cut k.S₀.C with hK'
  have hkeep := SLCase.Valid.keep_iff h hd
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hrun.facesNodup.2.1 f hfm i hi
  have hdarts : ∀ i ∈ f.1, i < r.graph.count ∧ ubKeep r.graph (e y) i = true := by
    intro i hi
    refine ⟨hlt i hi, ?_⟩
    obtain ⟨M, -, hM⟩ := hFS.ends
    have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := List.mem_rotate.mp
      (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val) (r.graph.L (e y).val)).1 by rw [hM]; simp)
    have hW' : r.faces.getD (faceOf r (r.graph.L (e y).val)) ([], [], 0) = r.slW (e y).val := rfl
    have hgj : r.faces.getD j ([], [], 0) = f := List.getD_eq_getElem _ _ hj
    have huq : ∀ {x : ℕ}, x ∈ f.1 → x ∈ (r.slW (e y).val).1 → False := fun hx hx' => hjW
      (sb_face_idx_unique (ds := Prod.fst) hrun.facesNodup.1 ([], [], 0) hj hFS.W_lt (by rw [hgj]; exact hx)
        (by rw [hW']; exact hx'))
    rw [ubKeep_iff, hFS.RF]
    exact ⟨fun e₁ => (hFS.bigon_out f hfm).1 (e₁ ▸ hi), fun e₁ => (hFS.bigon_out f hfm).2 (e₁ ▸ hi),
      fun e₁ => huq hi (e₁ ▸ hRW), fun e₁ => huq hi (e₁ ▸ hFS.L_mem)⟩
  have hsurvD : ∀ x ∈ w.ds, ∃ z, K'.flag z = x := by
    intro x hx
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    exact (hkeep x).2 (hdarts _ (mem_face_of_dartsOf e this)).2
  have hne : Nonempty k.Dart := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ w.ds := by
      rcases hw' : w.ds with _ | ⟨x, _⟩
      · exact absurd hw' (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1.ne_nil
      · exact ⟨x, List.mem_cons_self⟩
    exact ⟨(hsurvD x hx).choose⟩
  obtain ⟨hUs, ds', hps⟩ := SLCase.Valid.strip_uinv laws hcp hu hp spot hb move hcd h hne
  have hfc := white_clean₃_form laws hUs hps
  obtain ⟨w', hw', hw'ds, hFF⟩ := exists_forall₂_left_of_mem hfc.flip w₁ hw₁
  exact ⟨w', hw', SLCase.Valid.other_face_match_at hK h hd hu hrun hs hcl move ha hf hFsd
    hext hprog e' he' hj hjW hw hm₁ hsurv w₁ w' hw₁ds hw₁R hw'ds hFF⟩

end Match

end SymPlGH.Paper.Section14Record
