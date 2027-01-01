module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedFace

/-!
# The merged face after the shaded doubled leaf, `W` outer (Lemma 14.9(b), proof of Lemma 14.23)

When `W` is the outer face, the merged face `L_m` of the stripped state after the move is its one face piece, before
and after the cleaning; its reading reads the legs `blP`, `blC₁`, `blC₂` reversed and `blH` (`outer_reading_W`), its
outer content retires the closed tree of the leaf (`SLCase.outer_value_sl`, `blMap_at_sl`), which the content of `W`
through the pipeline reads (`SlAt.rf₄_sum`); so the legs of the outer face after the cleaning are those left by the
closings, and its outer map at every labelling valid on them is the content of the closings (`SlAt.merged_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem mem_rev_mid_sl {a b c d : List ℕ} {n : ℕ} (h : n ∈ a ++ b ++ c ++ d) : n ∈ a ++ b ++ c.reverse ++ d := by
  simp only [List.mem_append, List.mem_reverse] at h ⊢
  exact h

section Outer

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The reading of `W` after the shaded doubled leaf**, `W` the outer face, the marks stripped: the legs before the
block, the new legs of the graft at the hub, and the white corner of the hub. -/
theorem outer_reading_W {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D} {s : Bool}
    (dat : BLBase S₀ pl s) (move₁ : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl s)) (fresh : BBFresh Kt S₀ pl)
    {w : D} {L : List D} (hWo : Piece.face (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L) ∈ S₀.pieces)
    {ws : List (WRec D)} {ps : List (SymPlGH.Decision.Even.Open.Piece D)} {om : List ℕ → ℂ} :
    itemLegs ((SLCase.next Kt ⟨S₀, pl, s, move₁, ws, ps, om⟩).strip.frame.dc.reading
          (pullList (move₁.cut S₀.C).flag (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L))) =
      S₀.blP pl s w L ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ itemLegs (S₀.seg (S₀.blH pl s)) := by
  set K := move₁.cut S₀.C with hKdef
  have hK : S₀.BBCut pl K := dat.leafCut inv move₁
  have hW := BLBase.memW_outer hWo
  obtain ⟨cyc, -⟩ := inv.white_face hW
  have out₁ : ∀ e, K.flag e ≠ S₀.S.right (S₀.blU pl s) := fun e he => by
    have hk := (hK _).mp ⟨e, he⟩
    rcases (S₀.bl_re_iff pl s (S₀.S.right (S₀.blU pl s))).mpr (.inl rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have out₂ : ∀ e, K.flag e ≠ S₀.blR pl s := fun e he => by
    have hk := (hK _).mp ⟨e, he⟩
    rcases (S₀.bl_re_iff pl s (S₀.blR pl s)).mpr (.inr rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have hread : (SLCase.next Kt ⟨S₀, pl, s, move₁, ws, ps, om⟩).strip.frame.dc.reading
        (pullList K.flag (S₀.S.right (S₀.blU pl s) :: S₀.blR pl s :: w :: L)) =
      ((S₀.bbDeco pl Kt).reading (w :: L)).filter notMark := by
    show ((SLCase.next Kt _).deco.stripSeg).reading _ = _
    rw [Deco.stripSeg_reading]
    congr 1
    show (S₀.blNext pl Kt s K _ _ _).deco.reading _ = _
    rw [OState.blNext_reading, pullList_cons_out _ out₁, pullList_cons_out _ out₂,
      pullList_map_of_surv _ (dat.surv_run inv hW hK)]
  rw [hread, itemLegs_filter_notMark]
  exact (dat.bl_reading_legs inv fresh (Kt := Kt) cyc).2

/-- **The map after the retirement at a reading with the new legs between two parts**: the sum over the assignments
`k` of the letters of the block of the old map at `A k B` times the state of the closed tree at `k` and the labels of
the new legs. -/
theorem blMap_at_sl (S₀ : OState D) (pl : BBPlan D) (s : Bool) (R : List ℕ → ℂ) (A B : List ℕ) (ℓ : ℕ → ℕ) :
    S₀.blMap pl Kt s R A.length ((A ++ pl.blC₁ s ++ (pl.blC₂ s).reverse ++ B).map ℓ) =
      sumOver Kt.dim ((S₀.blK pl s).map S₀.ltr) fun k =>
        R (A.map ℓ ++ k ++ B.map ℓ) *
          closedStateOn (Kt.strand s) Kt.dim ((pl.blD₁ s ++ pl.blD₂ s).map S₀.ltr) (S₀.blK pl s).length (pl.blT s)
            (S₀.blG pl Kt s) (S₀.blKc pl s) (k ++ (pl.blC₁ s).map ℓ ++ (pl.blC₂ s).map ℓ) := by
  unfold OState.blMap retireMap
  simp only [List.map_append, List.append_assoc, List.map_reverse]
  have t : ∀ (u v : List ℕ) (n : ℕ), u.length = n → (u ++ v).take n = u ∧ (u ++ v).drop n = v :=
    fun u v n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t (A.map ℓ) _ _ (by simp)).1, (t (A.map ℓ) _ _ (by simp)).2,
    (t ((pl.blC₁ s).map ℓ) _ _ (by simp)).1, (t ((pl.blC₁ s).map ℓ) _ _ (by simp)).2,
    (t (((pl.blC₂ s).map ℓ).reverse) _ _ (by simp)).1, (t (((pl.blC₂ s).map ℓ).reverse) _ _ (by simp)).2,
    List.reverse_reverse]

end Outer

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The merged face after the shaded doubled leaf, `W` outer**: the pulled darts `w, L` of `W` are the one face
piece of the stripped state after the move and of the state after the move; the legs of its reading after the
cleaning are those left by the closings of the removed crossings of the hub on the merged reading before the normal
forms, whose legs are distinct; and the outer map at every labelling valid on them is the content of the closings. -/
theorem merged_outer (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hL : ∀ it ∈ r.slReading₀ d,
      (it.legs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).map st.ltr = r.slVf d it)
    {w : D} {L : List D} (dat : BLBase k.S₀ k.pl k.s)
    (hWo : Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∈ k.S₀.pieces)
    (hws : k.ws = k.S₀.whites) (hps : k.ps = k.S₀.pieces)
    (hom : k.om = k.S₀.blOM k.pl Kt k.s (k.move₁.cut k.S₀.C) k.S₀.whites)
    (hSL : itemLegs ((k.next Kt).strip.deco.reading (pullList (k.move₁.cut k.S₀.C).flag (w :: L))) =
      readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d))
    (hghost : pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∈
        (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces →
      pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces →
      h.GhostSides (pullList (k.move₁.cut k.S₀.C).flag (w :: L))) :
    (k.next Kt).strip.pieces = [.face (pullList (k.move₁.cut k.S₀.C).flag (w :: L))] ∧
      (k.final Kt).pieces = [.face (pullList (k.move₁.cut k.S₀.C).flag (w :: L))] ∧
      itemLegs ((k.final Kt).deco.reading (pullList (k.move₁.cut k.S₀.C).flag (w :: L))) =
        readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slCl ops scale d N).2.2 ∧
      (readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d)).Nodup ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slCl ops scale d N).2.2, ℓ n < K.A.dim (st.ltr n).1) →
        (k.final Kt).outerMap ((itemLegs (k.final Kt).frame.outerReading).map ℓ) =
          (nodeValue K (r.slCl ops scale d N).1 (r.slCl ops scale d N).2.1.node).f
            ((readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
              (r.slCl ops scale d N).2.2).map ℓ) [] := by
  have hrun := h.run
  have hs := h.stageInv
  have hdim : K.A.dim = Kt.dim := h.den.1
  have fresh := SLCase.Valid.fresh h.valid
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have hltr : k.S₀.ltr = st.ltr := by rw [SLCase.Valid.S₀_eq h.valid]; rfl
  set K' := k.move₁.cut k.S₀.C with hK'
  set Lm := pullList K'.flag (w :: L) with hLm
  set P := k.S₀.blP k.pl k.s w L with hP
  set Kb := k.S₀.blK k.pl k.s with hKb
  set H := itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) with hH
  set Wd := k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L with hWd
  -- the state after the move
  have e₀ : k.next Kt = k.S₀.blNext k.pl Kt k.s K' k.S₀.whites k.S₀.pieces
      (k.S₀.blOM k.pl Kt k.s K' k.S₀.whites) := by
    show k.S₀.blNext k.pl Kt k.s K' k.ws k.ps k.om = _
    rw [hws, hps, hom]
  have hKc : k.S₀.BBCut k.pl K' := dat.leafCut inv k.move₁
  have out₁ : ∀ z, K'.flag z ≠ k.S₀.S.right (k.S₀.blU k.pl k.s) := fun z hz => by
    have hk := (hKc _).mp ⟨z, hz⟩
    rcases (k.S₀.bl_re_iff k.pl k.s (k.S₀.S.right (k.S₀.blU k.pl k.s))).mpr (.inl rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have out₂ : ∀ z, K'.flag z ≠ k.S₀.blR k.pl k.s := fun z hz => by
    have hk := (hKc _).mp ⟨z, hz⟩
    rcases (k.S₀.bl_re_iff k.pl k.s (k.S₀.blR k.pl k.s)).mpr (.inr rfl) with h' | h'
    · exact hk.2.2.1 h'
    · exact hk.2.2.2 h'
  have hLm' : pullList K'.flag Wd = Lm := by
    rw [hWd, pullList_cons_out _ out₁, pullList_cons_out _ out₂]
  -- the one piece of the normal form of the lift is `W`
  have hp₀ : k.S₀.pieces = [.face Wd] := by
    obtain ⟨X, hX⟩ : ∃ X, k.S₀.pieces = [.face X] := by
      rw [SLCase.Valid.S₀_eq h.valid, blNorm_pieces_lift, h.pieces, pieces_rotateBy_face]
      exact ⟨_, rfl⟩
    rw [hX] at hWo ⊢
    rw [List.mem_singleton, Piece.face.injEq] at hWo
    rw [hWo]
  have hpS : (k.next Kt).strip.pieces = [.face Lm] := by
    show (k.next Kt).pieces = _
    rw [e₀]
    show k.S₀.pieces.map (Piece.pullTo K'.flag) = _
    rw [hp₀, ← hLm']
    rfl
  have hpF : (k.final Kt).pieces = [.face Lm] := by
    rw [show k.final Kt = (k.next Kt).strip.clean₃ Kt from rfl, (clean₃_kept Kt _).2.2.1]; exact hpS
  have hrdO : itemLegs ((k.next Kt).strip.deco.reading Lm) = P ++ k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse ++ H := by
    rw [e₀, ← hLm']
    exact outer_reading_W inv dat k.move₁ fresh hWo
  -- the stripped state and its cleaning
  have hdeg := sl_deg_of_final h.den (show r.graph.slFinal (e y).val = false by rw [h.dart]; exact hf)
  obtain ⟨a, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  obtain ⟨hUs, -⟩ := SLCase.Valid.strip_uinv laws hcp h.uinv h.pieces h.spot h.black h.move h.away h.valid ⟨a.root⟩
  have hFO := outer_clean₃_form laws hUs hpS
  have hFV := FaceForm.outerV hpS hpF hFO (fun _ => 0) (G := fun ℓ => (k.next Kt).strip.frame.outerVal Kt (fun _ => 0) ℓ)
    (fun _ => rfl)
  -- the parts of `W`
  have hd0 := h.dart
  subst hd0
  obtain ⟨-, p2, p3, p4, p5, -, hO⟩ :=
    sl_W_reading_outer h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid dat fresh hWo
  obtain ⟨-, -, -, -, -, hmem, -, -⟩ :=
    sl_W_core_outer h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid hWo
  obtain ⟨cyc, -⟩ := inv.white_face (BLBase.memW_outer hWo)
  have hndW : (P ++ Kb ++ H).Nodup := by
    have := inv.reading_legs_nodup (BLBase.memW_outer hWo)
    rwa [(dat.bl_reading_legs inv fresh (Kt := Kt) cyc).1] at this
  have hLmP : Lm ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces :=
    List.mem_append_right _ (by rw [hpS]; simp [facePieces])
  have hndS : (itemLegs ((k.next Kt).strip.deco.reading Lm)).Nodup := uinv_reading_legs_nodup hUs hLmP
  have hnd₀ : (readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (r.slReading₀ (e y).val)).Nodup := by rw [← hSL]; exact hndS
  have hLP : readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (r.slReading₀ (e y).val) = P ++ k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse ++ H := hSL.symm.trans hrdO
  have hblk := sl_close_blocks ops test scale h.den h.uinv hrun hs h.applies hf hop
  have hok := sl_closeOK_of_letters h.den h.uinv hrun hs h.applies hf ops test scale hop
    (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) st.ltr hL
  have hdims : (rfVal K (r.slRf₄ ops scale (e y).val N)).tgt.map (fun a => K.A.dim a.1) =
      legDims K.A.dim st.ltr (readingLegs (r.slProgram (e y).val)
        (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ (e y).val)) := by
    rw [h.rf₄_tgt laws hcp hK PL ops M hbl hBF hf hN dat p2 p3 p4 hmem, hLP, hltr]
    unfold legDims
    rw [List.map_map]
    rfl
  have hrg : (k.next Kt).strip.frame.ldim Kt = fun m => K.A.dim (st.ltr m).1 := by
    funext m
    show Kt.dim ((k.next Kt).strip.ltr m).1 = _
    rw [hdim, ← hltr]
    rfl
  have hFdef : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ readingLegs (r.slProgram (e y).val)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ (e y).val),
        ℓ' n < K.A.dim (st.ltr n).1) →
      (rfVal K (r.slRf₄ ops scale (e y).val N)).f ((readingLegs (r.slProgram (e y).val)
        (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ (e y).val)).map ℓ') [] =
        (k.next Kt).strip.frame.outerVal Kt (fun _ => 0) ℓ' := by
    intro ℓ' hℓ'
    rw [hLP] at hℓ'
    obtain ⟨A, B, hoA, hBA, -, hvalO⟩ := SLCase.outer_value_sl inv dat k.move₁ fresh hWo hp₀ (fun _ => 0) ℓ'
    have hAB : ∀ n ∈ itemLegs A ++ itemLegs B, n ∈ P ++ H := by
      intro n hn
      have h1 : n ∈ itemLegs B ++ itemLegs A :=
        (List.mem_append.mp hn).elim (fun h' => List.mem_append_right _ h') (fun h' => List.mem_append_left _ h')
      rw [hBA] at h1
      exact (List.mem_append.mp h1).elim (fun h' => List.mem_append_right _ h') (fun h' => List.mem_append_left _ h')
    have hvO : (k.next Kt).strip.frame.outerVal Kt (fun _ => 0) ℓ' =
        k.S₀.blMap k.pl Kt k.s k.S₀.outerMap (itemLegs A).length
          ((itemLegs A ++ k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse ++ itemLegs B).map ℓ') := by
      rw [e₀]; exact hvalO
    rw [hvO, blMap_at_sl, hLP, h.rf₄_sum laws hcp hK PL ops M hbl hT hBF hf hN dat p2 p3 p4 p5 hmem hndW ℓ'
      (fun n hn => by rw [hltr]; exact hℓ' n (mem_rev_mid_sl hn)),
      hdim]
    refine sumOver_congr _ _ fun kk hkk => ?_
    congr 1
    have hkl : kk.length = Kb.length := by have := hkk.length_eq; simpa using this.symm
    have hnd' := List.nodup_append.mp hndW
    have hnd'' := List.nodup_append.mp hnd'.1
    have hoff : ∀ n ∈ P ++ H, assign ℓ' Kb kk n = ℓ' n := by
      intro n hn
      refine assign_of_not_mem ℓ' Kb kk fun hK' => ?_
      rcases List.mem_append.mp hn with hn | hn
      · exact hnd''.2.2 n hn n hK' rfl
      · exact hnd'.2.2 n (List.mem_append_right _ hK') n hn rfl
    have hKm : Kb.map (assign ℓ' Kb kk) = kk := map_assign ℓ' Kb kk hnd''.2.1 hkl
    have hvK : ∀ n ∈ Kb, assign ℓ' Kb kk n < K.A.dim (st.ltr n).1 := by
      refine forall_of_valid_map_sl (ltr := st.ltr) ?_
      rw [hKm, hdim, ← hltr]; exact hkk
    rw [← hO (assign ℓ' Kb kk) (valid_map_sb fun n hn => ?_)]
    · rw [hoA, SymPlGH.Decision.Even.Open.itemLegs_append, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.map_append, List.map_append, hKm,
        List.map_congr_left fun n hn => hoff n (hAB n (List.mem_append_left _ hn)),
        List.map_congr_left fun n hn => hoff n (hAB n (List.mem_append_right _ hn))]
    · have hn' : n ∈ Kb ++ H ++ P := by rw [← p5]; exact List.mem_rotate.mpr hn
      simp only [List.mem_append] at hn'
      rcases hn' with (hn' | hn') | hn'
      · exact hvK n hn'
      · rw [hoff n (List.mem_append_right _ hn')]; exact hℓ' n (by simp [hn'])
      · rw [hoff n (List.mem_append_left _ hn')]; exact hℓ' n (by simp [hn'])
  obtain ⟨hfl, hclL, hV⟩ := h.merged_value_core laws hcp hK PL ops M hbl hBF hf hN hUs hFV st.ltr hrg hok hblk
    hSL hnd₀ hdims (hghost hLmP (by rw [hpF]; exact List.mem_append_right _ (by simp [facePieces]))) hFdef
  have hlegs : itemLegs ((k.final Kt).deco.reading Lm) = readingLegs (r.slProgram (e y).val)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slCl ops scale (e y).val N).2.2 := by
    rw [hfl, hSL, hclL]
  refine ⟨hpS, hpF, hlegs, hnd₀, fun ℓ hℓ => ?_⟩
  have := hV ℓ hℓ
  rw [← this, outerVal_of_pieces Kt _ hpF]

end SlAt

end SymPlGH.Paper.Section14Record
