module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedOuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafGhosts

/-!
# The merged face after the shaded doubled leaf is matched (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon, the merged face of the record after the shaded doubled leaf is matched by the merged face
of the state after the move (`FaceMatch`): its darts list it (`SlAt.slMerged_dartsOf`), its entries read the legs of
the record's entries, which lose the sides of the removed crossings of the hub (`sl_merged_entry_legs`), its reading
is the record's reading, and its map at every valid index list is the content of the closings (`SlAt.merged_inner`,
`SlAt.merged_outer`). When `W` is an inner face of the record the merged face is the first inner white face of the
state; otherwise it is the outer face (`SlAt.mergedMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem forall₂_mem_left_sl {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ (fun a b => R a b ∧ a ∈ l) l l'
  | [], [], .nil => .nil
  | a :: l, _ :: _, .cons h t =>
    .cons ⟨h, List.mem_cons_self⟩ ((forall₂_mem_left_sl t).imp fun _ _ ⟨h', hm⟩ => ⟨h', List.mem_cons_of_mem _ hm⟩)

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **`W` inner in the normal form of the lift**: the case of the move retires the closed tree of the leaf into the
map of `W` and keeps the pieces and the outer map. -/
theorem inner_case (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {w : D} {L : List D}
    {R : List ℕ → ℂ} {restW : List (WRec D)}
    (hWi : k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW) :
    BLBase k.S₀ k.pl k.s ∧
      k.ws = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L,
        k.S₀.blMap k.pl Kt k.s R (k.S₀.blP k.pl k.s w L).length⟩ :: restW ∧
      k.ps = k.S₀.pieces ∧ k.om = k.S₀.outerMap := by
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have hdeg := sl_deg_of_final h.den (show r.graph.slFinal (e y).val = false by rw [h.dart]; exact hf)
  obtain ⟨a, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  have hx : k.S₀.S.right (k.S₀.blU k.pl k.s) ∈ (k.S₀.whites.map (·.ds)).flatten := by rw [hWi]; simp
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    have e₁ := List.cons.inj (hWi.symm.trans dat.whites)
    have hds := congrArg WRec.ds e₁.1
    have hR := congrArg WRec.R e₁.1
    simp only at hds hR
    obtain ⟨hw, hL⟩ := List.cons.inj (List.cons.inj (List.cons.inj hds).2).2
    subst hw hL hR
    rw [e₁.2]
    exact ⟨dat.toBDCore.toBL, rfl, rfl, rfl⟩
  | ly pl he fresh move₁ dat =>
    have e₁ := List.cons.inj (hWi.symm.trans dat.whites)
    have hds := congrArg WRec.ds e₁.1
    have hR := congrArg WRec.R e₁.1
    simp only at hds hR
    obtain ⟨hw, hL⟩ := List.cons.inj (List.cons.inj (List.cons.inj hds).2).2
    subst hw hL hR
    rw [e₁.2]
    exact ⟨dat.toLYCore.toBL, rfl, rfl, rfl⟩
  | lxo pl he fresh move₁ dat w' L' hWo =>
    exact (inv.face_parts.2.2.2 _ hx (List.mem_flatten.mpr ⟨_, mem_facePieces hWo, List.mem_cons_self⟩)).elim
  | lyo pl he fresh move₁ dat w' L' hWo =>
    exact (inv.face_parts.2.2.2 _ hx (List.mem_flatten.mpr ⟨_, mem_facePieces hWo, List.mem_cons_self⟩)).elim
  | lyd pl he fresh move₁ dat =>
    have hE := (lyd_unmarked h.uinv h.pieces h.spot laws hcp h.black h.move h.away dat fresh move₁).1
    exact (hE.false a.root).elim

/-- **`W` outer in the normal form of the lift**: the case of the move keeps the inner white faces and the pieces and
retires the closed tree of the leaf into the outer map. -/
theorem outer_case (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {w : D} {L : List D}
    (hWo : Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∈ k.S₀.pieces) :
    BLBase k.S₀ k.pl k.s ∧ k.ws = k.S₀.whites ∧ k.ps = k.S₀.pieces ∧
      k.om = k.S₀.blOM k.pl Kt k.s (k.move₁.cut k.S₀.C) k.S₀.whites := by
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have hdeg := sl_deg_of_final h.den (show r.graph.slFinal (e y).val = false by rw [h.dart]; exact hf)
  obtain ⟨a, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  have hx : k.S₀.S.right (k.S₀.blU k.pl k.s) ∈ (facePieces k.S₀.pieces).flatten :=
    List.mem_flatten.mpr ⟨_, mem_facePieces hWo, List.mem_cons_self⟩
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    exact (inv.face_parts.2.2.2 _ (by
      rw [dat.whites]; exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem List.mem_cons_self, List.mem_cons_self⟩) hx).elim
  | ly pl he fresh move₁ dat =>
    exact (inv.face_parts.2.2.2 _ (by
      rw [dat.whites]; exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem List.mem_cons_self, List.mem_cons_self⟩) hx).elim
  | lxo pl he fresh move₁ dat w' L' hWo' => exact ⟨dat.toBL, rfl, rfl, rfl⟩
  | lyo pl he fresh move₁ dat w' L' hWo' => exact ⟨dat.toBL, rfl, rfl, rfl⟩
  | lyd pl he fresh move₁ dat =>
    have hE := (lyd_unmarked h.uinv h.pieces h.spot laws hcp h.black h.move h.away dat fresh move₁).1
    exact (hE.false a.root).elim

/-- **The merged face after the shaded doubled leaf is matched** (Lemma 14.9(b), proof of Lemma 14.23), away from
the final digon, when the items of the merged reading before the normal forms read their strings: by the outer face of the state after the move when `W` is the outer face of the record, and by its
first inner white face otherwise. -/
theorem mergedMatch_of_letters (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hL : ∀ it ∈ r.slReading₀ d,
      (it.legs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).map st.ltr = r.slVf d it) :
    MergedMatch ops scale N r' h := by
  obtain ⟨w, L, f, ds₀, R₀, rd₀, hfm, hm, hrot, cyc, hrU, hrR, hcase⟩ := h.W_listing laws hcp hf
  obtain ⟨hD, hnd, hDarts, hLmap, hentS, hSL⟩ := h.merged_reading hf hfm hm hrot cyc hrU hrR
  have hghost : pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces →
      pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces → h.GhostSides (pullList (k.move₁.cut k.S₀.C).flag (w :: L)) :=
    fun h₀ h₁ ps hps hpnd hside hrd hcov => (ghost_stubs laws hcp h hf h₀ h₁ hps hpnd hside hrd).2 hcov
  set nm' := slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  set K' := k.move₁.cut k.S₀.C with hK'
  set Lm := pullList K'.flag (w :: L) with hLm
  set CN := closeNames (r.slProgram d) nm' (r.slStubsH d) with hCN
  have hrun := h.run
  have hs := h.stageInv
  obtain ⟨N', hN', hprog, hexprs, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
  rw [hN] at hN'
  cases hN'
  -- the merged face of the record
  have hM2 : (r.slMerged ops scale d N).2.1 = r.slMents' d := rfl
  have hM3 : (r.slMerged ops scale d N).2.2 = (r.slCl ops scale d N).2.1.node := rfl
  have hcont : ∀ l, contentMap K r' (r.slMerged ops scale d N).2.2 l =
      (nodeValue K (r.slCl ops scale d N).1 (r.slCl ops scale d N).2.1.node).f l [] := by
    intro l
    unfold contentMap
    rw [hM3]
    simp only [nodeValue, hprog, hexprs]
  -- the closings on the merged reading
  obtain ⟨-, hclr, -⟩ := h.cl_value laws hK PL ops M hbl hBF hf hN hcp
  have hblk := sl_close_blocks ops test scale h.den h.uinv hrun hs h.applies hf hop
  -- the state after the move
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨-, -, hUf, -, -⟩ := h.final_inl laws hcp hf
  have hltr : (k.final Kt).ltr = st.ltr := by
    show ((k.next Kt).strip.clean₃ Kt).ltr = st.ltr
    rw [(clean₃_kept Kt (k.next Kt).strip).2.2.2.2.2.1]
    have hv := h.valid
    cases hv <;> rfl
  have hfr : ∀ x, ((k.next Kt).strip.clean₃ Kt).fringes x = (k.next Kt).strip.fringes x := fun x => by
    have h₁ := SLCase.Valid.final_fringes h.valid h.den hrun h.uinv h.clean x
    have h₂ : (k.next Kt).strip.fringes x = st.fringes (K'.flag x) := by
      have hv := h.valid
      cases hv <;> rfl
    exact h₁.trans h₂.symm
  -- the value of the merged face, by the side of `W`
  have key : ∀ (hLmF : Lm ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces)
      (hlegs : itemLegs ((k.final Kt).deco.reading Lm) =
        readingLegs (r.slProgram d) nm' (r.slCl ops scale d N).2.2)
      (hnd₀ : (readingLegs (r.slProgram d) nm' (r.slReading₀ d)).Nodup) (e' : k.Dart ≃ Fin r'.graph.count),
      (∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e (K'.flag z))) →
      dartsOf e' (r.slMerged ops scale d N).1 = Lm ∧
        List.Forall₂ (fun (ww : k.Dart × k.Dart) (its : List RItem) =>
            (k.final Kt).frame.dc.entry ww.1 ww.2 = (readingLegs r'.program nm' its).map Sum.inl)
          ((dartsOf e' (r.slMerged ops scale d N).1).zip ((dartsOf e' (r.slMerged ops scale d N).1).rotate
            ((dartsOf e' (r.slMerged ops scale d N).1).length - 1))) (r.slMerged ops scale d N).2.1 ∧
        (k.final Kt).frame.dc.reading Lm =
          (readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).map Sum.inl ∧
        readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N)) =
          readingLegs (r.slProgram d) nm' (r.slCl ops scale d N).2.2 ∧
        ∀ l : List ℕ, Valid K.A.dim ((readingLegs r'.program nm' (Record.faceReading
            (r.slMerged ops scale d N))).map (k.final Kt).ltr) l →
          ∃ ℓ : ℕ → ℕ, (readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).map ℓ = l ∧
            ∀ n ∈ readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N)),
              ℓ n < K.A.dim (st.ltr n).1 := by
    intro hLmF hlegs hnd₀ e' he'
    have hDm := h.slMerged_dartsOf hf hD hnd hDarts ops scale N e' he'
    -- the entries after the cleaning are legs
    have hcolF : ∀ z ∈ Lm, (k.final Kt).C.faceColour z = false := uinv_face_white hUf hLmF
    have hzw : ∀ pr ∈ Lm.zip (Lm.rotate (Lm.length - 1)), pr.2 ∈ Lm := fun pr hpr =>
      List.mem_rotate.mp (List.of_mem_zip hpr).2
    have hlegsF : ∀ pr ∈ Lm.zip (Lm.rotate (Lm.length - 1)),
        ∀ x ∈ (k.final Kt).deco.entry pr.1 pr.2, ∃ n, x = Sum.inl n := by
      intro pr hpr x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
      · refine hUf.seg_legs _ ?_ x hx
        show (k.final Kt).black ((k.final Kt).S.right pr.2) = false
        rw [OState.black_right]; exact hcolF _ (hzw pr hpr)
    -- the cleaning drops the names of the closed sides
    have hndS : (itemLegs ((k.next Kt).strip.deco.reading Lm)).Nodup := by rw [hSL]; exact hnd₀
    have hclL : readingLegs (r.slProgram d) nm' (r.slCl ops scale d N).2.2 =
        (readingLegs (r.slProgram d) nm' (r.slReading₀ d)).filter (fun n => decide (n ∉ CN)) := by
      rw [hclr]; exact filter_legs_of_blocks _ nm' _ _ hblk hnd₀ _ (fun _ hit => hit)
    have hCNe : itemLegs (((k.next Kt).strip.clean₃ Kt).deco.reading Lm) =
        (itemLegs ((k.next Kt).strip.deco.reading Lm)).filter (fun n => decide (n ∉ CN)) := by
      show itemLegs ((k.final Kt).deco.reading Lm) = _
      rw [hlegs, hclL, hSL]
    have hcl := clean_entries_filter Kt (k.next Kt).strip hfr hndS _ hCNe
    have hmel := sl_merged_entry_legs h.den h.uinv hrun hs h.applies hf ops test scale hop k.pl.zpx k.pl.zpy
      k.pl.zLx k.pl.zLy hnd₀
    have hentF : List.Forall₂ (fun (ww : k.Dart × k.Dart) (its : List RItem) =>
        (k.final Kt).frame.dc.entry ww.1 ww.2 = (readingLegs r'.program nm' its).map Sum.inl)
        (Lm.zip (Lm.rotate (Lm.length - 1))) (r.slMents' d) := by
      refine (forall₂_comp_sl (forall₂_mem_left_sl hentS) hmel).imp fun pr E ⟨E₀, ⟨hE, hpr⟩, hE'⟩ => ?_
      show (k.final Kt).deco.entry pr.1 pr.2 = _
      rw [SymPlGH.Decision.Even.Open.eq_map_inl_of_legs (hlegsF pr hpr)]
      refine congrArg (List.map Sum.inl) ?_
      show itemLegs (((k.next Kt).strip.clean₃ Kt).deco.entry pr.1 pr.2) = _
      rw [hcl pr hpr, hE, hE']
    have hrdF : (k.final Kt).frame.dc.reading Lm =
        (readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).map Sum.inl := by
      rw [reading_of_entries _ _ _ hentF]
      rfl
    have hl0 : readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N)) =
        readingLegs (r.slProgram d) nm' (r.slCl ops scale d N).2.2 := by
      have := congrArg itemLegs hrdF
      rw [itemLegs_map_inl] at this
      rw [← this, ← hlegs]
      rfl
    have hndF : (readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).Nodup := by
      have := uinv_reading_legs_nodup hUf hLmF
      have e₁ : itemLegs ((k.final Kt).deco.reading Lm) =
          readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N)) := by
        show itemLegs ((k.final Kt).frame.dc.reading Lm) = _
        rw [hrdF, itemLegs_map_inl]
      rw [e₁] at this
      exact this
    refine ⟨hDm, by rw [hDm]; exact hentF, hrdF, hl0, fun l hl => ?_⟩
    have hlen : l.length = (readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).length := by
      have := hl.length_eq; simpa using this.symm
    obtain ⟨ℓ, hℓ⟩ := exists_map_eq_sl hndF hlen
    refine ⟨ℓ, hℓ, fun n hn => ?_⟩
    rw [← hℓ, hltr] at hl
    exact forall_of_valid_map_sl hl n hn
  intro e' he'
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · -- `W` is the outer face of the record
    rcases hcase with ⟨h0', -⟩ | ⟨-, hWo⟩
    · exact (h0' h0).elim
    obtain ⟨dat, hws, hps, hom⟩ := h.outer_case laws hcp hf hWo
    obtain ⟨hpS, hpF, hlegs, hnd₀, hval⟩ := h.merged_outer laws hcp hK PL ops M hbl hT hBF hf hN hop hL dat hWo hws
      hps hom hSL hghost
    rw [← hLm] at hpS hpF hlegs
    have hLmF : Lm ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces := by
      rw [hpF]; exact List.mem_append_right _ (by simp [facePieces])
    obtain ⟨hDm, hent, hrd, hl0, hvalid⟩ := key hLmF hlegs hnd₀ e' he'
    set t := ((k.final Kt).deco.reading Lm).idxOf (Sum.inr markOne) + 1 with ht
    have hor : (k.final Kt).frame.outerReading =
        ((readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).map Sum.inl).rotate t := by
      rw [OState.outerReading_face hpF]
      unfold afterMark
      have : (k.final Kt).deco.reading Lm =
          (readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).map Sum.inl := hrd
      rw [← this]
    refine ⟨Lm, hpF, hent, 0, t, by rw [hDm, List.rotate_zero], hor, fun l hl => ?_⟩
    obtain ⟨ℓ, rfl, hb⟩ := hvalid l hl
    rw [hcont]
    have hil : itemLegs (k.final Kt).frame.outerReading =
        (readingLegs r'.program nm' (Record.faceReading (r.slMerged ops scale d N))).rotate t := by
      rw [hor, ← List.map_rotate, itemLegs_map_inl]
    have hv' := hval ℓ (by rw [← hl0]; exact hb)
    rw [hil, List.map_rotate, ← hl0] at hv'
    exact hv'
  · -- `W` is an inner face of the record
    rcases hcase with ⟨-, R, restW, hWi⟩ | ⟨h0', -⟩
    swap
    · exact (h0 h0').elim
    obtain ⟨dat, hws, hps, hom⟩ := h.inner_case laws hcp hf hWi
    obtain ⟨w', rest', hfin, hds, -, hlegs, hnd₀, hval⟩ := h.merged_inner laws hcp hK PL ops M hbl hT hBF hf hN hop
      hL dat hWi hws hps hom hSL hghost
    rw [← hLm] at hds hlegs
    have hLmF : Lm ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces := by
      rw [hfin, ← hds]; exact List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self)
    obtain ⟨hDm, hent, hrd, hl0, hvalid⟩ := key hLmF (by rw [← hds] at hlegs ⊢; exact hlegs) hnd₀ e' he'
    refine ⟨w', rest', hfin, hent, 0, 0, by rw [hDm, hds, List.rotate_zero], by rw [hds, hrd, List.rotate_zero],
      fun l hl => ?_⟩
    obtain ⟨ℓ, rfl, hb⟩ := hvalid l hl
    rw [List.rotate_zero, hcont, hl0]
    rw [hl0] at hb
    exact hval ℓ hb

end SlAt

end SymPlGH.Paper.Section14Record
