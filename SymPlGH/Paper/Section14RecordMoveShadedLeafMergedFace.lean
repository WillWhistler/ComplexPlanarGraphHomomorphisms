module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedValue
public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedGhost

/-!
# The merged face after the shaded doubled leaf, `W` inner (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon, the face `W` listed from the mate of the tip as `right y, left y, w, L` loses its first two
darts; the darts `w, L` survive the move, and the merged face `L_m` of the stripped state after the move, entry by
entry, reads the legs of the merged reading before the normal forms (`SlAt.merged_reading`). When `W` is inner, `L_m`
is the first inner white face of the state after the move; its legs are those left by the closings of the removed
crossings of the hub, and at every labelling valid on them its map is the content of the closings
(`SlAt.merged_inner`): before the cleaning its map retires the closed tree of the leaf (`SLCase.inner_value_sl`),
which the content of `W` through the pipeline reads (`SlAt.rf₄_sum`), and the cleaning and the closings sum over
the same sides against the same cups (`SlAt.merged_value_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem itemLegs_flatten_sl : ∀ l : List (List SymPlGH.Decision.Even.Open.Item),
    itemLegs l.flatten = (l.map itemLegs).flatten
  | [] => rfl
  | a :: l => by rw [List.flatten_cons, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_flatten_sl l]; rfl

/-- **The legs of the reading of a face from the legs of the entries of its darts.** -/
theorem itemLegs_reading_of_entries {Dt : Type} [DecidableEq Dt] (dc : Deco Dt) (ws : WordProgram) (nm : Naming)
    {L : List Dt} {its : List (List RItem)}
    (h : List.Forall₂ (fun (ww : Dt × Dt) (it : List RItem) => itemLegs (dc.entry ww.1 ww.2) =
      readingLegs ws nm it) (L.zip (L.rotate (L.length - 1))) its) :
    itemLegs (dc.reading L) = readingLegs ws nm its.reverse.flatten := by
  unfold Deco.reading
  cases hg : L.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp hg] at h ⊢
    cases h
    simp [readingLegs, itemLegs]
  | some g =>
    rw [rotate_length_sub_one L g hg] at h
    have hm := forall₂_map_eq h
    dsimp only
    rw [Deco.chain_eq_entries, itemLegs_flatten_sl, List.map_reverse, List.map_map, readingLegs_flatten]
    have hm' : (L.zip (g :: L.dropLast)).map (itemLegs ∘ fun ww => dc.entry ww.1 ww.2) =
        its.map (readingLegs ws nm) := hm
    rw [hm', List.map_reverse]

theorem forall_of_valid_map_sl {dim : ℕ → ℕ} {ltr : ℕ → Letter} {ℓ : ℕ → ℕ} :
    ∀ {ns : List ℕ}, Valid dim (ns.map ltr) (ns.map ℓ) → ∀ n ∈ ns, ℓ n < dim (ltr n).1
  | [], _, n, hn => absurd hn List.not_mem_nil
  | m :: ns, h, n, hn => by
    simp only [List.map_cons] at h
    cases h with
    | cons h₁ h₂ =>
      rcases List.mem_cons.mp hn with rfl | hn
      · exact h₁
      · exact forall_of_valid_map_sl h₂ n hn

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The merged face of the stripped state after the move reads the merged reading before the normal forms**, away
from the final digon: listed from the mate of the tip as `right y, left y, w, L`, the darts `w, L` survive the move,
and the pulled list `L_m` of `w, L`, entry by entry, reads the legs of the entries of the merged face before the
normal forms; so its reading reads the legs of the merged reading. -/
theorem merged_reading (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false)
    {w : D} {L : List D} {f : List ℕ × List (List RItem) × ℕ} {ds₀ : List D} {R₀ : List ℕ → ℂ}
    {rd₀ : List SymPlGH.Decision.Even.Open.Item} (hfm : f ∈ r.faces)
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀)
    (hrot : ∃ j, st.S.right y :: st.S.left y :: w :: L = ds₀.rotate j)
    (cyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm k.S₀.S)
      (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L))
    (hrU : k.S₀.S.right (k.S₀.blU k.pl k.s) = st.S.right y) (hrR : k.S₀.blR k.pl k.s = st.S.left y) :
    (endAt r.program (r.slW d) (r.graph.L d)).1 = (w :: L ++ [st.S.right y, st.S.left y]).map (fun x => (e x).val) ∧
      (w :: L ++ [st.S.right y, st.S.left y]).Nodup ∧ r.slDarts d = (w :: L).map (fun x => (e x).val) ∧
      (pullList (k.move₁.cut k.S₀.C).flag (w :: L)).map (k.move₁.cut k.S₀.C).flag = w :: L ∧
      List.Forall₂ (fun (pr : k.Dart × k.Dart) (E : List RItem) =>
          itemLegs ((k.next Kt).strip.deco.entry pr.1 pr.2) =
            readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) E)
        ((pullList (k.move₁.cut k.S₀.C).flag (w :: L)).zip ((pullList (k.move₁.cut k.S₀.C).flag (w :: L)).rotate
          ((pullList (k.move₁.cut k.S₀.C).flag (w :: L)).length - 1))) (r.slMents₀ d) ∧
      itemLegs ((k.next Kt).strip.deco.reading (pullList (k.move₁.cut k.S₀.C).flag (w :: L))) =
        readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d) := by
  obtain ⟨-, -, hD, -, hDarts, hnd⟩ := h.W_endAt hfm hm hrot
  have hsv := h.W_surv hf hD hnd
  set K' := k.move₁.cut k.S₀.C with hK'
  set Lm := pullList K'.flag (w :: L) with hLm
  have hLmap : Lm.map K'.flag = w :: L := pullList_map_of_surv _ fun x hx => (hsv x hx).1
  have hP := h.pre_pairs hf hfm hm hrot cyc hrU hrR
  have hpairs : (Lm.zip (Lm.rotate (Lm.length - 1))).map (Prod.map K'.flag K'.flag) =
      (w :: L).zip ((w :: L).rotate ((w :: L).length - 1)) := by
    have hlen : Lm.length = (w :: L).length := by rw [← hLmap, List.length_map]
    rw [zip_rotate_map_sb, hLmap, hlen]
  rw [← hpairs, List.forall₂_map_left_iff] at hP
  have hentS : List.Forall₂ (fun (pr : k.Dart × k.Dart) (E : List RItem) =>
      itemLegs ((k.next Kt).strip.deco.entry pr.1 pr.2) =
        readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) E)
      (Lm.zip (Lm.rotate (Lm.length - 1))) (r.slMents₀ d) :=
    hP.imp fun pr E hE => hE pr.1 pr.2 rfl rfl
  refine ⟨hD, hnd, hDarts, hLmap, hentS, ?_⟩
  rw [itemLegs_reading_of_entries _ _ _ hentS]
  rfl

/-- **The merged face after the shaded doubled leaf, `W` inner**: the first inner white face of the state after the
move lists the pulled darts `w, L` of `W`, a white face of the stripped state; its legs are those left by the
closings of the removed crossings of the hub on the merged reading before the normal forms, whose legs are
distinct; and at every labelling valid on them its map is the content of the closings. -/
theorem merged_inner (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hL : ∀ it ∈ r.slReading₀ d,
      (it.legs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).map st.ltr = r.slVf d it)
    {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)} (dat : BLBase k.S₀ k.pl k.s)
    (hWi : k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW)
    (hws : k.ws = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L,
      k.S₀.blMap k.pl Kt k.s R (k.S₀.blP k.pl k.s w L).length⟩ :: restW)
    (hps : k.ps = k.S₀.pieces) (hom : k.om = k.S₀.outerMap)
    (hSL : itemLegs ((k.next Kt).strip.deco.reading (pullList (k.move₁.cut k.S₀.C).flag (w :: L))) =
      readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d))
    (hghost : pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∈
        (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces →
      pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces →
      h.GhostSides (pullList (k.move₁.cut k.S₀.C).flag (w :: L))) :
    ∃ w' rest', (k.final Kt).whites = w' :: rest' ∧ w'.ds = pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∧
      pullList (k.move₁.cut k.S₀.C).flag (w :: L) ∈ (k.next Kt).strip.whites.map (·.ds) ∧
      itemLegs ((k.final Kt).deco.reading (pullList (k.move₁.cut k.S₀.C).flag (w :: L))) =
        readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slCl ops scale d N).2.2 ∧
      (readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d)).Nodup ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slCl ops scale d N).2.2, ℓ n < K.A.dim (st.ltr n).1) →
        w'.R ((readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slCl ops scale d N).2.2).map ℓ) =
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
  -- the state after the move
  have e₀ : k.next Kt = k.S₀.blNext k.pl Kt k.s K'
      (⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L,
        k.S₀.blMap k.pl Kt k.s R P.length⟩ :: restW) k.S₀.pieces k.S₀.outerMap := by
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
  have hLm' : pullList K'.flag (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) = Lm := by
    rw [pullList_cons_out _ out₁, pullList_cons_out _ out₂]
  have hwh : (k.next Kt).strip.whites = ⟨Lm, k.S₀.blMap k.pl Kt k.s R P.length⟩ ::
      restW.map fun w' => ⟨pullList K'.flag w'.ds, w'.R⟩ := by
    rw [e₀, ← hLm']
    exact SLCase.inner_whites_sl k.S₀ k.pl k.s k.move₁
  have hrdI : itemLegs ((k.next Kt).strip.deco.reading Lm) = P ++ k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse ++ H := by
    rw [e₀, ← hLm']
    exact SLCase.inner_reading_sl inv dat k.move₁ fresh hWi
  have hvalI : ∀ ℓ : ℕ → ℕ, k.S₀.blMap k.pl Kt k.s R P.length
      ((itemLegs ((k.next Kt).strip.deco.reading Lm)).map ℓ) =
      sumOver Kt.dim (Kb.map k.S₀.ltr) fun kk =>
        R (P.map ℓ ++ kk ++ H.map ℓ) *
          closedStateOn (Kt.strand k.s) Kt.dim ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map k.S₀.ltr) Kb.length
            (k.pl.blT k.s) (k.S₀.blG k.pl Kt k.s) (k.S₀.blKc k.pl k.s)
            (kk ++ (k.pl.blC₁ k.s).map ℓ ++ (k.pl.blC₂ k.s).map ℓ) := by
    intro ℓ
    rw [e₀, ← hLm']
    exact SLCase.inner_value_sl inv dat k.move₁ fresh hWi ℓ
  -- the stripped state and its cleaning
  have hdeg := sl_deg_of_final h.den (show r.graph.slFinal (e y).val = false by rw [h.dart]; exact hf)
  obtain ⟨a, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  obtain ⟨hUs, ds', hPs⟩ := SLCase.Valid.strip_uinv laws hcp h.uinv h.pieces h.spot h.black h.move h.away h.valid
    ⟨a.root⟩
  have hW := white_clean₃_form laws hUs hPs
  rw [hwh] at hW
  obtain ⟨w', rest', ⟨hds, ps, hps', hpnd, hside, hrd, hval⟩, -, hfin⟩ := List.forall₂_cons_left_iff.mp hW
  have hLmW : Lm ∈ (k.next Kt).strip.whites.map (·.ds) := by rw [hwh]; exact List.mem_cons_self
  have hFV : FaceFormV Kt (k.next Kt).strip (k.final Kt) Lm
      (fun ℓ' => k.S₀.blMap k.pl Kt k.s R P.length ((itemLegs ((k.next Kt).strip.deco.reading Lm)).map ℓ'))
      (fun ℓ => w'.R ((itemLegs ((k.final Kt).deco.reading Lm)).map ℓ)) :=
    ⟨ps, hps', hpnd, hside, hrd, hval⟩
  -- the parts of `W`
  have hd0 := h.dart
  subst hd0
  obtain ⟨-, p2, p3, p4, p5, p6, hmem, -, -⟩ :=
    sl_W_parts h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid hWi
  obtain ⟨cyc, -⟩ := inv.white_face (BLBase.memW_inner hWi)
  have hndW : (P ++ Kb ++ H).Nodup := by
    have := inv.reading_legs_nodup (BLBase.memW_inner hWi)
    rwa [(dat.bl_reading_legs inv fresh (Kt := Kt) cyc).1] at this
  have hndS : (itemLegs ((k.next Kt).strip.deco.reading Lm)).Nodup :=
    uinv_reading_legs_nodup hUs (List.mem_append_left _ hLmW)
  have hnd₀ : (readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (r.slReading₀ (e y).val)).Nodup := by rw [← hSL]; exact hndS
  have hLP : readingLegs (r.slProgram (e y).val) (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (r.slReading₀ (e y).val) = P ++ k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse ++ H := hSL.symm.trans hrdI
  -- the closings fit the reading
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
  -- the content of `W` through the pipeline is the map before the cleaning
  have hF : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ readingLegs (r.slProgram (e y).val)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ (e y).val),
        ℓ' n < K.A.dim (st.ltr n).1) →
      (rfVal K (r.slRf₄ ops scale (e y).val N)).f ((readingLegs (r.slProgram (e y).val)
        (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ (e y).val)).map ℓ') [] =
        k.S₀.blMap k.pl Kt k.s R P.length ((itemLegs ((k.next Kt).strip.deco.reading Lm)).map ℓ') := by
    intro ℓ' hℓ'
    rw [hLP] at hℓ'
    rw [hvalI ℓ', hLP, h.rf₄_sum laws hcp hK PL ops M hbl hT hBF hf hN dat p2 p3 p4 p5 hmem hndW ℓ' (fun n hn => by
      rw [hltr]; exact hℓ' n (by simp only [List.mem_append, List.mem_reverse] at hn ⊢; tauto)), hdim]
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
    rw [← p6 (assign ℓ' Kb kk) (valid_map_sb fun n hn => ?_)]
    · rw [List.map_append, List.map_append, hKm, List.map_congr_left fun n hn => hoff n (List.mem_append_left _ hn),
        List.map_congr_left fun n hn => hoff n (List.mem_append_right _ hn)]
    · have hn' : n ∈ Kb ++ H ++ P := by rw [← p5]; exact List.mem_rotate.mpr hn
      simp only [List.mem_append] at hn'
      rcases hn' with (hn' | hn') | hn'
      · exact hvK n hn'
      · rw [hoff n (List.mem_append_right _ hn')]; exact hℓ' n (by simp [hn'])
      · rw [hoff n (List.mem_append_left _ hn')]; exact hℓ' n (by simp [hn'])
  obtain ⟨hfl, hclL, hV⟩ := h.merged_value_core laws hcp hK PL ops M hbl hBF hf hN hUs hFV st.ltr hrg hok hblk
    hSL hnd₀ hdims (hghost (List.mem_append_left _ hLmW) (by rw [show k.final Kt = (k.next Kt).strip.clean₃ Kt from rfl, hfin]; exact List.mem_append_left _ (List.mem_map.mpr ⟨w', List.mem_cons_self, by simpa using hds⟩))) hF
  have hlegs : itemLegs ((k.final Kt).deco.reading Lm) = readingLegs (r.slProgram (e y).val)
      (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slCl ops scale (e y).val N).2.2 := by
    rw [hfl, hSL, hclL]
  refine ⟨w', rest', hfin, hds, hLmW, hlegs, hnd₀, fun ℓ hℓ => ?_⟩
  have := hV ℓ hℓ
  rw [hlegs] at this
  exact this

end SlAt

end SymPlGH.Paper.Section14Record
