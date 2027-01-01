module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFinalPipe
public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedOuter
public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedSum

/-!
# The content of `W` in the final digon against the outer map after the move (Lemma 14.9(b), proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the content of `W` with the closed tree of the leaf retired
(`SlAt.rf₃_value_final`) reads the white corner `S_h` of the hub, the fringe `I` of `e₁` and the new legs `zLx`, `zpx`
reversed of the graft at the hub. At these legs labelled by `ℓ` it is the outer map after the move at its outer
reading (`SlAt.final_W_value`): both sides are the sum over the assignments of the block `blK` of the old content of
`W` at its reading times the state of the closed tree of the leaf (`SLCase.digon_value_sl`, `blMap_at_sl`,
`sl_W_core_digon`, `SlAt.leaf_boxOf_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

set_option maxHeartbeats 1000000 in
/-- **The content of `W` in the final digon is the outer map after the move**: in the case `lyd`, at the legs `S_h`,
`I`, `zLx` and `zpx` reversed labelled by `ℓ` (valid on them), the content of `W` with the closed tree of the leaf
retired is the outer map after the move at its outer reading labelled by `ℓ`. -/
theorem final_W_value (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM) (hK : K.DetachedLocal)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) {pl : BBPlan D}
    {move₁ : LeafAt ((st.liftAt c).blNorm y true).S ((st.liftAt c).blNorm y true).OuterP
      ((st.liftAt c).blNorm y true).markedP (((st.liftAt c).blNorm y true).blU pl true)}
    (dat : LYDCore ((st.liftAt c).blNorm y true) pl) (fresh : BBFresh Kt ((st.liftAt c).blNorm y true) pl)
    (hk : k = ⟨(st.liftAt c).blNorm y true, pl, true, move₁, ((st.liftAt c).blNorm y true).whites,
      ((st.liftAt c).blNorm y true).lydPieces pl Kt,
      ((st.liftAt c).blNorm y true).lydOM pl Kt (move₁.cut ((st.liftAt c).blNorm y true).C)⟩)
    (ℓ : ℕ → ℕ)
    (hℓ : ∀ n ∈ itemLegs (((st.liftAt c).blNorm y true).seg pl.e₁) ++
        intervalLegs (((st.liftAt c).blNorm y true).bbI pl) ++ pl.zLx ++ pl.zpx.reverse,
      ℓ n < Kt.dim (((st.liftAt c).blNorm y true).ltr n).1)
    :
    (rfVal K (r.slRf₃ ops scale d N)).f ((itemLegs (((st.liftAt c).blNorm y true).seg pl.e₁) ++
        intervalLegs (((st.liftAt c).blNorm y true).bbI pl) ++ pl.zLx ++ pl.zpx.reverse).map ℓ) [] =
      (((st.liftAt c).blNorm y true).lydNext Kt move₁).outerMap
        ((itemLegs (((st.liftAt c).blNorm y true).lydNext Kt move₁).frame.outerReading).map ℓ) := by
  have hR3 := h.rf₃_value_final laws hK PL ops M hbl hBF hfin hside hN
  subst hk
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hs := h.stageInv
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨Z, hZ0, hZ, -, -, -, hval⟩ := hR3
  obtain ⟨datB, hWd⟩ := h.digon_case hfin hside
  have hcups := SLCase.Valid.cups_string h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away
    (h.dart ▸ h.applies) laws datB fresh
  have hd0 := h.dart
  subst hd0
  obtain ⟨p1, p2, p3, hrho, p5, -, hO, hmem, hfW, -⟩ :=
    sl_W_core_digon h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid datB hWd
  obtain ⟨B, hB₁, hB₂⟩ := sl_blockCoarse h.den h.uinv hrun hs h.move h.black h.applies h.valid p2
    (fun it hit => hmem it (by simp [hit]))
  have hH : ((st.liftAt c).blNorm y true).blH pl true = pl.e₁ := by
    show ((st.liftAt c).blNorm y true).S.left⁻¹ (((st.liftAt c).blNorm y true).S.right
      (((st.liftAt c).blNorm y true).bbE₂ pl)) = _
    rw [show ((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).bbE₂ pl) =
      ((st.liftAt c).blNorm y true).bbRe₂ pl from rfl]
    exact dat.h₂_eq inv
  have hR₁ : ((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).blR pl true) = pl.e₁ :=
    ((st.liftAt c).blNorm y true).C.pairInvolutive _
  have hI : intervalLegs (((st.liftAt c).blNorm y true).fringes
      (((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).blR pl true))) =
      intervalLegs (((st.liftAt c).blNorm y true).bbI pl) := by rw [hR₁]; rfl
  dsimp only at inv datB hWd hcups p1 p2 p3 p5 hO
  rw [hH] at p3
  rw [hH, hI] at p5
  rw [hI] at p1
  -- the names of the parts
  set S₀ := (st.liftAt c).blNorm y true with hS₀
  set ws := r.slProgram (e y).val with hws
  set Kb := S₀.blK pl true with hKb
  set H := itemLegs (S₀.seg pl.e₁) with hH'
  set I := intervalLegs (S₀.bbI pl) with hI'
  set C₁ := pl.zLx with hC₁
  set C₂ := pl.zpx with hC₂
  set Lold := readingLegs r.program nm (Record.faceReading (r.slW (e y).val)) with hLold
  have hltr : S₀.ltr = st.ltr := rfl
  replace hcups : itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
      (C₁ ++ C₂.reverse).map S₀.ltr ++ WordNode.dualWord (Kb.map S₀.ltr) := hcups
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have S := fun (l : List RItem) (hl : ∀ it ∈ l, it ∈ r.allItems) => sl_items_string h.den h.uinv hrun hs more hl
  simp only [← hmore] at S
  have mA : ∀ it ∈ r.slA (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mUB : ∀ it ∈ r.slSegU (e y).val ++ r.slBs (e y).val, it ∈ r.allItems := fun it hit => hmem it (by
    simp only [List.mem_append] at hit ⊢; tauto)
  have mR : ∀ it ∈ r.slSegR (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mY : ∀ it ∈ r.slY₀ (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have hcw : ∀ l : List RItem, (l.map r.slItemFlag).flatMap (fun x => crossWord ws x.1 x.2) =
      (l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten := by
    intro l; rw [List.flatMap_def, List.map_map]; rfl
  have hVs : itemsString ws (r.slV (e y).val) =
      itemsString ws ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) := by
    unfold itemsString
    rw [hcw, ← hB₁, List.flatMap_def, ← hB₂, List.flatten_flatten]
  have sV : itemsString ws (r.slV (e y).val) = Kb.map S₀.ltr := by
    rw [hVs, (S _ mUB).1, readingLegs_append, p2, hltr]
  have lA : (itemsString ws ((r.slA (e y).val).map r.slItemFlag)).length = I.length := by
    rw [(S _ mA).1, List.length_map, p1]
  have lR : (itemsString ws ((r.slSegR (e y).val).map r.slItemFlag)).length = H.length := by
    rw [(S _ mR).1, List.length_map, p3]
  have lY : (itemsString ws ((r.slY₀ (e y).val).map r.slItemFlag)).length = sbItemsLen r.program (r.slY₀ (e y).val) :=
    (S _ mY).2
  have hlA : sbItemsLen r.program (r.slA (e y).val) = I.length := by
    rw [← readingLegs_length r.program nm, p1]
  have hlZ : Z.length + sbItemsLen r.program (r.slY₀ (e y).val) = I.length + Kb.length + H.length := by
    have := congrArg List.length hZ
    simp only [List.length_append] at this
    rw [lY, lA, sV, List.length_map, lR] at this
    exact this
  have hlL : Lold.length = Kb.length + H.length + I.length := by
    have := congrArg List.length p5
    simp only [List.length_rotate, List.length_append] at this
    exact this
  -- the string of the cups
  have hcups' : WordNode.dualWord (itemsString ws ((r.slTu₀ (e y).val).contour.drop (r.slCntU (e y).val))) ++
      WordNode.dualWord (Kb.map S₀.ltr) = (C₁ ++ C₂.reverse).map S₀.ltr ++ WordNode.dualWord (Kb.map S₀.ltr) := by
    rw [← hcups, ← sV, show itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
      WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).contour) from itemsString_dual _ _]
    rw [← List.take_append_drop (r.slCntU (e y).val) (r.slTu₀ (e y).val).contour, itemsString_append',
      dualWord_append_m2c, List.take_append_drop]
    rfl
  have hCw := List.append_cancel_right hcups'
  have hℓ' : ∀ n ∈ H ++ I ++ C₁ ++ C₂, ℓ n < K.A.dim (S₀.ltr n).1 := by
    intro n hn; rw [hdim]; exact hℓ n (by simpa using hn)
  -- the labels of the parts
  set hl := H.map ℓ with hhl
  set al := I.map ℓ with hal
  set cl := (C₁ ++ C₂.reverse).map ℓ with hcl
  have hsplit : (H ++ I ++ C₁ ++ C₂.reverse).map ℓ = hl ++ al ++ cl := by
    simp only [hhl, hal, hcl, List.map_append, List.append_assoc]
  have hvc : Valid K.A.dim (WordNode.dualWord (itemsString ws ((r.slTu₀ (e y).val).contour.drop
      (r.slCntU (e y).val)))) cl := by
    rw [hCw]
    exact valid_map_sb fun n hn => hℓ' n (by
      simp only [List.mem_append, List.mem_reverse] at hn ⊢; tauto)
  rw [hsplit, hval hl al cl (by simp [hhl, lR]) (by simp [hal, lA]) (by rw [hvc.length_eq]) hvc, sV,
    SymPlGH.Record.Direct.sumOver_dualWord]
  -- the outer map after the move
  have hone : ∃ ds₀ : List D, S₀.pieces = [.face ds₀] := by
    rw [hS₀, blNorm_pieces_lift, h.pieces, pieces_rotateBy_face]
    exact ⟨_, rfl⟩
  obtain ⟨A, B', ea, eBA, -, hvalO⟩ := SLCase.digon_value_sl inv dat move₁ fresh hone ℓ
  rw [hH, hI] at eBA
  have hvalO' : (S₀.lydNext Kt move₁).outerMap ((itemLegs (S₀.lydNext Kt move₁).frame.outerReading).map ℓ) =
      S₀.blMap pl Kt true S₀.outerMap (itemLegs A).length
        ((itemLegs A ++ pl.blC₁ true ++ (pl.blC₂ true).reverse ++ itemLegs B').map ℓ) := hvalO
  rw [hvalO', blMap_at_sl, hdim]
  refine sumOver_congr Kt.dim _ fun kk hkk => ?_
  have hkl : kk.length = Kb.length := by have := hkk.length_eq; simpa using this.symm
  simp only [List.reverse_reverse]
  -- the old content at the rotation of its reading
  have hndO := inv.outer_legs_nodup
  rw [ea, SymPlGH.Decision.Even.Open.itemLegs_append, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl] at hndO
  have hnd₁ := List.nodup_append.mp hndO
  have hnd₂ := List.nodup_append.mp hnd₁.1
  have hoff : ∀ n ∈ itemLegs B' ++ itemLegs A, assign ℓ Kb kk n = ℓ n := by
    intro n hn
    refine assign_of_not_mem ℓ Kb kk fun hK' => ?_
    rcases List.mem_append.mp hn with hn | hn
    · exact hnd₁.2.2 n (List.mem_append_right _ hK') n hn rfl
    · exact hnd₂.2.2 n hn n hK' rfl
  have hoffHI : ∀ n ∈ H ++ I, assign ℓ Kb kk n = ℓ n := fun n hn => hoff n (by rw [eBA]; exact hn)
  have hKm : Kb.map (assign ℓ Kb kk) = kk := map_assign ℓ Kb kk hnd₂.2.1 hkl
  have hXm : (Lold.map (assign ℓ Kb kk)).rotate (sbItemsLen r.program (r.slY₀ (e y).val) +
      sbItemsLen r.program (r.slA (e y).val)) = kk ++ hl ++ al := by
    rw [← List.map_rotate, p5, List.append_assoc, List.map_append, hKm,
      List.map_congr_left fun n hn => hoffHI n hn]
    simp only [hhl, hal, List.map_append, List.append_assoc]
  have hrot : (al ++ kk ++ hl).rotate Z.length = Lold.map (assign ℓ Kb kk) := by
    have e₁ : al ++ kk ++ hl = (kk ++ hl ++ al).rotate (kk ++ hl).length := by
      rw [List.rotate_append_length_eq]; simp only [List.append_assoc]
    rw [e₁, ← hXm, List.rotate_rotate, List.rotate_rotate]
    have hlen : sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val) +
        ((kk ++ hl).length + Z.length) = (Lold.map (assign ℓ Kb kk)).length * 2 := by
      simp only [List.length_append, List.length_map, hhl, hkl, hlL, hlA]
      omega
    rw [hlen, List.rotate_length_mul]
  have hrf₀ : ∀ l, (rfVal K (r.slRf₀ (e y).val)).f l [] = contentMap K r (r.slW (e y).val).2.2 l := by
    intro l
    unfold rfVal Record.slRf₀ contentMap
    simp only [Record.slFormOf_node]
    rw [(sl_pipe_start (letters := letters) hK hrun h.forms h.on (e y).val hfW).2]
  have hvK : ∀ n ∈ Kb, assign ℓ Kb kk n < K.A.dim (st.ltr n).1 := by
    refine forall_of_valid_map_sl (ltr := st.ltr) ?_
    rw [hKm, hdim, ← hltr]; exact hkk
  have hvL : Valid K.A.dim (Lold.map st.ltr) (Lold.map (assign ℓ Kb kk)) := by
    refine valid_map_sb fun n hn => ?_
    have hn' : n ∈ Kb ++ (H ++ I) := by
      rw [← List.append_assoc, ← p5]; exact List.mem_rotate.mpr hn
    rcases List.mem_append.mp hn' with hn' | hn'
    · exact hvK n hn'
    · rw [hoffHI n hn']
      exact hℓ' n (List.mem_append_left _ (List.mem_append_left _ hn'))
  rw [hrot, hrf₀, ← hO _ hvL, ea, SymPlGH.Decision.Even.Open.itemLegs_append, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.map_append,
    List.map_append, hKm, List.map_congr_left fun n hn => hoff n (List.mem_append_right _ hn),
    List.map_congr_left fun n hn => hoff n (List.mem_append_left _ hn)]
  congr 1
  -- the box of the leaf with its cups
  have hm : ¬ S₀.markedP (S₀.blU pl true) := move₁.2.1
  have hKc : (Kb ++ pl.blD₁ true ++ pl.blD₂ true).Nodup := datB.blKc_nodup inv fresh
  have hlC₁ : C₁.length = (pl.blD₁ true).length := by
    have := congrArg List.length (fresh.letters_c₁ true); simp at this; exact this
  have hlC₂ : C₂.length = (pl.blD₂ true).length := by
    have := congrArg List.length (fresh.letters_c₂ true); simp at this; exact this
  set ℓ'' := assign (assign (assign ℓ Kb kk) (pl.blD₁ true) (C₁.map ℓ)) (pl.blD₂ true) (C₂.map ℓ) with hℓ''
  obtain ⟨m₁, m₂, m₃, -⟩ := map_assign_three ℓ Kb (pl.blD₁ true) (pl.blD₂ true) kk (C₁.map ℓ) (C₂.map ℓ) hKc hkl
    (by rw [List.length_map, hlC₁]) (by rw [List.length_map, hlC₂])
  have hlc := datB.legs_closed inv fresh
  have hLm : ((pl.blT true).legs ++ (S₀.blG pl Kt true).legs).map ℓ'' =
      kk ++ C₂.map ℓ ++ (C₁.map ℓ).reverse := by
    rw [hlc, List.map_append, List.map_append, List.map_reverse, m₁, m₂, m₃]
  have hrev : (kk ++ C₂.map ℓ ++ (C₁.map ℓ).reverse).reverse = cl ++ kk.reverse := by
    simp [hcl, List.reverse_append, List.map_append, List.map_reverse, List.append_assoc]
  have hvt : Valid Kt.dim (itemsString ws (r.slTu₀ (e y).val).contour)
      ((readingLegs ws (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ'') := by
    have hlt : readingLegs ws (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)
        (r.slTu₀ (e y).val).ritems = (pl.blT true).legs ++ (S₀.blG pl Kt true).legs := by
      obtain ⟨-, -, hlegs⟩ := SLCase.Valid.leaf_closed h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move
        h.away h.applies
      rw [RTree.readingLegs_ritems _ _ _ (sl_tu₀_fit hrun _)]
      exact hlegs
    rw [hlt, hLm]
    have hd' : itemsString ws (r.slTu₀ (e y).val).contour =
        WordNode.dualWord ((C₁ ++ C₂.reverse).map S₀.ltr ++ WordNode.dualWord (Kb.map S₀.ltr)) := by
      rw [← hcups, show itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
        WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).contour) from itemsString_dual _ _,
        SymPlGH.Record.Direct.dualWord_dualWord]
    rw [hd', ← hdim]
    have := valid_dual_of_reverse_sl (valid_append_sl (valid_map_sb (dim := K.A.dim) (ltr := S₀.ltr) (ℓ := ℓ)
      (ns := C₁ ++ C₂.reverse) fun n hn => hℓ' n (by
        simp only [List.mem_append, List.mem_reverse] at hn ⊢; tauto))
      (valid_dual_of_reverse_sl (by rw [hdim]; exact hkk)))
    rw [List.reverse_append, List.reverse_reverse] at this
    convert this using 1
    simp [List.reverse_append, List.map_append, List.map_reverse, List.append_assoc]
  obtain ⟨hlt, hbox⟩ := h.leaf_boxOf_value laws ops hT hBF hN ℓ'' hvt
  rw [hlt, hLm, hrev, hdim] at hbox
  refine Eq.trans hbox ?_
  unfold closedStateOn
  rw [ite_eq_left]
  · have hsub : ∀ n, n ∈ Kb ++ pl.blD₂ true ++ (pl.blD₁ true).reverse → n ∈ S₀.blKc pl true := by
      intro n hn
      show n ∈ Kb ++ pl.blD₁ true ++ pl.blD₂ true
      simp only [List.mem_append, List.mem_reverse] at hn ⊢
      tauto
    have hcs := closedState_eq (Kt.strand true) (pl.blT true) (S₀.blG pl Kt true) (S₀.blKc pl true) hKc
      (datB.leavesU inv hm) (BLBase.leaves_g inv)
      (fun n hn => hsub n (hlc ▸ List.mem_append_left _ hn))
      (fun n hn => hsub n (hlc ▸ List.mem_append_right _ hn)) (fun _ => 0) ℓ''
    have hKcm : (S₀.blKc pl true).map ℓ'' = kk ++ C₁.map ℓ ++ C₂.map ℓ := by
      show (Kb ++ pl.blD₁ true ++ pl.blD₂ true).map ℓ'' = _
      rw [List.map_append, List.map_append, m₁, m₂, m₃]
    rw [hKcm] at hcs
    exact hcs
  · show Valid Kt.dim _ ((kk ++ (pl.blC₁ true).map ℓ ++ (pl.blC₂ true).map ℓ).drop _)
    rw [List.append_assoc, List.drop_left' hkl]
    have hd₁ := fresh.letters_c₁ true
    have hd₂ := fresh.letters_c₂ true
    rw [List.map_append]
    refine valid_append_sl ?_ ?_
    · have := valid_map_sb (dim := Kt.dim) (ltr := S₀.ltr) (ℓ := ℓ) (ns := C₁) fun n hn => by
        rw [← hdim]; exact hℓ' n (List.mem_append_left _ (List.mem_append_right _ hn))
      rw [show C₁.map S₀.ltr = _ from hd₁] at this
      simp [Valid, flipLetter, List.forall₂_map_left_iff] at this ⊢; exact this
    · have := valid_map_sb (dim := Kt.dim) (ltr := S₀.ltr) (ℓ := ℓ) (ns := C₂) fun n hn => by
        rw [← hdim]; exact hℓ' n (List.mem_append_right _ hn)
      rw [show C₂.map S₀.ltr = _ from hd₂] at this
      simp [Valid, flipLetter, List.forall₂_map_left_iff] at this ⊢; exact this

end SlAt

end SymPlGH.Paper.Section14Record
