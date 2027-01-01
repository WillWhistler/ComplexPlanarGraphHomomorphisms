module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWUnrot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTracks

/-!
# The runs of the shaded doubled leaf: the unrotated face `W` after the box is covered (proof of Lemma 14.23)

In the final digon both ends of the bigon are closed, so nothing is re-rooted: the record of the start of the row has
the trees of the record, and the face `W` after the rotations (`slRotStage_holds`) reads `S_u B S_h`, with the old
content of `W` when it is not rotated. The block `S_u B` splits into the blocks taken in by the entries of `V`
(`slotsTo_tree`, `jBlocks_slotsTo`), which the far sides of the fresh crossings read (`Record.slBoxRec_far_sideOcc`),
and `S_h` is the closed tree of the hub, a tree after the box (`sideOcc_of_tree`). So the face `W` after the box is
covered (`slBoxRec_W_unrot_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **In the final digon the unrotated face `W` after the box is covered** (see the head of the file). -/
theorem slBoxRec_W_unrot_cover (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hY0 : r.slY₀ d = []) (hA0 : r.slA d = []) :
    FaceCoverAt (Cat := Cat) (K := K) (r.slBoxRec ops scale r' d N) 0 := by
  set SB := r.slBoxRec ops scale r' d N with hSB
  have hI := hH.1
  have hI' := hH'.1
  obtain ⟨hflen, hW0⟩ := sl_final_shape ops test scale hH hA hop hH' hfin
  have hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length := by rw [hW0, hflen]; omega
  obtain ⟨s₂, F₂, hsh₂, hfl₂, hrd₂, hcon₂, -, hno₂⟩ := slRotStage_holds D Cat K Kt letters decs PM ops test scale hCat
    hNew hK htr hF hWL hOW x r r' d hH hA hPG hFCG hop hH' hcov'
  have hs₂p : s₂.program = r'.program := by rw [hsh₂]; rfl
  have hs₂e : s₂.exprs = r'.exprs := by rw [hsh₂]; rfl
  have hs₂t : s₂.rtrees = (r.slRr r' d).rtrees := by rw [hsh₂]; rfl
  -- the state
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm₀, Dt₀, _, _, st₀, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e₀, hde⟩ := hden.exists_e
  have hSh : SLShape r d := slShape_of_denotes hde hu hI hA
  obtain ⟨hrho, hTxm, hsegR⟩ := sl_final_segR hH hA hfin hside
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inr hside)
  have hs := h.stageInv
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  have ha' : Applies r .shadedLeaf (e y).val := by rw [h.dart]; exact hA
  obtain ⟨-, p2, -, -, -, -, -, hmem, -⟩ :=
    sl_W_core_digon h.den h.uinv hI hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
  obtain ⟨hTym, hsegU⟩ := sl_segU_items h.den h.uinv hI hs h.move h.black ha' h.valid p2
    (fun it hit => hmem it (by simp [hit]))
  rw [h.dart] at hTym hsegU hmem
  rw [hside, if_pos rfl] at hTym hsegU
  -- nothing is re-rooted
  have hcx : r.graph.slClosedX d = true := by simp [DartCode.slClosedX, hfin]
  have hcy : r.graph.slClosedY d = true := by simp [DartCode.slClosedY, hfin]
  have hvx : (r.sbParts d).vx = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil), []) := by
    rw [Record.sbParts_vx]; unfold sbRerootAt; rw [if_pos (hSh.closedX hcx).1]
  have hvy : (r.sbParts d).vy = (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil), []) := by
    rw [Record.sbParts_vy]; unfold sbRerootAt; rw [if_pos (hSh.closedY hcy).1]
  have hpath : sbPath r d = [] := by simp [sbPath, hvx, hvy]
  have hrl : ∀ it : RItem, relabel r.sbKeyBound (r.sbRrKeys d) it = it := by
    intro it
    unfold relabel
    rw [if_neg (fun hm => by have := (Record.sbRrKeys_iff r d it.key).mp hm; rw [hpath] at this; cases this)]
  have hrr : r.sbRrTrees d = r.vertexTrees := by
    unfold Record.sbRrTrees
    rw [hvx, hvy]
    simp only
    rw [List.getD_eq_getElem _ _ hSh.ix_lt, List.set_getElem_self, List.getD_eq_getElem _ _ hSh.iy_lt,
      List.set_getElem_self]
  have hs₂tr : s₂.rtrees = r.rtrees := by
    rw [hs₂t]; show (r.sbRrTrees d).map Prod.snd ++ _ = _; rw [hrr]; rfl
  have hnd₂ : (s₂.rtrees.flatMap RTree.keys).Nodup := by rw [hs₂tr]; exact hI.keysNodup
  -- the hub
  have hTx₂ : (r.slParts d).vx.1.2 ∈ s₂.rtrees := by rw [hs₂tr]; exact hTxm
  have hTxB : (r.slParts d).vx.1.2 ∈ SB.rtrees := by
    have hl : (r.sbParts d).ix < ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil)).length := by
      simp [Record.sbRrTrees, hSh.ix_lt]
    have hget : ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil))[(r.sbParts d).ix] =
        (r.sbParts d).vx.1 := by
      simp [Record.sbRrTrees, Record.slTuIdx, hside, List.getElem_set]
      intro h'; exact absurd h'.symm hSh.ix_ne
    show _ ∈ (r.slBoxTrees ops scale r' d N).map Prod.snd ++ _
    rw [Record.slBoxTrees_eq]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨(r.sbParts d).vx.1, ?_, rfl⟩)
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [← hget]; exact List.getElem_mem _
  -- the stretches
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := hA.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact hA.2.1
  obtain ⟨-, hsT⟩ := Record.sl_stretch_sides (r := r) (d := d) hRL hFF
  obtain ⟨hBsJ, hAI⟩ := hsT hside
  have hIc : stretchContour (r.sbParts d).I = [] := by
    have := length_stretchItemsOf (r.sbParts d).I
    rw [← hAI, hA0] at this
    exact List.length_eq_zero_iff.mp this.symm
  have hsI : (r.sbParts d).sI.1 = none := by
    show (stringNode r.program (stretchContour (r.sbParts d).I)).1 = none
    rw [hIc]; rfl
  -- the readings
  set Ty := (r.slParts d).vy.1.2 with hTy
  set nodes := (r.sbParts d).sL.1 with hnodes
  set J := (r.sbParts d).J with hJ
  have hrd₂' : Record.faceReading (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
      (Ty.ritems ++ stretchItemsOf J) ++ r.slSegR d := by
    rw [hrd₂, hrho, hA0, List.map_congr_left (fun it _ => hrl it), List.map_id', hsegU, hBsJ]
    simp
  have hM : r.slBoxM d = [] := by
    unfold Record.slBoxM Record.sbSide2b
    rw [hside, if_pos rfl, hrho, hsI]; rfl
  have hSg : r.slBoxSg d = r.slSegR d := by
    unfold Record.slBoxSg; rw [List.map_congr_left (fun it _ => hrl it), List.map_id']
  have hrdB : Record.faceReading (SB.faces.getD 0 ([], [], 0)) = slFarIts (r.slBoxPs ops scale r' d N) ++ r.slSegR d := by
    have := Record.slBoxRec_reading_W ops scale r r' d N hW
    rw [hW0] at this
    rw [this, hSg, hM, List.append_nil]
  -- the blocks
  set n₀ := r.program.length with hn₀
  have hBs₂ : Backward s₂.program := by rw [hs₂p]; exact hI'.backward
  obtain ⟨⟨mI, hmI⟩, hBI, -⟩ := Record.sb_sI_spec hI d
  have hRsL : ∃ more, s₂.program = (leftNodes (r.sbParts d).sI.2 (J ++ (r.sbParts d).I)).2 ++ more := by
    have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
      slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
    obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ (Record.slRf₂_extends_out ops test scale hop)).program
    obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
    obtain ⟨-, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
    refine ⟨mL ++ mh ++ mp ++ m₂, ?_⟩
    rw [hs₂p]
    show r'.program = (r.sbParts d).sL.2 ++ _
    rw [show r'.program = r.slProgram d ++ m₂ from hm₂, hmp, hmh, hmL]
    simp
  have hfs : ∀ f ∈ J, f.2 ∈ s₂.rtrees ∧ ∀ z ∈ f.2.contour, z.1 < (r.sbParts d).sI.2.length := by
    intro f hf
    refine ⟨by rw [hs₂tr]; exact r.mem_rtrees_of_lookup _ f hf, fun z hz => ?_⟩
    have := RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 z hz
    rw [hmI, List.length_append]; omega
  obtain ⟨hJ₁, hJ₂⟩ := jBlocks_slotsTo (Cat := Cat) (n₀ := n₀) hF hBs₂ hnd₂ (r.sbParts d).I J _ hBI
    (by rw [hmI, List.length_append]; omega) hfs hRsL
  have hJ₁' : List.Forall₂ (SlotsTo Cat s₂ n₀) (jBlocksL J nodes) (ygNearL J nodes) := hJ₁
  have hJ₂' : (jBlocksL J nodes).flatten = stretchItemsOf J := hJ₂
  have hTy₂ : Ty ∈ s₂.rtrees := by rw [hs₂tr]; exact hTym
  set Bl := (Ty.ritems.map fun it => [it]) ++ jBlocksL J nodes with hBl
  have hV : r.slV d = Ty.contour ++ ygNearL J nodes := by
    unfold Record.slV Record.slCntU Record.slTu₀
    rw [hside]
    simp only [if_true, closedWith, RTree.contour, RForest.contour, List.append_nil]
    rw [List.take_length_add_append]
    exact congrArg (Ty.contour ++ ·) (ygR_contour_take J (r.sbParts d).I _ nodes)
  have hF2 : List.Forall₂ (SlotsTo Cat s₂ n₀) Bl (r.slV d) := by
    rw [hV]; exact List.rel_append (slotsTo_tree hnd₂ hTy₂ n₀) hJ₁'
  have hflat : Bl.flatten = Ty.ritems ++ stretchItemsOf J := by
    rw [hBl, List.flatten_append, hJ₂']
    congr 1
    induction Ty.ritems with
    | nil => rfl
    | cons a l ih => simp [ih]
  -- the record after the box
  set PS := r.slBoxPs ops scale r' d N with hPS
  have hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup := Record.slPreBox_keys_nodup ops r' hI hSh
  have hndB := Record.slBoxRec_keys_nodup ops scale r r' d N hP
  have hNV := Record.slNV_prog ops scale test hop hN
  have hPSl : PS.length = (r.slV d).length := by
    have := congrArg List.length (Record.slBoxPs_snd ops scale r r' d N)
    rw [List.length_map] at this
    rw [this]; exact slRegroupNodes_len_rn _ _
  have hF2' := List.forall₂_iff_get.mp hF2
  have hNVl : (r.slNV ops scale d N).1.length = (r.slV d).length := slRegroupNodes_len_rn _ _
  have hlB : Bl.length = (slFarIts PS).length := by rw [hF2'.1, slFarIts, List.length_map, hPSl]
  have hpSB : SB.program = s₂.program := by rw [hs₂p]; rfl
  have heSB : SB.exprs = s₂.exprs := by rw [hs₂e]; rfl
  have hcB : Record.faceContent SB 0 = Record.faceContent s₂ (Section14Record.faceOf r (r.graph.L d)) := by
    have := Record.slBoxRec_content_W ops scale r r' d N hW
    rw [hW0] at this
    rw [this, hcon₂]
  have hiW₂ : Section14Record.faceOf r (r.graph.L d) < s₂.faces.length := by rw [hfl₂]; exact hW
  -- the keys and sides of the reading after the rotations
  have hnd : ((Bl.flatten ++ r.slSegR d).map fun it => (it.key, it.sideCode)).Nodup := by
    have h0 := faceReading_nodup_of_keyed F₂.keyed hiW₂
    rw [hrd₂', ← hflat] at h0
    set g : ℕ × Option Bool → ℕ × ℕ := fun x => (x.1, match x.2 with
      | some false => nearSide
      | some true => farSide
      | none => readSide) with hg
    have hginj : Function.Injective g := by
      rintro ⟨a, sa⟩ ⟨b, sb⟩ hab
      simp only [hg, Prod.mk.injEq] at hab
      obtain ⟨rfl, h2⟩ := hab
      rcases sa with _ | _ | _ <;> rcases sb with _ | _ | _ <;> first | rfl | (simp [nearSide, farSide, readSide] at h2)
    have e : (Bl.flatten ++ r.slSegR d).map (fun it => (it.key, it.sideCode)) =
        ((Bl.flatten ++ r.slSegR d).map RItem.vacPair).map g := by
      rw [List.map_map]
      refine List.map_congr_left fun it _ => ?_
      rcases it with ⟨k', _ | _ | _, p'⟩ <;> rfl
    rw [e]; exact h0.map hginj
  refine faceCoverAt_blocks hpSB (f := 0) (by rw [Record.slBoxRec_faces_length]; omega) hiW₂
    (by rw [hcB]; exact congrFun (nodeTagged_congr (Cat := Cat) (K := K) hpSB heSB) _)
    (by rw [hcB, exprLegs_congr_wlp hpSB heSB]) (Bl := Bl) (A := slFarIts PS) (C := r.slSegR d)
    (by rw [hrd₂', hflat]) hrdB hlB ?_ hnd (n₀ := n₀) ?_ ?_ ?_ (F₂.cover _ hiW₂)
  · -- the letters of the blocks
    intro j hj hj'
    have hS := (hF2'.2 j hj (by rw [← hF2'.1]; exact hj)).2
    simp only [List.get_eq_getElem] at hS
    rw [hS, hs₂p]
    have hjV : j < (r.slV d).length := by rw [← hF2'.1]; exact hj
    have hjP : j < PS.length := by rw [hPSl]; exact hjV
    have hnode : (slFarIts PS)[j].node = (r.slNV ops scale d N).1[j]'(by
        rw [hNVl]; exact hjV) := by
      simp only [slFarIts, List.getElem_map]
      have := congrArg (fun l => l[j]?) (Record.slBoxPs_snd ops scale r r' d N)
      have hjN : j < (r.slNV ops scale d N).1.length := by rw [hNVl]; exact hjV
      rw [List.getElem?_map, List.getElem?_eq_getElem hjP, Option.map_some, List.getElem?_eq_getElem hjN] at this
      exact Option.some.inj this
    have hVB : ∀ z ∈ r.slV d, z.1 < (r.slBoxR ops scale d N).1.program.length := fun z hz => by
      obtain ⟨-, hc₀, -, -, -⟩ := h.tu₀_facts
      have := hc₀ z (List.mem_of_mem_take hz)
      have := Record.slBoxR_prog_ge ops scale r d N
      omega
    have hw := Record.slNV_words ops scale r r' d N hVB hNV
    have hwj := congrArg (fun l => l[j]?) hw
    simp only [List.getElem?_map] at hwj
    rw [List.getElem?_eq_getElem (by rw [hNVl]; exact hjV), List.getElem?_eq_getElem hjV] at hwj
    have hwj' := Option.some.inj hwj
    show (Cat.flatW (s₂.program.word _)).length = _
    rw [hs₂p, hnode, hwj', flatW_dual_length_sl]
  · -- the new nodes
    intro q hq hq' hpos B hB
    exact hno₂ q hq (by rw [← hs₂p]; exact hq') hpos B hB
  · -- the blocks
    intro j hj hj' i hi q sd hq hs
    have hk := (hF2'.2 j hj (by rw [← hF2'.1]; exact hj)).1 i (by simpa using hi) q sd hq (by simpa using hs)
    simp only [List.get_eq_getElem] at hk
    rw [hs₂p] at hk
    have hjV : j < (r.slV d).length := by rw [← hF2'.1]; exact hj
    have hjP : j < PS.length := by rw [hPSl]; exact hjV
    have hqB : q < (r.slBoxR ops scale d N).1.program.length := by
      have := Record.slBoxR_prog_ge ops scale r d N
      obtain ⟨m, hm⟩ := Record.slProgram_extends hI d
      have : r.program.length ≤ (r.slProgram d).length := by rw [hm, List.length_append]; omega
      omega
    have := Record.slBoxRec_far_sideOcc (Cat := Cat) ops scale r r' d N hF hI'.backward hndB hNV hjP hjV hqB hk
    simpa [slFarIts, RItem.sideCode, farSide] using this
  · -- the white corner of the hub
    intro it hit q sd _ hs
    exact sideOcc_of_tree hpSB hnd₂ hndB hTx₂ hTxB (by rw [hsegR] at hit; exact hit) hs

/-- **The facts of the two faces of the record after the box in the final digon** that the first retirement reads:
`W` and the box face are tracked, and the record keeps the cover of its faces. -/
theorem slBoxRec_faceFacts_final (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (∃ tB, Record.FaceTrack K (r.slBoxRec ops scale r' d N) 0
      (slFarIts (r.slBoxPs ops scale r' d N) ++ (r.slBoxSg d ++ r.slBoxM d)) tB) ∧
    (∃ tD, Record.FaceTrack K (r.slBoxRec ops scale r' d N) 1
      (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale r' d N)).reverse) tD) ∧
    FaceCover Cat K (r.slBoxRec ops scale r' d N) :=
  slBoxRec_tracks_final D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hBF x r r' d N hH hA
    hPG hFCG hop hH' hcov' hfin hside hN fun hY hA0 =>
      slBoxRec_W_unrot_cover D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW x r r' d N hH hA hPG
        hFCG hop hH' hcov' hfin hside hN hY hA0

end Holds

end SymPlGH.Paper.Section14Record
