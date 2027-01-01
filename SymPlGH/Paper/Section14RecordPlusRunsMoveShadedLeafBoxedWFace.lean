module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalReading
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsOther

/-!
# The runs of the shaded doubled leaf: the face `W` of the record after the box in the final digon (proof of
Lemma 14.23)

In the final digon, after the two rotations `W` reads `S_u B S_h A` and holds the rotated content of `W`
(`slRotStage_holds`), the rest `ρ` being empty. After the box `W` reads the far sides of the fresh crossings, then
`S_h M'`. The target items of the rotated content keep their words: the block `S_u B` merges to the entries of `V`,
which the far sides of the fresh crossings read (`Record.slBoxRec_far_string`); `S_h` is the closed tree of the hub,
which stays a tree after the box; and `A`, the items of the stretch `I`, reads the string of `I`, which the near side
of the crossing `2b` reads (`M' = 2b⁻`). So `W` is tracked after the box (`slBoxRec_trackW_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The string of an item is the string of its node with its passage. -/
theorem itemWord_eq_flag (r : Record) (it : RItem) :
    r.itemWord it = crossWord r.program (r.slItemFlag it).1 (r.slItemFlag it).2 := by
  unfold Record.itemWord Record.slItemFlag
  rcases it with ⟨k, _ | _ | _, p⟩
  · simp [crossWord]
  · cases ((r.rtrees.map (RTree.invOf k)).reduceOption.headD false) <;> simp [crossWord, dualWord_dualWord]
  · rfl

theorem crossWord_ext_sl {W V : WordProgram} (h : ∃ more, W = V ++ more) {p : ℕ} (hp : p < V.length) (b : Bool) :
    crossWord W p b = crossWord V p b := by
  unfold crossWord; rw [word_ext h hp]

theorem wordOf_ext_sl {W V : WordProgram} (h : ∃ more, W = V ++ more) {it : RItem} (hp : it.node < V.length)
    (b : Bool) : wordOf W b it = wordOf V b it := by
  unfold wordOf; rw [crossWord_ext_sl h hp, word_ext h hp]

/-- **The items of the stretch of trees of a record read the string of its contour.** -/
theorem stretch_itemWords {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) (fs : List (Bool × RTree))
    (hfs : ∀ f ∈ fs, f.2 ∈ r.rtrees) :
    (stretchItemsOf fs).flatMap r.itemWord = itemsString r.program (stretchContour fs) := by
  rw [← stretchZ_fst, ← stretchZ_snd, List.flatMap_map]
  unfold itemsString
  rw [List.flatMap_map]
  refine List.flatMap_congr fun z hz => ?_
  obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.mp hz
  exact Record.zitems_itemWord hnd (hfs f hf) z hzf

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **In the final digon `W` is tracked after the box** (see the head of the file): the rotated content of `W` has
target items with the words of the far sides of the fresh crossings, then of `S_h M'`. -/
theorem slBoxRec_trackW_final (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup)
    (hNV : ∃ more, r'.program = (r.slNV ops scale d N).2 ++ more)
    (hVB : ∀ x ∈ r.slV d, x.1 < (r.slBoxR ops scale d N).1.program.length) :
    ∃ tB, Record.FaceTrack K (r.slBoxRec ops scale r' d N) 0
      (slFarIts (r.slBoxPs ops scale r' d N) ++ (r.slBoxSg d ++ r.slBoxM d)) tB ∧
      (r'.exprLegs K (r.slRf₂ ops d).2.node = some ([], tB)) := by
  set SB := r.slBoxRec ops scale r' d N with hSB
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  have hI := hH.1
  have hI' := hH'.1
  obtain ⟨hflen, hW0⟩ := sl_final_shape ops test scale hH hA hop hH' hfin
  have hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length := by rw [hW0, hflen]; omega
  obtain ⟨s₂, F₂, hsh₂, hfl₂, hrd₂, hcon₂, -, -⟩ := slRotStage_holds D Cat K Kt letters decs PM ops test scale hCat hNew
    hK htr hF hWL hOW x r r' d hH hA hPG hFCG hop hH' hcov'
  have hs₂p : s₂.program = r'.program := by rw [hsh₂]; rfl
  have hs₂e : s₂.exprs = r'.exprs := by rw [hsh₂]; rfl
  have hs₂t : s₂.rtrees = (r.slRr r' d).rtrees := by rw [hsh₂]; rfl
  obtain ⟨t, hlt, hwt⟩ := F₂.words _ (by rw [hfl₂]; exact hW)
  rw [hcon₂] at hlt
  rw [hrd₂] at hwt
  have hlt' : r'.exprLegs K (r.slRf₂ ops d).2.node = some ([], t) := by
    rw [← hlt]; unfold Record.exprLegs; rw [hs₂p, hs₂e]
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  have hRr : ∃ more, r'.program = r.program ++ more :=
    (slExt_trans (slExt_trans (program_extends' r (r.slProgram d) (Record.slProgram_extends hI d)) hE₀₂) hR₂).program
  have hRs : ∃ more, r'.program = r.slProgram d ++ more := (slExt_trans hE₀₂ hR₂).program
  have hs₂iw : ∀ it ∈ r.allItems, s₂.itemWord (rl it) = r.itemWord it := by
    intro it hit
    have e : s₂.itemWord (rl it) = (r.slRr r' d).itemWord (rl it) := by
      rw [Record.itemWord_eq, Record.itemWord_eq, hs₂t, hs₂p]; rfl
    rw [e]
    have hH₀ := hH
    obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
    obtain ⟨e', hde⟩ := hden.exists_e
    exact Record.slRr_itemWord hI (slShape_of_denotes hde hu hI hA) hRr hit
  -- the final digon
  obtain ⟨hrho, hTm, hseg⟩ := sl_final_segR hH hA hfin hside
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, h, -⟩ := slAt_of_holds D hH hA (.inr hside)
  have hs := h.stageInv
  have hSh := h.slShape
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  obtain ⟨ht₀, hc₀, -, -, -⟩ := h.tu₀_facts
  have ha' : Applies r .shadedLeaf (e y).val := by rw [h.dart]; exact hA
  obtain ⟨-, p2, -, -, -, -, -, hmem, -⟩ :=
    sl_W_core_digon h.den h.uinv hI hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
  have hcoarse := sl_blockCoarse h.den h.uinv hI hs h.move h.black ha' h.valid p2
    (fun it hit => hmem it (by simp [hit]))
  rw [h.dart] at hcoarse hmem
  -- the block `S_u B` and the far sides of the fresh crossings
  have hE1 : (r.slSegU d ++ r.slBs d).flatMap r.itemWord = itemsString r'.program (r.slV d) := by
    obtain ⟨B, hB₁, hB₂⟩ := hcoarse
    have key := congrArg List.flatten hB₁
    rw [List.flatten_flatten, hB₂] at key
    rw [List.flatMap_def, List.map_congr_left (g := fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
      (r.slItemFlag it).2) ?_, ← key]
    · unfold itemsString
      rw [List.flatMap_def]
      congr 1
      refine List.map_congr_left fun z hz => ?_
      exact (crossWord_ext_sl hRs (hc₀ z (List.mem_of_mem_take hz)) _).symm
    · intro it hit
      have hit' : it ∈ r.allItems := hmem it (by simp only [List.mem_append] at hit ⊢; tauto)
      rw [itemWord_eq_flag, slItemFlag_fst]
      exact (crossWord_ext_sl (Record.slProgram_extends hI d) (Record.item_node_lt hI hit') _).symm
  -- the items kept by the re-rooting
  have hcx : r.graph.slClosedX d = true := by simp [DartCode.slClosedX, hfin]
  have hvx : (r.sbParts d).vx = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil), []) := by
    rw [Record.sbParts_vx]; unfold sbRerootAt; rw [if_pos (hSh.closedX hcx).1]
  have hvx' : (r.slParts d).vx = (r.sbParts d).vx := rfl
  have hrl : ∀ it : RItem, it.key ∉ sbPath r d → rl it = it := by
    intro it hk
    rw [hrl]
    unfold relabel
    rw [if_neg (fun hm => hk ((Record.sbRrKeys_iff r d it.key).mp hm))]
  have hpath : ∀ κ ∈ sbPath r d, κ < r.sbKeyBound := by
    intro κ hκ
    rcases List.mem_append.mp hκ with hκ | hκ
    · rw [hvx] at hκ; cases hκ
    · have := sl_vy_path_keys hSh κ hκ
      refine lt_foldr_max_succ _ κ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ?_, this⟩))
      show _ ∈ r.vertexTrees.map Prod.snd ++ _
      refine List.mem_append_left _ (List.mem_map_of_mem ?_)
      rw [List.getD_eq_getElem _ _ hSh.iy_lt]; exact List.getElem_mem _
  have hX : ∀ it ∈ r.slSegR d, rl it = it := by
    intro it hit
    refine hrl it fun hk => ?_
    rw [hseg, hvx', hvx] at hit
    have hk' := RTree.ritems_key_mem _ it hit
    rcases List.mem_append.mp hk with hk | hk
    · rw [hvx] at hk; cases hk
    · exact sl_X_off_vy hI hSh _ hk' hk
  have h2b : ∀ c, ∀ it ∈ r.sbSide2b d c, rl it = it := by
    intro c it hit
    refine hrl it fun hk => ?_
    unfold Record.sbSide2b at hit
    split at hit
    · simp only [List.mem_singleton] at hit
      subst hit
      have := hpath _ hk
      simp only at this; omega
    · cases hit
  have hmap : ∀ l : List RItem, (∀ it ∈ l, rl it = it) → l.map rl = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left hl
  have hSg : r.slBoxSg d = r.slSegR d := hmap _ hX
  have hM : r.slBoxM d = r.sbSide2b d false := by
    unfold Record.slBoxM; rw [hside, if_pos rfl, hrho, List.nil_append]; exact hmap _ (h2b false)
  -- the white corner of the hub
  have hndB := Record.slBoxRec_keys_nodup ops scale r r' d N hP
  have hTB : (r.slParts d).vx.1.2 ∈ SB.rtrees := by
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
  have hE2 : (r.slSegR d).flatMap SB.itemWord = (r.slSegR d).flatMap r.itemWord := by
    refine List.flatMap_congr fun it hit => ?_
    have hit' : it ∈ r.allItems := hmem it (by simp [hit])
    have hk : it.key ∈ (r.slParts d).vx.1.2.keys := by rw [hseg] at hit; exact RTree.ritems_key_mem _ it hit
    rw [Record.itemWord_of_tree hndB hTB hk, Record.itemWord_of_tree hI.keysNodup hTm hk]
    exact wordOf_ext_sl hRr (Record.item_node_lt hI hit') _
  -- the stretch `A` and the near side of `2b`
  have hE3 : (r.slA d).flatMap r.itemWord = (r.sbSide2b d false).flatMap SB.itemWord := by
    have hH₀ := hH
    obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden, hu, -, -, -, -⟩ := hH₀
    obtain ⟨e', hde⟩ := hden.exists_e
    have hWE := slWEnds_of_denotes hde hu hI hA
    obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
    have hdc : d < r.graph.count := hA.1
    have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
    have hFF : r.graph.F (r.graph.F d) = d := by
      show r.graph.L (r.graph.R (r.graph.F d)) = d
      rw [hWE.RF]; exact hA.2.1
    obtain ⟨-, hsT⟩ := Record.sl_stretch_sides (r := r) (d := d) hRL hFF
    rw [(hsT hside).2]
    cases hsI : (r.sbParts d).sI.1 with
    | none =>
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have hI0 : stretchItemsOf (r.sbParts d).I = [] := by
        have := length_stretchItemsOf (r.sbParts d).I
        rw [hc] at this; exact List.length_eq_zero_iff.mp this
      have hs0 : r.sbSide2b d false = [] := by unfold Record.sbSide2b; rw [hsI]
      rw [hI0, hs0]; rfl
    | some p =>
      have hs1 : r.sbSide2b d false = [⟨2 * r.sbKeyBound, some false, p⟩] := by unfold Record.sbSide2b; rw [hsI]
      rw [hs1, stretch_itemWords hI.keysNodup (r.sbParts d).I (fun f hf => r.mem_trees_lookup (r.graph.sbE₁ d) f hf)]
      set l := stretchContour (r.sbParts d).I with hl
      have hlb : ∀ x ∈ l, x.1 < r.program.length := by
        intro x hx
        obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
        exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
      obtain ⟨-, -, hacc, hwY, -⟩ := pushAll_spec hI.backward l hlb
      have hpl : p < (pushAll r.program l).2.length := hacc p hsI
      have h1 : (pushAll r.program l).2.word p = itemsString r.program l := by
        rw [← hwY, show (pushAll r.program l).1 = some p from hsI]; rfl
      -- the record after the move extends the string of `I`
      obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
      obtain ⟨-, -, ⟨mI, hmI⟩, -⟩ := Record.sb_sLL_spec hI d
      obtain ⟨m₂, hm₂⟩ := hRs
      have hRI : r'.program = (pushAll r.program l).2 ++ (mI ++ mh ++ mp ++ m₂) := by
        rw [hm₂, hmp, hmh, hmI]; simp; rfl
      have hwp : r'.program.word p = itemsString r.program l := by
        rw [hRI, word_prefix _ _ _ hpl, h1]
      -- the crossing `2b` is a tree after the box
      have hT2 : RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil) ∈ SB.rtrees := by
        show _ ∈ (r.slBoxTrees ops scale r' d N).map Prod.snd ++ _
        rw [Record.slBoxTrees_eq]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil)),
          List.mem_append_left _ (List.mem_append_right _ ?_), rfl⟩)
        simp [Record.slMidTrees, hside, crossTreeOf, hsI]
      have hk2 : (⟨2 * r.sbKeyBound, some false, p⟩ : RItem).key ∈
          (RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil)).keys := by simp [RTree.keys]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [Record.itemWord_of_tree hndB hT2 hk2]
      simp [wordOf, RTree.invOf, crossWord, dualWord_dualWord]
      exact hwp.symm
  -- the words of the rotated content
  have hwt' : itemsWord r'.program t =
      ((r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slA d).flatMap r.itemWord := by
    rw [← hs₂p, hwt, List.flatMap_map, hrho, List.append_nil]
    refine List.flatMap_congr fun it hit => hs₂iw it (hmem it ?_)
    simp only [List.mem_append] at hit ⊢; tauto
  obtain ⟨-, -, -, Fp⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW x r r' d
    hH hA hPG hFCG hop hH' hcov'
  have hnd := Record.slBox_nd ops scale r r' d N hW Fp.keyed
  rw [List.map_append] at hnd
  refine ⟨t, ⟨by rw [Record.slBoxRec_faces_length]; omega, ?_, ?_, ?_, (List.nodup_append.mp hnd).1⟩, hlt'⟩
  · have := Record.slBoxRec_reading_W ops scale r r' d N hW; rw [hW0] at this; exact this
  · have := Record.slBoxRec_content_W ops scale r r' d N hW; rw [hW0] at this; rw [this]; exact hlt'
  · show itemsWord r'.program t = _
    rw [hwt', show ((r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slA d).flatMap r.itemWord =
        (r.slSegU d ++ r.slBs d).flatMap r.itemWord ++ (r.slSegR d).flatMap r.itemWord ++
          (r.slA d).flatMap r.itemWord by simp only [List.flatMap_append], hE1, List.flatMap_append,
      Record.slBoxRec_far_string ops scale r r' d N hVB hNV, hSg, hM, List.flatMap_append, hE2, hE3,
      List.append_assoc]

/-- **In the final digon the items `C_r` read the strings of the output list of the box of the leaf**: the items of
the trees of the left side and the far side of the crossing `2b`, which reads the dual of the string of `I`. -/
theorem slBoxRec_Cr_words_final (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (hA : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hP : ((r.slPreBox ops r' d).rtrees.flatMap RTree.keys).Nodup) :
    (r.slBoxCr d).flatMap (r.slBoxRec ops scale r' d N).itemWord = itemsString r'.program (r.slCfine d) := by
  set SB := r.slBoxRec ops scale r' d N with hSB
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hSh : SLShape r d := slShape_of_denotes hde hu hI hA
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  have hRs : ∃ more, r'.program = r.slProgram d ++ more := (slExt_trans hE₀₂ hR₂).program
  have hndB := Record.slBoxRec_keys_nodup ops scale r r' d N hP
  have hcx : r.graph.slClosedX d = true := by simp [DartCode.slClosedX, hfin]
  have hvx : (r.sbParts d).vx = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil), []) := by
    rw [Record.sbParts_vx]; unfold sbRerootAt; rw [if_pos (hSh.closedX hcx).1]
  have hrl' : ∀ it : RItem, it.key ∉ sbPath r d → rl it = it := by
    intro it hk
    rw [hrl]
    unfold relabel
    rw [if_neg (fun hm => hk ((Record.sbRrKeys_iff r d it.key).mp hm))]
  have hpath : ∀ κ ∈ sbPath r d, κ < r.sbKeyBound := by
    intro κ hκ
    rcases List.mem_append.mp hκ with hκ | hκ
    · rw [hvx] at hκ; cases hκ
    · have := sl_vy_path_keys hSh κ hκ
      refine lt_foldr_max_succ _ κ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ?_, this⟩))
      show _ ∈ r.vertexTrees.map Prod.snd ++ _
      refine List.mem_append_left _ (List.mem_map_of_mem ?_)
      rw [List.getD_eq_getElem _ _ hSh.iy_lt]; exact List.getElem_mem _
  have hlk : ∀ f ∈ r.sbJI d, f ∈ (r.stretches.lookup (r.graph.sbE₁ d)).getD [] ∨
      f ∈ (r.stretches.lookup (r.graph.sbE₂ d)).getD [] := by
    intro f hf
    have hJI : r.sbJI d = (r.sbParts d).J ++ (r.sbParts d).I := rfl
    rw [hJI] at hf
    rcases List.mem_append.mp hf with h1 | h1
    · exact .inr h1
    · exact .inl h1
  have hstr : ∀ f ∈ r.sbJI d, f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
    intro f hf
    have hlk' : ∀ E, f ∈ (r.stretches.lookup E).getD [] → f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
      intro E hE
      cases hl : r.stretches.lookup E with
      | none => rw [hl] at hE; cases hE
      | some l =>
        rw [hl] at hE
        exact List.mem_flatMap.mpr ⟨(E, l), mem_of_lookup' hl, List.mem_map_of_mem hE⟩
    rcases hlk f hf with h1 | h1
    · exact hlk' _ h1
    · exact hlk' _ h1
  have hL : ∀ it ∈ r.sbLeftItems d, rl it = it := by
    intro it hit
    refine hrl' it fun hk => ?_
    unfold Record.sbLeftItems at hit
    obtain ⟨f, hf, hitf⟩ := List.mem_flatMap.mp hit
    exact sl_stretch_off hI hSh (hstr f (List.mem_filter.mp hf).1) _ (RTree.ritems_key_mem _ it hitf) hk
  have h2b : ∀ c, ∀ it ∈ r.sbSide2b d c, rl it = it := by
    intro c it hit
    refine hrl' it fun hk => ?_
    unfold Record.sbSide2b at hit
    split at hit
    · simp only [List.mem_singleton] at hit
      subst hit
      have := hpath _ hk
      simp only at this; omega
    · cases hit
  have hmap : ∀ l : List RItem, (∀ it ∈ l, rl it = it) → l.map rl = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left hl
  have hCr : r.slBoxCr d = r.sbLeftItems d ++ r.sbSide2b d true := by
    unfold Record.slBoxCr; rw [hside, if_pos rfl]
    exact hmap _ fun it hit => by
      rcases List.mem_append.mp hit with h1 | h1
      · exact hL it h1
      · exact h2b true it h1
  have hCf : r.slCfine d = stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) ++
      dualList (stretchContour (r.sbParts d).I) := by
    unfold Record.slCfine; rw [hside, if_pos rfl]; rfl
  rw [hCr, hCf, List.flatMap_append, itemsString, List.flatMap_append, ← itemsString, ← itemsString]
  congr 1
  · -- the trees of the left side stay trees after the box
    have hmemB : ∀ f ∈ ((r.sbParts d).J ++ (r.sbParts d).I).filter (fun f => !f.1), f.2 ∈ SB.rtrees := by
      intro f hf
      obtain ⟨hf₁, hf₂⟩ := List.mem_filter.mp hf
      have hfJI : f ∈ r.sbJI d := hf₁
      show _ ∈ (r.slBoxTrees ops scale r' d N).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd
      refine List.mem_append_right _ ?_
      have hsel : ∀ E, (E = r.graph.sbE₁ d ∨ E = r.graph.sbE₂ d) → f ∈ (r.stretches.lookup E).getD [] →
          f.2 ∈ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd := by
        intro E hEq hE
        cases hl : r.stretches.lookup E with
        | none => rw [hl] at hE; cases hE
        | some l =>
          rw [hl] at hE
          refine List.mem_flatMap.mpr ⟨(E, l.filter fun g => g.1 != r.graph.slSide d), ?_, ?_⟩
          · unfold Record.slBoxStretches
            exact List.mem_map.mpr ⟨(E, l), mem_of_lookup' hl, by simp [hEq]⟩
          · refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hE, ?_⟩)
            rw [hside]; simpa using hf₂
      rcases hlk f hfJI with h1 | h1
      · exact hsel _ (.inl rfl) h1
      · exact hsel _ (.inr rfl) h1
    exact stretch_itemWords hndB _ hmemB
  · cases hsI : (r.sbParts d).sI.1 with
    | none =>
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have hs0 : r.sbSide2b d true = [] := by unfold Record.sbSide2b; rw [hsI]
      rw [hs0, hc]; rfl
    | some p =>
      have hs1 : r.sbSide2b d true = [⟨2 * r.sbKeyBound, some true, p⟩] := by unfold Record.sbSide2b; rw [hsI]
      rw [hs1, itemsString_dualList_sl]
      set l := stretchContour (r.sbParts d).I with hl
      have hlb : ∀ x ∈ l, x.1 < r.program.length := by
        intro x hx
        obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
        exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
      obtain ⟨⟨mr, hmr⟩, -, hacc, hwY, -⟩ := pushAll_spec hI.backward l hlb
      have hpl : p < (pushAll r.program l).2.length := hacc p hsI
      have h1 : (pushAll r.program l).2.word p = itemsString r.program l := by
        rw [← hwY, show (pushAll r.program l).1 = some p from hsI]; rfl
      obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
      obtain ⟨-, -, ⟨mI, hmI⟩, -⟩ := Record.sb_sLL_spec hI d
      obtain ⟨m₂, hm₂⟩ := hRs
      have hRI : r'.program = (pushAll r.program l).2 ++ (mI ++ mh ++ mp ++ m₂) := by
        rw [hm₂, hmp, hmh, hmI]; simp; rfl
      have hwp : r'.program.word p = itemsString r'.program l := by
        rw [hRI, word_prefix _ _ _ hpl, h1, hmr, List.append_assoc,
          itemsString_extend _ _ _ hlb]
      have hT2 : RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil) ∈ SB.rtrees := by
        show _ ∈ (r.slBoxTrees ops scale r' d N).map Prod.snd ++ _
        rw [Record.slBoxTrees_eq]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil)),
          List.mem_append_left _ (List.mem_append_right _ ?_), rfl⟩)
        simp [Record.slMidTrees, hside, crossTreeOf, hsI]
      have hk2 : (⟨2 * r.sbKeyBound, some true, p⟩ : RItem).key ∈
          (RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil)).keys := by simp [RTree.keys]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [Record.itemWord_of_tree hndB hT2 hk2]
      simp [wordOf, RTree.invOf, crossWord]
      exact congrArg WordNode.dualWord hwp

end Holds

end SymPlGH.Paper.Section14Record
