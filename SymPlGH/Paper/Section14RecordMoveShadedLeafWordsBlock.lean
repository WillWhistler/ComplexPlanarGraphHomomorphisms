module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeline
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBlock
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxLeaf
public import SymPlGH.Paper.Section14RecordMoveShadedGhostWords
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWDigon
public import SymPlGH.Paper.Section14RecordMoveM2FacesMovedItems
public import SymPlGH.Paper.Section14RecordMoveWBClearSpotSides

/-!
# The block `S_u B` of the face `W` against the closed tree of the leaf (proof of Lemma 14.23, `Boxes`)

On the program of the normal forms, the items of a tree of the record read, item by item, the strings of the entries
of its contour (`Record.sl_tree_words`); the items of the stretch on the edge of the leaf's dart read, merged, the
entries of the graft of the leaf before the block ends (`Record.sl_xg_block`, `Record.sl_yg_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked


/-- The graft at `Q_y` has at least as many entries in its contour as are read before the block ends. -/
theorem ygNearCount_le (I : List (Bool × RTree)) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ)
    (nodes : List (Option ℕ)), ygNearCount fs nodes ≤ (ygR (fs ++ I) keys nodes).contour.length
  | [], _, _ => Nat.zero_le _
  | f :: fs, keys, nodes => by
    by_cases hf : f.1 = true
    · have e : ygR (f :: fs ++ I) keys nodes = .equality (.cons f.2 (.cons (ygR (fs ++ I) keys nodes) .nil)) := by
        simp [ygR, hf]
      rw [e]
      simp only [ygNearCount, hf, ite_true, RTree.contour, RForest.contour, List.length_append, List.length_nil]
      have := ygNearCount_le I fs keys nodes; omega
    · cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs ++ I) keys nodes = ygR (fs ++ I) keys.tail nodes.tail := by
          simp only [List.cons_append, ygR, hf, Bool.false_eq_true, ite_false]; rw [hn]
        rw [e]
        simp only [ygNearCount, hf, Bool.false_eq_true, ite_false, hn]
        have := ygNearCount_le I fs keys.tail nodes.tail; omega
      | some p =>
        have e : ygR (f :: fs ++ I) keys nodes = .crossing (keys.headD 0) p true (ygR (fs ++ I) keys.tail nodes.tail) := by
          simp only [List.cons_append, ygR, hf, Bool.false_eq_true, ite_false]; rw [hn]
        rw [e]
        simp only [ygNearCount, hf, Bool.false_eq_true, ite_false, hn, RTree.contour, List.length_cons,
          List.length_append, List.length_nil]
        have := ygNearCount_le I fs keys.tail nodes.tail; omega

theorem RTree.ritems_length_contour (t : RTree) : t.ritems.length = t.contour.length := by
  rw [← RTree.zitems_fst, ← RTree.zitems_snd, List.length_map, List.length_map]

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- An item of the record, flagged, reads on the program of the normal forms its string. -/
theorem sl_flag_word {it : RItem} (hit : it.node < r.program.length) :
    crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2 = r.itemWord it := by
  obtain ⟨more, hm⟩ := sl_program_ext hI d
  rw [hm, crossWord_grow_sl _ _ (by rw [slItemFlag_node]; exact hit), ← itemWord_eq_slFlag]

/-- **The items of a tree of the record read, on the program of the normal forms, the entries of its contour.** -/
theorem sl_tree_words {t : RTree} (ht : t ∈ r.rtrees) :
    t.ritems.map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) =
      t.contour.map (fun x => crossWord (r.slProgram d) x.1 x.2) := by
  obtain ⟨more, hm⟩ := sl_program_ext hI d
  have hb := hI.treesBelow t ht
  rw [← RTree.zitems_fst, ← RTree.zitems_snd, List.map_map, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  have hit : z.1 ∈ t.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hz
  have hx : z.2 ∈ t.contour := by rw [← RTree.zitems_snd]; exact List.mem_map_of_mem hz
  simp only [Function.comp_apply]
  rw [sl_flag_word hI d (RTree.mem_ritems t hb _ hit).2, Record.zitems_itemWord hI.keysNodup ht z hz, hm,
    crossWord_grow_sl _ _ (RTree.contour_below t hb _ hx)]

/-- The items of the trees of a stretch read the entries of their contours. -/
theorem sl_stretch_words {fs : List (Bool × RTree)} (hfs : ∀ f ∈ fs, f.2 ∈ r.rtrees) :
    (stretchItemsOf fs).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) =
      (stretchContour fs).map (fun x => crossWord (r.slProgram d) x.1 x.2) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [stretchItemsOf, stretchContour, List.flatMap_cons, List.map_append] at ih ⊢
    rw [sl_tree_words hI d (hfs f List.mem_cons_self), ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)]

/-- The program of the normal forms extends the program with the strings of the left trees. -/
theorem sl_program_sLL : ∃ more, r.slProgram d = (r.sbParts d).sLL.2 ++ more := by
  obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  exact ⟨a ++ b, by unfold Record.slProgram; rw [eb, ea]; simp⟩

/-- **The items of `I` read, merged, the entries of the graft at `P_x` before the block ends**: the near side of the
crossing by the string of `I`, or nothing when `I` has no contour. -/
theorem sl_xg_block :
    Coarsens ((stretchItemsOf (r.sbParts d).I).map
        (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2))
      (((r.sbParts d).xg.contour.take (if (r.sbParts d).sI.1.isSome then 1 else 0)).map
        (fun x => crossWord (r.slProgram d) x.1 x.2)) := by
  have hfs : ∀ f ∈ (r.sbParts d).I, f.2 ∈ r.rtrees := r.mem_rtrees_of_lookup _
  rw [sl_stretch_words hI d hfs]
  have hx : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  cases hs : (r.sbParts d).sI.1 with
  | none =>
    have h0 : stretchContour (r.sbParts d).I = [] := sb_sI_none hI d hs
    rw [h0]; exact Coarsens.nil
  | some p =>
    rw [hx, hs]
    simp only [xgR, RTree.contour, Option.isSome_some, ite_true, Bool.not_true, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil]
    refine (Coarsens.single _).of_eq rfl ?_
    congr 1
    have hc : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
      intro x hx'
      obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx'
      exact RTree.contour_below f.2 (hI.treesBelow f.2 (hfs f hf)) x hx'
    obtain ⟨⟨m₁, e₁⟩, -, hP, hw, -⟩ := pushAll_spec hI.backward (stretchContour (r.sbParts d).I) hc
    have hsI : (r.sbParts d).sI = pushAll r.program (stretchContour (r.sbParts d).I) := rfl
    rw [← hsI] at hP hw e₁
    rw [hs] at hP hw
    obtain ⟨-, -, ⟨m₂, e₂⟩, -⟩ := Record.sb_sLL_spec hI d
    obtain ⟨m₃, e₃⟩ := sl_program_sLL hI d
    have hpl : p < (r.sbParts d).sI.2.length := hP p rfl
    have hword : (r.slProgram d).word p = itemsString r.program (stretchContour (r.sbParts d).I) := by
      rw [e₃, e₂, List.append_assoc, WordProgram.word_append _ _ hpl]; exact hw
    obtain ⟨m₀, e₀⟩ := sl_program_ext hI d
    rw [show crossWord (r.slProgram d) p false = (r.slProgram d).word p from rfl, hword,
      ← itemsString_grow_sl r.program m₀ _ hc, ← e₀, itemsString, List.flatMap_def]

/-- **The items of the trees `fs` of the stretch on the edge of the leaf's dart read, merged, the entries of the graft
at `Q_y` before the block ends**: the contour of a tree of the right side, the near side of the crossing of a tree of
the left side. -/
theorem sl_ygR_block (I : List (Bool × RTree)) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ)
    (nodes : List (Option ℕ)), (∀ f ∈ fs, f.2 ∈ r.rtrees) → LeftNodesOK (r.slProgram d) r.program (fs ++ I) nodes →
    Coarsens ((stretchItemsOf fs).map
        (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2))
      (((ygR (fs ++ I) keys nodes).contour.take (ygNearCount fs nodes)).map
        (fun x => crossWord (r.slProgram d) x.1 x.2))
  | [], _, _, _, _ => by simp [stretchItemsOf, ygNearCount]; exact Coarsens.nil
  | f :: fs, keys, nodes, hfs, hok => by
    have ht := hfs f List.mem_cons_self
    have hfs' : ∀ g ∈ fs, g.2 ∈ r.rtrees := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hcons : stretchItemsOf (f :: fs) = f.2.ritems ++ stretchItemsOf fs := by simp [stretchItemsOf]
    rw [hcons, List.map_append, sl_tree_words hI d ht]
    by_cases hf : f.1 = true
    · simp only [List.cons_append, LeftNodesOK, hf, ite_true] at hok
      have e : ygR (f :: fs ++ I) keys nodes = .equality (.cons f.2 (.cons (ygR (fs ++ I) keys nodes) .nil)) := by
        simp [ygR, hf]
      rw [e]
      have hc : (RTree.equality (.cons f.2 (.cons (ygR (fs ++ I) keys nodes) .nil))).contour =
          f.2.contour ++ (ygR (fs ++ I) keys nodes).contour := by simp [RTree.contour, RForest.contour]
      have hn : ygNearCount (f :: fs) nodes = f.2.contour.length + ygNearCount fs nodes := by
        simp [ygNearCount, hf]
      rw [hc, hn, List.take_length_add_append, List.map_append]
      exact (Coarsens.refl _).append (sl_ygR_block I fs keys nodes hfs' hok)
    · have hf' : f.1 = false := by simpa using hf
      simp only [List.cons_append, LeftNodesOK, hf, Bool.false_eq_true, ite_false] at hok
      obtain ⟨hnode, hok'⟩ := hok
      revert hnode
      cases hn : nodes.headD none with
      | none =>
        intro hc0
        have e : ygR (f :: fs ++ I) keys nodes = ygR (fs ++ I) keys.tail nodes.tail := by
          simp only [List.cons_append, ygR, hf, Bool.false_eq_true, ite_false]; rw [hn]
        have hn' : ygNearCount (f :: fs) nodes = ygNearCount fs nodes.tail := by
          simp only [ygNearCount, hf', Bool.false_eq_true, ite_false]; rw [hn]; simp
        rw [e, hn', hc0]
        simpa using sl_ygR_block I fs keys.tail nodes.tail hfs' hok'
      | some p =>
        rintro ⟨hp, hw⟩
        have e : ygR (f :: fs ++ I) keys nodes =
            .crossing (keys.headD 0) p true (ygR (fs ++ I) keys.tail nodes.tail) := by
          simp only [List.cons_append, ygR, hf, Bool.false_eq_true, ite_false]; rw [hn]
        have hn' : ygNearCount (f :: fs) nodes = ygNearCount fs nodes.tail + 1 := by
          simp only [ygNearCount, hf', Bool.false_eq_true, ite_false]; rw [hn]; simp only []; omega
        have hle := ygNearCount_le I fs keys.tail nodes.tail
        rw [e, hn']
        simp only [RTree.contour, Bool.not_true, List.take_succ_cons, List.map_cons]
        rw [List.take_append_of_le_length hle]
        have hcb : ∀ x ∈ f.2.contour, x.1 < r.program.length := RTree.contour_below f.2 (hI.treesBelow _ ht)
        obtain ⟨m₀, e₀⟩ := sl_program_ext hI d
        have hflat : (f.2.contour.map fun x => crossWord (r.slProgram d) x.1 x.2).flatten =
            crossWord (r.slProgram d) p false := by
          rw [show crossWord (r.slProgram d) p false = (r.slProgram d).word p from rfl, hw,
            ← itemsString_grow_sl r.program m₀ _ hcb, ← e₀, itemsString, List.flatMap_def]
        have := (Coarsens.single (f.2.contour.map fun x => crossWord (r.slProgram d) x.1 x.2)).append
          (sl_ygR_block I fs keys.tail nodes.tail hfs' hok')
        rw [hflat] at this
        exact this

/-- The nodes of the strings of the trees of the left side, on the program of the normal forms. -/
theorem sl_leftNodes_ok :
    LeftNodesOK (r.slProgram d) r.program ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbParts d).sL.1 := by
  obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨-, -, -, ⟨m', em'⟩⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m, em⟩ := sl_program_sLL hI d
  refine leftNodes_ok _ _ hB₁ (fun f hf => (Record.sb_JI_fine hI d f hf).1) ⟨m₁, e₁⟩ ⟨m' ++ m, ?_⟩
  rw [em, em', List.append_assoc]; rfl

/-- **The items of `J` read, merged, the entries of the graft at `Q_y` before the block ends.** -/
theorem sl_yg_block :
    Coarsens ((stretchItemsOf (r.sbParts d).J).map
        (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2))
      (((r.sbParts d).yg.contour.take (ygNearCount (r.sbParts d).J (r.sbParts d).sL.1)).map
        (fun x => crossWord (r.slProgram d) x.1 x.2)) :=
  sl_ygR_block hI d (r.sbParts d).I (r.sbParts d).J _ (r.sbParts d).sL.1 (r.mem_rtrees_of_lookup _)
    (sl_leftNodes_ok hI d)

/-- **The block `S_u B` of `W`, item by item, merges to the entries `V` of the closed tree of the leaf**, when the
white corner of the leaf in `W` reads the items of the tree of the leaf, a tree of the record. -/
theorem sl_block_coarse_of (hFF : r.graph.F (r.graph.F d) = d)
    (hT : (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2 ∈ r.rtrees)
    (hseg : r.slSegU d = (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2.ritems) :
    Coarsens ((r.slSegU d ++ r.slBs d).map
        (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2))
      ((r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2)) := by
  set T := (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2 with hTdef
  have hV : r.slV d = T.contour ++ ((if r.graph.slSide d then (r.slParts d).yg else (r.slParts d).xg).contour.take
      (if r.graph.slSide d then ygNearCount (r.slParts d).J (r.slParts d).sL.1
        else if (r.slParts d).sI.1.isSome then 1 else 0)) := by
    unfold Record.slV Record.slCntU Record.slTu₀
    rw [← hTdef]
    simp only [closedWith, RTree.contour, RForest.contour, List.append_nil]
    rw [List.take_length_add_append]
  rw [hV, List.map_append, List.map_append, hseg, sl_tree_words hI d hT]
  refine (Coarsens.refl _).append ?_
  have hBs : r.slBs d = stretchItemsOf ((r.stretches.lookup d).getD []) := rfl
  by_cases hs : r.graph.slSide d = true
  · have hJ : (r.sbParts d).J = (r.stretches.lookup d).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
      unfold DartCode.sbE₂ DartCode.sbE₁
      rw [show r.graph.shore.getD d false = true from hs, _root_.if_pos rfl, hFF]
    rw [hBs, ← hJ]
    simp only [hs, ite_true]
    exact sl_yg_block hI d
  · have hs' : r.graph.slSide d = false := by simpa using hs
    have hI' : (r.sbParts d).I = (r.stretches.lookup d).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
      unfold DartCode.sbE₁
      rw [show r.graph.shore.getD d false = false from hs', _root_.if_neg (by decide)]
    rw [hBs, ← hI']
    simp only [hs', Bool.false_eq_true, ite_false]
    exact sl_xg_block hI d

end Record

/-! ## The white corner of the leaf -/

section Leaf

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- The face of the bigon of a doubled leaf, walked twice, returns to the leaf's dart. -/
theorem sl_FF (hd : DenotesE Kt K r nm e st) {y : D} (move : LeafAt st.S st.OuterP (fun _ => False) y) :
    r.graph.F (r.graph.F (e y).val) = (e y).val := by
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hfy : SymPlGH.Decision.Even.Open.facePerm st.S y = st.S.right (st.S.left y) := move.2.2.1
  have hff : SymPlGH.Decision.Even.Open.facePerm st.S (SymPlGH.Decision.Even.Open.facePerm st.S y) = y := by
    rw [hfy]
    show st.S.left (st.S.right (st.S.right (st.S.left y))) = y
    rw [st.C.pairInvolutive]
    exact move.1.second_to_first
  have e1 : r.graph.F (e y).val = (e (SymPlGH.Decision.Even.Open.facePerm st.S y)).val := (hF y).symm
  rw [e1, ← hF, hff]

/-- **The tree of a vertex of degree two reads the legs of the corner of its dart in a shaded face.** -/
theorem sl_corner_tree_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hs : StageInv K letters r) {y : D} (h2 : st.S.left (st.S.left y) = y)
    (hb : st.C.faceColour y = true) :
    readingLegs r.program nm (r.vertexTrees.getD (r.vertexTrees.findIdx
        (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y)))) (0, .equality .nil)).2.ritems =
      itemLegs (st.seg y) := by
  obtain ⟨hix, v, hv, hyv, -, hM⟩ := sb_findIdx_spec hd hu y
  set t := (r.vertexTrees.getD (r.vertexTrees.findIdx
    (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y)))) (0, .equality .nil)).2 with htdef
  have ht : t ∈ r.rtrees := by
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
    rw [List.getD_eq_getElem _ _ hix]; exact List.getElem_mem _
  have hitems : (t.toCTree r.program nm).items = v.tree.items :=
    items_of_merged_clean hM.2 (CTree.clean_clean v.tree)
  have hba : st.black y = false := by
    unfold OState.black
    rw [st.C.colour_at_next_vertex, hb]; rfl
  have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hmem : ∀ z ∈ v.root :: v.ds, z = y ∨ z = st.S.left y := fun z hz =>
    sl_sameCycle_two h2 (Equiv.Perm.sameCycle_inv.mp (hcyc.sameCycle_of_mem hyv hz))
  have hroot_black : st.black v.root = true :=
    hu.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hry : v.root ≠ y := fun h => by rw [h, hba] at hroot_black; exact absurd hroot_black (by decide)
  have hroot : v.root = st.S.left y := (hmem v.root List.mem_cons_self).resolve_left hry
  have hnd := hcyc.nodup
  have hds : ∀ z ∈ v.ds, z = y := by
    intro z hz
    have hzr : z ≠ v.root := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hz)
    exact (hmem z (List.mem_cons_of_mem _ hz)).resolve_right (fun h => hzr (h.trans hroot.symm))
  have hyds : y ∈ v.ds := (List.mem_cons.mp hyv).resolve_left (fun h => hry h.symm)
  have hdsy : v.ds = [y] := by
    obtain ⟨a, rest, hr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hyds)
    have ha : a = y := hds a (by rw [hr]; exact List.mem_cons_self)
    have hnd' : (a :: rest).Nodup := by rw [← hr]; exact (List.nodup_cons.mp hnd).2
    have hrest : rest = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
      have hz' : z = y := hds z (by rw [hr]; exact List.mem_cons_of_mem _ hz)
      exact (List.nodup_cons.mp hnd').1 (by rw [ha, ← hz']; exact hz)
    rw [hr, ha, hrest]
  rw [readingLegs_ritems r.program nm t (hs.fit t ht), hitems, hu.items v hv, hdsy]
  simp [OState.cornerItems, hba]

/-- **The tree of the leaf reads the legs of the white corner of the leaf.** -/
theorem sl_leaf_tree_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hs : StageInv K letters r) {y : D} (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hb : st.C.faceColour y = true) :
    readingLegs r.program nm (r.vertexTrees.getD (r.vertexTrees.findIdx
        (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y)))) (0, .equality .nil)).2.ritems =
      itemLegs (st.seg y) :=
  sl_corner_tree_legs hd hu hs move.1.second_to_first hb

/-- **The white corner of the leaf in `W` reads the items of the tree of the leaf**, from the legs of the block `S_u B`
of `W` against the state. -/
theorem sl_segU_items (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {c y : D} (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hb : st.C.faceColour y = true) (ha : Applies r .shadedLeaf (e y).val) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k)
    (hK : readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
      k.S₀.blK k.pl k.s)
    (hmem : ∀ it ∈ r.slSegU (e y).val, it ∈ r.allItems) :
    (if r.graph.slSide (e y).val then (r.slParts (e y).val).vy else (r.slParts (e y).val).vx).1.2 ∈ r.rtrees ∧
      r.slSegU (e y).val =
        (if r.graph.slSide (e y).val then (r.slParts (e y).val).vy else (r.slParts (e y).val).vx).1.2.ritems := by
  set d := (e y).val with hddef
  have hS := slShape_of_denotes hd hu hrun ha
  have hFF := sl_FF hd move
  have hk0 := SLCase.Valid.S₀_eq h
  obtain ⟨-, -, -, -, hU⟩ := SLCase.Valid.base h
  -- the tree of the leaf is not re-rooted
  set i := r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y))) with hidef
  have hT : (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2 =
      (r.vertexTrees.getD i (0, .equality .nil)).2 ∧ i < r.vertexTrees.length := by
    by_cases hsd : r.graph.slSide d = true
    · have hiy : (r.sbParts d).iy = i := by
        show r.vertexTrees.findIdx _ = _
        unfold DartCode.sbE₂ DartCode.sbE₁
        rw [show r.graph.shore.getD d false = true from hsd, _root_.if_pos rfl, hFF]
      have hcl := hS.closedY (by unfold DartCode.slClosedY; rw [hsd]; rfl)
      refine ⟨?_, hiy ▸ hS.iy_lt⟩
      simp only [hsd, ite_true]
      show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).1.2 = _
      rw [sbRerootAt, _root_.if_pos hcl.1, hiy]
    · have hsd' : r.graph.slSide d = false := by simpa using hsd
      have hix : (r.sbParts d).ix = i := by
        show r.vertexTrees.findIdx _ = _
        unfold DartCode.sbE₁
        rw [show r.graph.shore.getD d false = false from hsd', _root_.if_neg (by decide)]
      have hcl := hS.closedX (by unfold DartCode.slClosedX; rw [hsd']; rfl)
      refine ⟨?_, hix ▸ hS.ix_lt⟩
      simp only [hsd', Bool.false_eq_true, ite_false]
      show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).1.2 = _
      rw [sbRerootAt, _root_.if_pos hcl.1, hix]
  obtain ⟨hTe, hilt⟩ := hT
  have hmemT : (r.vertexTrees.getD i (0, .equality .nil)).2 ∈ r.rtrees := by
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
    rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem _
  rw [hTe]
  refine ⟨hmemT, ?_⟩
  -- the legs of the white corner of the leaf
  have hfr : ∀ z, k.S₀.fringes z = st.fringes z := by intro z; rw [hk0]; rfl
  have hsegI : ∀ z, itemLegs (k.S₀.seg z) = itemLegs (st.seg z) := by
    intro z; rw [hk0]; exact itemLegs_liftSeg st c z
  have hBs : readingLegs r.program nm (r.slBs d) = intervalLegs (k.S₀.fringes (k.S₀.blU k.pl k.s)) := by
    rw [hU, hfr, intervalLegs, fringe_legs hd hs y]; rfl
  have hlegs : readingLegs r.program nm (r.slSegU d) = itemLegs (st.seg y) := by
    rw [OState.blK, hBs] at hK
    rw [List.append_cancel_right hK, hU, hsegI]
  -- equal legs, equal items
  obtain ⟨-, hTL, hTw⟩ := treeItems_facts_stage hu hs hd
  have hne : ∀ it ∈ r.treeItems, it.legs r.program nm ≠ [] := fun it hit => by
    simp [RItem.legs, names, (hTw it hit).2]
  refine items_eq_of_readingLegs_pool r.program nm hTL hne _ _ (fun x hx => hrun.itemsOfTrees x (hmem x hx))
    (fun x hx => List.mem_flatMap.mpr ⟨_, hmemT, hx⟩) ?_
  rw [hlegs, sl_leaf_tree_legs hd hu hs move hb]

/-- **(S1) The block `S_u B` of `W`, item by item, merges to the entries `V` of the closed tree of the leaf.** -/
theorem sl_block_coarse (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {c y : D} (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hb : st.C.faceColour y = true) (ha : Applies r .shadedLeaf (e y).val) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k)
    (hK : readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
      k.S₀.blK k.pl k.s)
    (hmem : ∀ it ∈ r.slSegU (e y).val, it ∈ r.allItems) :
    ∃ B : List (List Word),
      B.flatten = (r.slSegU (e y).val ++ r.slBs (e y).val).map
        (fun it => crossWord (r.slProgram (e y).val) (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slV (e y).val).map (fun x => crossWord (r.slProgram (e y).val) x.1 x.2) := by
  obtain ⟨hT, hseg⟩ := sl_segU_items hd hu hrun hs move hb ha h hK hmem
  obtain ⟨B, h₁, h₂⟩ := Record.sl_block_coarse_of hrun (e y).val (sl_FF hd move) hT hseg
  exact ⟨B, h₁.symm, h₂.symm⟩

end Leaf

end SymPlGH.Paper.Section14Record
