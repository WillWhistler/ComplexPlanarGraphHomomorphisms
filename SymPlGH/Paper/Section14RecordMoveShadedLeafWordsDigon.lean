module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsCfine

/-!
# The content left by the leaf in the final digon (proof of Lemma 14.23, `Boxes`)

In the final digon the white corner `S_h` of the hub in `W` reads the items of the tree of the hub
(`sl_segR_items`), and the content left by the leaf, `S_h A` and the output list of the box of the leaf, merges to the
entries of the contour of the hub's closed tree (`Record.sl_digon_coarse_of`, `sl_digon_coarse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The content left by the leaf merges to the entries of the hub's closed tree**, when the white corner of the
hub in `W` reads the items of the tree of the hub, a tree of the record. -/
theorem sl_digon_coarse_of (hRL : r.graph.R (r.graph.L d) = r.graph.F d)
    (hT : (if r.graph.slSide d then (r.slParts d).vx else (r.slParts d).vy).1.2 ∈ r.rtrees)
    (hseg : r.slSegR d = (if r.graph.slSide d then (r.slParts d).vx else (r.slParts d).vy).1.2.ritems) :
    Coarsens ((r.slSegR d ++ r.slA d).map
        (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++
        (if r.graph.slSide d then
          stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) ++
            dualList (stretchContour (r.slParts d).I)
        else stretchContour (r.slParts d).I ++
          dualList (stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1))).map
          (fun x => crossWord (r.slProgram d) x.1 x.2))
      ((r.slTh₀ d).contour.map fun x => crossWord (r.slProgram d) x.1 x.2) := by
  have hTh : (r.slTh₀ d).contour = (if r.graph.slSide d then (r.slParts d).vx else (r.slParts d).vy).1.2.contour ++
      (if r.graph.slSide d then (r.slParts d).xg else (r.slParts d).yg).contour := by
    unfold Record.slTh₀
    simp [closedWith, RTree.contour, RForest.contour]
  rw [hTh, List.map_append, List.map_append, List.append_assoc, hseg, sl_tree_words hI d hT]
  exact (Coarsens.refl _).append (sl_gh_coarse hI d hRL)

end Record

/-! ## The white corner of the hub -/

section Hub

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- At a doubled leaf, the dart across the edge of the corner of the leaf's tip is the next dart of the bigon. -/
theorem sl_RL (hd : DenotesE Kt K r nm e st) {y : D} (move : LeafAt st.S st.OuterP (fun _ => False) y) :
    r.graph.R (r.graph.L (e y).val) = r.graph.F (e y).val := by
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hfy : SymPlGH.Decision.Even.Open.facePerm st.S y = st.S.right (st.S.left y) := move.2.2.1
  rw [← hF, hfy]
  show r.graph.right.getD (r.graph.left.getD (e y) 0) 0 = _
  rw [← hL, ← hR]

/-- **In the final digon the white corner of the hub in `W` reads the items of the tree of the hub**, from the legs
of `S_h` against the state. -/
theorem sl_segR_items (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {c y : D}
    (hb : st.C.faceColour y = true) (ha : Applies r .shadedLeaf (e y).val) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) (hfin : r.graph.slFinal (e y).val = true)
    (hK : readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)))
    (hmem : ∀ it ∈ r.slSegR (e y).val, it ∈ r.allItems) :
    (if r.graph.slSide (e y).val then (r.slParts (e y).val).vx else (r.slParts (e y).val).vy).1.2 ∈ r.rtrees ∧
      r.slSegR (e y).val =
        (if r.graph.slSide (e y).val then (r.slParts (e y).val).vx else (r.slParts (e y).val).vy).1.2.ritems := by
  set d := (e y).val with hddef
  have hS := slShape_of_denotes hd hu hrun ha
  have hk0 := SLCase.Valid.S₀_eq h
  obtain ⟨hSS, -, -, -, hU⟩ := SLCase.Valid.base h
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := id hd
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  set z := SymPlGH.Decision.Even.Open.facePerm st.S y with hz
  have hez : (e z).val = r.graph.F d := hF y
  have hinj : ∀ a b : D, (e a).val = (e b).val → a = b := fun a b h' => e.injective (Fin.ext h')
  -- the hub has degree two
  have hfin' : st.S.left (st.S.left (st.S.right y)) = st.S.right y := by
    unfold DartCode.slFinal at hfin
    have h' : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := of_decide_eq_true hfin
    apply hinj
    show (e (st.S.left (st.S.left (st.S.right y)))).val = (e (st.S.right y)).val
    rw [hL, hL, hR]
    exact h'
  have hz' : z = st.S.left (st.S.right y) := rfl
  have h2 : st.S.left (st.S.left z) = z := by rw [hz', hfin']
  have hbz : st.C.faceColour z = true := by rw [hz, st.C.colourAtFace]; exact hb
  have hH : k.S₀.blH k.pl k.s = z := by
    show k.S₀.S.left⁻¹ (k.S₀.S.right (k.S₀.blU k.pl k.s)) = z
    rw [hSS, hU, hz']
    apply st.S.left.injective
    simp [hfin']
  -- the tree of the hub is not re-rooted
  set i := r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z))) with hidef
  have hT : (if r.graph.slSide d then (r.slParts d).vx else (r.slParts d).vy).1.2 =
      (r.vertexTrees.getD i (0, .equality .nil)).2 ∧ i < r.vertexTrees.length := by
    by_cases hsd : r.graph.slSide d = true
    · have hix : (r.sbParts d).ix = i := by
        show r.vertexTrees.findIdx _ = _
        rw [hidef, hez]
        unfold DartCode.sbE₁
        rw [show r.graph.shore.getD d false = true from hsd, _root_.if_pos rfl]
      have hcl := hS.closedX (by unfold DartCode.slClosedX; rw [hfin]; simp)
      refine ⟨?_, hix ▸ hS.ix_lt⟩
      simp only [hsd, ite_true]
      show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).1.2 = _
      rw [sbRerootAt, _root_.if_pos hcl.1, hix]
    · have hsd' : r.graph.slSide d = false := by simpa using hsd
      have hiy : (r.sbParts d).iy = i := by
        show r.vertexTrees.findIdx _ = _
        rw [hidef, hez]
        unfold DartCode.sbE₂ DartCode.sbE₁
        rw [show r.graph.shore.getD d false = false from hsd', _root_.if_neg (by decide)]
      have hcl := hS.closedY (by unfold DartCode.slClosedY; rw [hfin]; simp)
      refine ⟨?_, hiy ▸ hS.iy_lt⟩
      simp only [hsd', Bool.false_eq_true, ite_false]
      show (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).1.2 = _
      rw [sbRerootAt, _root_.if_pos hcl.1, hiy]
  obtain ⟨hTe, hilt⟩ := hT
  have hmemT : (r.vertexTrees.getD i (0, .equality .nil)).2 ∈ r.rtrees := by
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
    rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem _
  rw [hTe]
  refine ⟨hmemT, ?_⟩
  have hsegI : ∀ w, itemLegs (k.S₀.seg w) = itemLegs (st.seg w) := by
    intro w; rw [hk0]; exact itemLegs_liftSeg st c w
  have hlegs : readingLegs r.program nm (r.slSegR d) = itemLegs (st.seg z) := by
    rw [hK, hH, hsegI]
  obtain ⟨-, hTL, hTw⟩ := treeItems_facts_stage hu hs hd
  have hne : ∀ it ∈ r.treeItems, it.legs r.program nm ≠ [] := fun it hit => by
    simp [RItem.legs, names, (hTw it hit).2]
  refine items_eq_of_readingLegs_pool r.program nm hTL hne _ _ (fun x hx => hrun.itemsOfTrees x (hmem x hx))
    (fun x hx => List.mem_flatMap.mpr ⟨_, hmemT, hx⟩) ?_
  rw [hlegs, sl_corner_tree_legs hd hu hs h2 hbz]

end Hub

end SymPlGH.Paper.Section14Record
