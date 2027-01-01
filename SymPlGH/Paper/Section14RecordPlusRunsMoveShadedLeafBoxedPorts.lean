module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReach
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePay
public import SymPlGH.Paper.Section14RecordMoveShadedCupsHyps

/-!
# The runs of the shaded doubled leaf: the ports of the cups of `W` (Lemma 14.40)

The cups of `W` are placed on the pieces of the strings of `I` and of the trees of the left side
(`Record.sbIPieces`, `Record.sbLeftPieces`). A piece is a node of the contour of a tree, or the dual of one written
after it (`pushAllPieces_src`, `leftPieces_src`), and the node of the string of a list reaches every node of the list
(`pushAll_reach_items`), so the far side of the crossing of a tree of the left side reaches its contour
(`sbStretchFar_reach`). The box face reads `C_r`: for the leaf at `y` the items of the trees of the left side and the
far side of `2b`, for the leaf at `x` the near sides of `I` (with the items of its trees of the right side) and the
far sides of the crossings of the trees of the left side. So a leaf of the program below a port of the cups lies
below the node of an item of the record after the box (`Record.slCup_ports`): the expressions of the cups can be
dropped.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Pieces of strings -/

theorem getD_of_prefix_ex {ws ws' : WordProgram} (h : ∃ more, ws' = ws ++ more) {p : ℕ} (hp : p < ws.length) :
    ws'.getD p .empty = ws.getD p .empty := by
  obtain ⟨m, rfl⟩ := h; exact List.getD_append _ _ _ _ hp

/-- **A piece of a string is a node of the list, or the dual of one written on the program.** -/
theorem pushAllPieces_src (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∀ p ∈ pushAllPieces ws l,
    ∃ x ∈ l, p = x.1 ∨ (p < (pushAll ws l).2.length ∧ (pushAll ws l).2.getD p .empty = .dual x.1)
  | [], p, hp => by simp [pushAllPieces] at hp
  | x :: xs, p, hp => by
    rw [pushAllPieces_cons] at hp
    obtain ⟨b, hb⟩ := pushNodeS_prefix (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
    have hpre : ∃ more, (pushAll ws (x :: xs)).2 = (pushAll ws xs).2 ++ more := ⟨b, by simp only [pushAll]; exact hb⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨x, List.mem_cons_self, ?_⟩
      cases hx : x.2
      · left; simp
      · right
        simp only [hx, ite_true, pushAll]
        cases hacc : (pushAll ws xs).1 <;> simp [pushNodeS, hx]
    · obtain ⟨y, hy, h⟩ := pushAllPieces_src ws xs p hp
      refine ⟨y, List.mem_cons_of_mem _ hy, ?_⟩
      rcases h with h | ⟨hlt, hget⟩
      · exact .inl h
      · right
        obtain ⟨m, hm⟩ := hpre
        refine ⟨by rw [hm, List.length_append]; omega, ?_⟩
        rw [getD_of_prefix_ex ⟨m, hm⟩ hlt, hget]

/-- **A piece of the strings of the trees of the left side is a node of the contour of one of them, or the dual of
one written on the program.** -/
theorem leftPieces_src : ∀ (ws : WordProgram) (fs : List (Bool × RTree)), ∀ p ∈ leftPieces ws fs,
    ∃ f ∈ fs, f.1 = false ∧ ∃ x ∈ f.2.contour,
      p = x.1 ∨ (p < (leftNodes ws fs).2.length ∧ (leftNodes ws fs).2.getD p .empty = .dual x.1)
  | ws, [], p, hp => by simp [leftPieces] at hp
  | ws, f :: fs, p, hp => by
    by_cases h : f.1 = true
    · simp only [leftPieces, h, ite_true] at hp
      obtain ⟨g, hg, hg1, x, hx, hpx⟩ := leftPieces_src ws fs p hp
      refine ⟨g, List.mem_cons_of_mem _ hg, hg1, x, hx, ?_⟩
      simp only [leftNodes, h, ite_true]; exact hpx
    · have hf : f.1 = false := by simpa using h
      simp only [leftPieces, hf, Bool.false_eq_true, ite_false] at hp
      have hLN : (leftNodes ws (f :: fs)).2 = (leftNodes (pushAll ws f.2.contour).2 fs).2 := by
        simp only [leftNodes, hf, Bool.false_eq_true, ite_false]; rfl
      rw [hLN]
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨x, hx, hpx⟩ := pushAllPieces_src ws f.2.contour p hp
        refine ⟨f, List.mem_cons_self, hf, x, hx, ?_⟩
        rcases hpx with hpx | ⟨hlt, hget⟩
        · exact .inl hpx
        · right
          obtain ⟨m, hm⟩ := leftNodes_prefix (pushAll ws f.2.contour).2 fs
          refine ⟨by rw [hm, List.length_append]; omega, ?_⟩
          rw [getD_of_prefix_ex ⟨m, hm⟩ hlt, hget]
      · obtain ⟨g, hg, hg1, x, hx, hpx⟩ := leftPieces_src (pushAll ws f.2.contour).2 fs p hp
        exact ⟨g, List.mem_cons_of_mem _ hg, hg1, x, hx, hpx⟩

theorem slNestCups_ports (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ), ∀ e ∈ slNestCups ws ps n c pos,
    ∀ p ∈ e.portRoots, p ∈ ps
  | [], _, _, _, e, he, _, _ => by simp [slNestCups] at he
  | q :: ps, n, c, pos, e, he, p, hp => by
    simp only [slNestCups, List.mem_cons] at he
    rcases he with rfl | he
    · simp [ENode.portRoots] at hp; simp [hp]
    · exact List.mem_cons_of_mem _ (slNestCups_ports ws ps (n + 1) n _ e he p hp)

/-- **The items of a tree of the right side of a stretch are read in the stretch with the near sides.** -/
theorem sbStretchNear_right : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
    ∀ f ∈ fs, f.1 = true → ∀ it ∈ f.2.ritems, it ∈ sbStretchNear fs keys ns
  | [], _, _, f, hf, _, _, _ => by simp at hf
  | g :: gs, keys, ns, f, hf, h1, it, hit => by
    rw [sbStretchNear.eq_2]
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [h1, ↓reduceIte]; exact List.mem_append_left _ hit
    · split
      · exact List.mem_append_right _ (sbStretchNear_right gs keys ns f hf h1 it hit)
      · split
        · exact List.mem_cons_of_mem _ (sbStretchNear_right gs keys.tail ns.tail f hf h1 it hit)
        · exact sbStretchNear_right gs keys.tail ns.tail f hf h1 it hit

/-- **The far side of the crossing of a tree of the left side reaches its contour.** -/
theorem sbStretchFar_reach : ∀ (fs : List (Bool × RTree)) (ws : WordProgram) (keys : List ℕ), Backward ws →
    (∀ f ∈ fs, f.2.NodesBelow ws.length) → ∀ f ∈ fs, f.1 = false → ∀ x ∈ f.2.contour,
      ∃ it ∈ sbStretchFar fs keys (leftNodes ws fs).1, ProgReach (leftNodes ws fs).2 it.node x.1
  | [], _, _, _, _, f, hf, _, _, _ => by simp at hf
  | g :: gs, ws, keys, hB, hbel, f, hf, h1, x, hx => by
    by_cases hg : g.1 = true
    · have hfg : f ∈ gs := by
        rcases List.mem_cons.mp hf with rfl | hf
        · rw [h1] at hg; cases hg
        · exact hf
      obtain ⟨it, hit, hr⟩ := sbStretchFar_reach gs ws keys hB (fun f hf => hbel f (List.mem_cons_of_mem _ hf))
        f hfg h1 x hx
      refine ⟨it, ?_, ?_⟩
      · rw [sbStretchFar.eq_2]; simp only [leftNodes, hg, ↓reduceIte]; exact hit
      · simp only [leftNodes, hg, ↓reduceIte]; exact hr
    · have hg' : g.1 = false := by simpa using hg
      have hcb : ∀ y ∈ g.2.contour, y.1 < ws.length :=
        RTree.contour_below g.2 (hbel g List.mem_cons_self)
      obtain ⟨⟨m, hm⟩, hBW, hacc, -, -⟩ := pushAll_spec hB g.2.contour hcb
      have hbel' : ∀ f ∈ gs, f.2.NodesBelow (pushAll ws g.2.contour).2.length := fun f hf =>
        RTree.nodesBelow_le (by rw [hm, List.length_append]; omega) _ (hbel f (List.mem_cons_of_mem _ hf))
      have hLN1 : (leftNodes ws (g :: gs)).1 =
          (pushAll ws g.2.contour).1 :: (leftNodes (pushAll ws g.2.contour).2 gs).1 := by
        simp only [leftNodes, hg', Bool.false_eq_true, ↓reduceIte]; rfl
      have hLN2 : (leftNodes ws (g :: gs)).2 = (leftNodes (pushAll ws g.2.contour).2 gs).2 := by
        simp only [leftNodes, hg', Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hLN1, hLN2, sbStretchFar.eq_2]
      simp only [hg', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      rcases List.mem_cons.mp hf with rfl | hfg
      · cases hP : (pushAll ws f.2.contour).1 with
        | none =>
          have := pushAll_none_iff ws _ hP
          rw [this] at hx; simp at hx
        | some P =>
          refine ⟨⟨keys.headD 0, some true, P⟩, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          obtain ⟨mm, hmm⟩ := leftNodes_prefix (pushAll ws f.2.contour).2 gs
          rw [hmm]
          exact (progReach_append hBW mm (hacc P hP)).mpr (pushAll_reach_items hB _ hcb P hP x hx)
      · obtain ⟨it, hit, hr⟩ := sbStretchFar_reach gs (pushAll ws g.2.contour).2 keys.tail hBW hbel' f hfg h1 x hx
        refine ⟨it, ?_, hr⟩
        cases (pushAll ws g.2.contour).1 with
        | none => exact hit
        | some P => exact List.mem_append_left _ hit

/-! ## The ports of the cups of `W` -/

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- The program of the record after the move extends the program after the strings of the trees of the left side. -/
theorem sL_prog_out (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d : ℕ} (hI : RunInv K r)
    (hop : shadedLeafOpAt ops test scale r d = some r') : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more := by
  obtain ⟨-, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨⟨m₃, hm₃⟩, -⟩ := Record.slRf₂_extends_out ops test scale hop
  have hP : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
    show (r.slParts d).ny.2.1.1 = _
    rw [eb]; show (r.slParts d).nx.2.1.1 ++ b = _; rw [ea]
    show (r.sbParts d).sLL.2 ++ a ++ b = _; rw [List.append_assoc]
  exact ⟨mL ++ (a ++ b) ++ m₂ ++ m₃, by rw [hm₃, hm₂, hP, hmL]; simp⟩

/-- **A leaf of the program below a port of the cups of `W` lies below the node of an item of the record after the
box** (see the head of the file). -/
theorem slCup_ports (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ} (hI : RunInv K r)
    (hop : shadedLeafOpAt ops test scale r d = some r') :
    ∀ es, (r.slCupExprs ops r' d).1 = r'.exprs ++ es → ∀ e ∈ es, ∀ p ∈ e.portRoots, ∀ q,
      ProgReach r'.program p q → (∃ c o, r'.program.getD q .empty = .letter c o) →
      ∃ x ∈ Record.itemNodes (r.slBoxRec ops scale r' d N), ProgReach r'.program x q := by
  intro es hes e he p hp q hpq hq
  obtain ⟨mL, hmL⟩ := sL_prog_out ops scale test hI hop
  obtain ⟨⟨mI, hmI⟩, hBI, hPI⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, hm₂⟩, hBL, hPL⟩ := Record.sb_sL_spec hI d
  have hRI : ∃ more, r'.program = (r.sbParts d).sI.2 ++ more := ⟨m₂ ++ mL, by rw [hmL, hm₂, List.append_assoc]⟩
  -- the items that the box face reads
  have hbox : ∀ it ∈ (if r.graph.slSide d then r.sbLeftItems d ++ r.sbSide2b d true else r.slNearI d ++ r.slFarL d),
      it.node ∈ Record.itemNodes (r.slBoxRec ops scale r' d N) := by
    intro it hit
    have hr : r.slRl d it ∈ Record.faceReading
        ((r.slBoxRec ops scale r' d N).faces.getD r.faces.length ([], [], 0)) := by
      rw [slBoxRec_reading_box]
      exact List.mem_append_left _ (List.mem_map_of_mem hit)
    have hm := mem_allItems_of_faceReading hr
    have : (r.slRl d it).node ∈ Record.itemNodes (r.slBoxRec ops scale r' d N) := by
      unfold Record.itemNodes
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
    rwa [slRl, relabel_node] at this
  have hdualQ : ∀ {a b : ℕ}, r'.program.getD a .empty = .dual b → ProgReach r'.program a q →
      ProgReach r'.program b q := fun {a b} hab h => h.dual_inv hab (by
        rintro rfl; obtain ⟨c, o, hc⟩ := hq; rw [hc] at hab; cases hab)
  -- a node of the contour of a tree of the left side of `J I`
  have hleft : ∀ f ∈ r.sbJI d, f.1 = false → ∀ x ∈ f.2.contour, ProgReach r'.program x.1 q →
      ∃ y ∈ Record.itemNodes (r.slBoxRec ops scale r' d N), ProgReach r'.program y q := by
    intro f hf hf1 x hx hxq
    cases hs : r.graph.slSide d
    · have hbel : ∀ g ∈ r.sbJI d, g.2.NodesBelow (r.sbParts d).sI.2.length := fun g hg =>
        RTree.nodesBelow_le (by rw [hmI, List.length_append]; omega) _ (Record.sb_JI_fine hI d g hg).1
      obtain ⟨it, hit, hr⟩ := sbStretchFar_reach (r.sbJI d) (r.sbParts d).sI.2 (r.sbLeftKeys d) hBI hbel f hf hf1 x hx
      refine ⟨it.node, ?_, ?_⟩
      · apply hbox; simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ hit
      · have hlt : it.node < (r.sbParts d).sL.2.length := hPL _ (sbStretchFar_mem_ex _ _ _ it hit)
        refine ProgReach.trans ?_ hxq
        rw [hmL]; exact (progReach_append hBL mL hlt).mpr hr
    · have hmem : x.1 ∈ f.2.ritems.map (·.node) := by
        rw [RTree.ritems_node_contour]; exact List.mem_map_of_mem hx
      obtain ⟨it, hit, hitn⟩ := List.mem_map.mp hmem
      refine ⟨it.node, ?_, by rw [hitn]; exact hxq⟩
      apply hbox; simp only [hs, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp [hf1]⟩, hit⟩)
  -- the cups split into those of `I` and those of the trees of the left side
  have hsplit : es = slNestCups r'.program (r.sbIPieces d) r'.exprs.length (r.slRf₂ ops d).2.node (r.slPosI r' d) ++
      slNestCups r'.program (r.sbLeftPieces d)
        (r'.exprs ++ slNestCups r'.program (r.sbIPieces d) r'.exprs.length (r.slRf₂ ops d).2.node
          (r.slPosI r' d)).length
        (slCupWrite r'.program (r.sbIPieces d) (r.slPosI r' d) (r'.exprs, (r.slRf₂ ops d).2.node)).2
        (r.slPosL r' d) := by
    have e : (r.slCupExprs ops r' d).1 = r'.exprs ++ (slNestCups r'.program (r.sbIPieces d) r'.exprs.length
        (r.slRf₂ ops d).2.node (r.slPosI r' d) ++ slNestCups r'.program (r.sbLeftPieces d)
        (r'.exprs ++ slNestCups r'.program (r.sbIPieces d) r'.exprs.length (r.slRf₂ ops d).2.node
          (r.slPosI r' d)).length
        (slCupWrite r'.program (r.sbIPieces d) (r.slPosI r' d) (r'.exprs, (r.slRf₂ ops d).2.node)).2
        (r.slPosL r' d)) := by
      simp only [slCupExprs, slCupWrite, List.append_assoc]
    rw [e] at hes
    exact (List.append_cancel_left hes).symm
  rw [hsplit] at he
  rcases List.mem_append.mp he with he | he
  · -- a piece of the string of `I`
    have hpI := slNestCups_ports _ _ _ _ _ e he p hp
    have hlb : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
    obtain ⟨x, hx, hpx⟩ := pushAllPieces_src r.program _ p hpI
    have hxq : ProgReach r'.program x.1 q := by
      rcases hpx with rfl | ⟨hlt, hget⟩
      · exact hpq
      · exact hdualQ (by rw [getD_of_prefix_ex hRI hlt]; exact hget) hpq
    cases hs : r.graph.slSide d
    · obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.mp hx
      cases hf1 : f.1
      · exact hleft f (List.mem_append_right _ hf) hf1 x hxf hxq
      · have hmem : x.1 ∈ f.2.ritems.map (·.node) := by
          rw [RTree.ritems_node_contour]; exact List.mem_map_of_mem hxf
        obtain ⟨it, hit, hitn⟩ := List.mem_map.mp hmem
        refine ⟨it.node, ?_, by rw [hitn]; exact hxq⟩
        apply hbox; simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_left _ (sbStretchNear_right _ _ _ f hf hf1 it hit)
    · cases hsI : (r.sbParts d).sI.1 with
      | none =>
        have := pushAll_none_iff r.program (stretchContour (r.sbParts d).I) hsI
        rw [this] at hx; simp at hx
      | some P =>
        have hreach : ProgReach (r.sbParts d).sI.2 P x.1 := pushAll_reach_items hI.backward _ hlb P hsI x hx
        obtain ⟨m, hm⟩ := hRI
        have hP' : ProgReach r'.program P x.1 := by
          rw [hm]; exact (progReach_append hBI m (hPI P hsI)).mpr hreach
        refine ⟨P, ?_, ProgReach.trans hP' hxq⟩
        have := hbox ⟨2 * r.sbKeyBound, some true, P⟩ (by
          simp only [hs, ↓reduceIte]
          exact List.mem_append_right _ (by unfold Record.sbSide2b; rw [hsI]; simp))
        exact this
  · -- a piece of the string of a tree of the left side
    have hpL := slNestCups_ports _ _ _ _ _ e he p hp
    obtain ⟨f, hf, hf1, x, hx, hpx⟩ := leftPieces_src _ _ p hpL
    have hxq : ProgReach r'.program x.1 q := by
      rcases hpx with rfl | ⟨hlt, hget⟩
      · exact hpq
      · refine hdualQ ?_ hpq
        rw [getD_of_prefix_ex ⟨mL, hmL⟩ hlt]; exact hget
    exact hleft f hf hf1 x hx hxq

/-- **The expressions of the cups dropped keep the runs of the diagram**, at a record of the run: from the record
after the box with the cups (`Record.slRenoded`) to the record after the box. -/
theorem slRenoded_drop_run {Pd : PlusData} {Cat : PlusCatalogue Pd} (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hI : RunInv K r) (hWE : SLWEnds r d) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) (hI' : RunInv K r')
    (hcov' : Record.Covered Cat K r') :
    Record.RunLink Cat K (r.slRenoded ops scale r' d N) (r.slBoxRec ops scale r' d N) :=
  slRenoded_drop_link ops scale r r' d N hCat hK htr hI'.backward hI'.typed hI'.exprsBelow hI'.exprBackward hcov'
    (slBoxRec_contents ops scale test hI hWE hop hN) (fun es hes => slCup_ports ops scale test hI hop es hes)

end Record

end SymPlGH.Paper.Section14Record
