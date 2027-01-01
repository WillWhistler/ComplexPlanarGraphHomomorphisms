module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedAbsent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentAbove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivNewPorts

/-!
# The nodes written after the strings of the trees, at the box of the leaf (Lemma 14.40, (R3); Lemma 14.22)

At the record with the closed tree of the leaf as one tree (`Record.slTreeRec`), a node `q` of the program written
after the strings of the trees (the program handed to the normal forms) occurs in no content of a face: the contents of
the faces other than `W` are old contents, renamed, and the content of `W` is the old content rotated, which refers to
no node of the program, with the cups of the strings of `I` and of the trees of the left side, whose nodes lie before
`q` (`Record.slTreeRec_late_free`). The trees of the record with the tree put into the box, with its fresh crossings,
lie on the program of the strings (`Record.slTreeBoxed_items_low`). So every occurrence of such a node in the diagram
stands in the box (`Record.slTreeBoxed_late_box`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## Nodes of the expressions avoiding a node -/

section Free

variable {T : Record} {q : ℕ} (hB : Backward T.program) (hFR : Cat.FlatReach) (hq : q < T.program.length)
include hB hFR hq

/-- **A rotation by the letters of one item keeps a node that avoids `q`**: the rotated node refers to no node of
the program. -/
theorem slRotItem_vacFree {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm)
    (hext : (slRotItem ops x rf).1.Extends T) (hlt : rf.2.node < rf.1.exprs.length)
    (h : T.VacNodeFree Cat K q rf.2.node ∧ T.VacLegsFree K q rf.2.node) :
    (slRotItem ops x rf).2.node < (slRotItem ops x rf).1.exprs.length ∧
      T.VacNodeFree Cat K q (slRotItem ops x rf).2.node ∧ T.VacLegsFree K q (slRotItem ops x rf).2.node := by
  set r₁ : Record := { rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 } with hr₁
  have hout : slRotItem ops x rf = (r₁.pushExprs (rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
      (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length),
      rotateForm ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1) := rfl
  rw [hout] at hext ⊢
  have hrot := pushExprs_getElem_sl r₁ (rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
      (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length) 4 (by simp [rotateNodes])
  have hnode : (rotateForm ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1).node = r₁.exprs.length + 4 := rfl
  have hl₁ : r₁.exprs.length = rf.1.exprs.length := rfl
  refine ⟨?_, ?_⟩
  · rw [hnode, Record.pushExprs_exprs, List.length_append]; simp [rotateNodes]
  · rw [hnode]
    exact Record.slVacFree_plain' hB hFR hq (exprs_of_ext_sl hext hrot)
      ⟨by show rf.2.node < rf.1.exprs.length + 4; omega, h.1, h.2⟩

/-- **Rotations by the letters of items keep a node that avoids `q`.** -/
theorem slRotItems_vacFree {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    (slRotItems ops xs rf).1.Extends T → rf.2.node < rf.1.exprs.length →
    T.VacNodeFree Cat K q rf.2.node ∧ T.VacLegsFree K q rf.2.node →
    (slRotItems ops xs rf).2.node < (slRotItems ops xs rf).1.exprs.length ∧
      T.VacNodeFree Cat K q (slRotItems ops xs rf).2.node ∧ T.VacLegsFree K q (slRotItems ops xs rf).2.node
  | [], _, _, hlt, h => ⟨hlt, h⟩
  | x :: xs, rf, hext, hlt, h => by
    simp only [slRotItems] at hext ⊢
    have h₁ : (slRotItem ops x rf).1.Extends T := slExt_trans (slRotItems_extends ops xs _) hext
    obtain ⟨hlt', h'⟩ := slRotItem_vacFree hB hFR hq ops x rf h₁ hlt h
    exact slRotItems_vacFree ops xs _ hext hlt' h'

/-- **A nest of cups of nodes that do not reach `q`, on a node that avoids `q`, avoids `q`.** -/
theorem slNestCups_vacFree (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ),
    (∀ j (hj : j < (slNestCups ws ps n c pos).length), T.exprs[n + j]? = some (slNestCups ws ps n c pos)[j]) →
    c < n → T.VacNodeFree Cat K q c ∧ T.VacLegsFree K q c → (∀ p ∈ ps, VacGood T.program q p) → ps ≠ [] →
    T.VacNodeFree Cat K q (n + ps.length - 1) ∧ T.VacLegsFree K q (n + ps.length - 1)
  | [], _, _, _, _, _, _, _, h => absurd rfl h
  | p :: ps, n, c, pos, hT, hc, hC, hG, _ => by
    have h0 := hT 0 (by simp [slNestCups])
    simp only [slNestCups, List.getElem_cons_zero, Nat.add_zero] at h0
    have hn : T.VacNodeFree Cat K q n ∧ T.VacLegsFree K q n :=
      Record.slVacFree_plain' hB hFR hq h0 ⟨hG p List.mem_cons_self, hc, hC⟩
    cases ps with
    | nil => simpa using hn
    | cons p' ps' =>
      have hT' : ∀ j (hj : j < (slNestCups ws (p' :: ps') (n + 1) n (pos + (ws.word p).length)).length),
          T.exprs[n + 1 + j]? = some (slNestCups ws (p' :: ps') (n + 1) n (pos + (ws.word p).length))[j] := by
        intro j hj
        have := hT (j + 1) (by simp only [slNestCups, List.length_cons] at hj ⊢; omega)
        rw [show n + (j + 1) = n + 1 + j by omega] at this
        simpa [slNestCups] using this
      have := slNestCups_vacFree ws (p' :: ps') (n + 1) n (pos + (ws.word p).length) hT' (by omega) hn
        (fun a ha => hG a (List.mem_cons_of_mem _ ha)) (List.cons_ne_nil _ _)
      simp only [List.length_cons] at this ⊢
      rw [show n + (ps'.length + 1 + 1) - 1 = n + 1 + (ps'.length + 1) - 1 by omega]
      exact this

/-- **The cups of the pieces of a string written after the expressions, on a content that avoids `q`, avoid
`q`.** -/
theorem slCupWrite_vacFree (ws : WordProgram) (ps : List ℕ) (pos : ℕ) (x : List ENode × ℕ)
    (hT : ∃ es, T.exprs = (slCupWrite ws ps pos x).1 ++ es) (hc : x.2 < x.1.length)
    (hC : T.VacNodeFree Cat K q x.2 ∧ T.VacLegsFree K q x.2) (hG : ∀ p ∈ ps, VacGood T.program q p) :
    (slCupWrite ws ps pos x).2 < (slCupWrite ws ps pos x).1.length ∧
      T.VacNodeFree Cat K q (slCupWrite ws ps pos x).2 ∧ T.VacLegsFree K q (slCupWrite ws ps pos x).2 := by
  obtain ⟨es, hes⟩ := hT
  unfold slCupWrite at hes ⊢
  by_cases hps : ps = []
  · subst hps; refine ⟨?_, ?_⟩ <;> simp only [ite_true, slNestCups, List.append_nil]
    · exact hc
    · exact hC
  · simp only [hps, ite_false]
    have hlen := length_slNestCups ws ps x.1.length x.2 pos
    have hpl : 0 < ps.length := List.length_pos_of_ne_nil hps
    refine ⟨by rw [List.length_append, hlen]; omega, ?_⟩
    refine slNestCups_vacFree hB hFR hq ws ps x.1.length x.2 pos (fun j hj => ?_) hc hC hG hps
    rw [hes, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

end Free

/-! ## The box of the leaf -/

section Leaf

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The trees of the record with the closed tree of the leaf as one tree lie on the program of the strings.** -/
theorem Record.slTreeRec_belowLL {r : Record} (hI : RunInv K r) (d : ℕ) (R : Record) :
    ∀ t ∈ (r.slTreeRec ops R d).trees, t.NodesBelow (r.sbParts d).sLL.2.length := by
  obtain ⟨⟨mp, hmp⟩, -, ⟨mI, hmI⟩, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  have hprog : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmp, List.length_append]; omega
  have hold : ∀ t ∈ r.trees, t.NodesBelow (r.sbParts d).sLL.2.length := fun t ht =>
    RTree.nodesBelow_le hprog _ (hI.treesBelow t ht)
  have hvx : (r.sbParts d).vx.1.2.NodesBelow (r.sbParts d).sLL.2.length :=
    RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
  have hvy : (r.sbParts d).vy.1.2.NodesBelow (r.sbParts d).sLL.2.length :=
    RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
  have htu : (r.slTu₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact (Record.sl_pre_x hI d).1
    · rw [Record.slTu₀_side_true r d hs]; exact (sl_pre_y₀ hI d).1
  have hsI : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.sbParts d).sLL.2.length := fun p hp => by
    have := (Record.sb_sI_spec hI d).2.2 p hp
    have e := congrArg List.length hmI; simp only [List.length_append] at e; omega
  have hsL : ∀ p, some p ∈ (r.sbParts d).sL.1 → p < (r.sbParts d).sLL.2.length := fun p hp => by
    have := (Record.sb_sL_spec hI d).2.2 p hp
    have e := congrArg List.length hmL; simp only [List.length_append] at e; omega
  have hcross : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
      (∀ p, some p ∈ ns → p < (r.sbParts d).sLL.2.length) →
      ∀ v ∈ sbStretchCross fs keys ns, v.2.NodesBelow (r.sbParts d).sLL.2.length := by
    intro fs
    induction fs with
    | nil => intro _ _ _ v hv; simp [sbStretchCross] at hv
    | cons f fs ih =>
      intro keys ns hns v hv
      rw [sbStretchCross.eq_2] at hv
      split at hv
      · exact ih keys ns hns v hv
      · split at hv
        · rename_i p hp
          rcases List.mem_cons.mp hv with rfl | hv
          · refine ⟨hns p ?_, trivial⟩
            cases ns with
            | nil => simp at hp
            | cons a t => simp at hp; subst hp; exact List.mem_cons_self
          · exact ih keys.tail ns.tail (fun p hp => hns p (List.mem_of_mem_tail hp)) v hv
        · exact ih keys.tail ns.tail (fun p hp => hns p (List.mem_of_mem_tail hp)) v hv
  intro t ht
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · show v.2.NodesBelow _
    change v ∈ (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · unfold Record.sbRrTrees at hv
        rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
          · exact hold v.2 (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
          · exact hvx
        · exact hvy
      · exact htu
    · unfold Record.slMidTrees at hv
      split at hv
      · unfold crossTreeOf at hv
        cases hp : (r.sbParts d).sI.1 with
        | none => rw [hp] at hv; simp at hv
        | some p =>
          rw [hp] at hv
          simp only [List.mem_singleton] at hv
          subst hv; exact ⟨hsI p hp, trivial⟩
      · exact hcross _ _ _ hsL v hv
  · change s ∈ r.slBoxStretches d at hs
    unfold Record.slBoxStretches at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    apply hold
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map.mpr ⟨g, ?_, rfl⟩⟩)
    split at hg
    · exact (List.mem_filter.mp hg).1
    · exact hg

/-- The trees of a record with a tree put into a box: the trees of the record other than the boxed one, emptied
trees, and the fresh crossings. -/
theorem Record.treeBoxed_trees_mem {r : Record} {i : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ} {u : RTree}
    (hu : u ∈ (r.treeBoxed i t kf c).trees) :
    u ∈ r.trees ∨ u = .equality .nil ∨ ∃ j < t.ritems.length,
      u = .crossing (kf j) (tItem t j).node (!Record.sideDual r (tItem t j).key (tItem t j).sideCode) (.equality .nil) := by
  simp only [Record.trees, Record.treeBoxed, List.map_append, List.mem_append, List.mem_map, List.mem_flatMap] at hu
  rcases hu with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨s, hs, g, hg, rfl⟩
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
    · exact .inr (.inl rfl)
  · unfold Record.freshTrees at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact .inr (.inr ⟨j, List.mem_range.mp hj, rfl⟩)
  · exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨g, hg, rfl⟩⟩))

/-- **The crossings and readout leaves of the record with the tree of the leaf put into the box lie on the program
of the strings.** -/
theorem Record.slTreeBoxed_items_low {r : Record} (hI : RunInv K r) (d N : ℕ) (R : Record) :
    ∀ κ p', ((κ, p') ∈ Record.crossingItems (r.slTreeBoxed ops scale R d N) ∨
      ∃ d', (κ, p', d') ∈ Record.readoutItems (r.slTreeBoxed ops scale R d N)) →
      p' < (r.sbParts d).sLL.2.length := by
  have hbel := Record.slTreeRec_belowLL ops hI d R
  have htu : (r.slTu₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact (Record.sl_pre_x hI d).1
    · rw [Record.slTu₀_side_true r d hs]; exact (sl_pre_y₀ hI d).1
  have hb : ∀ u ∈ (r.slTreeBoxed ops scale R d N).trees, u.NodesBelow (r.sbParts d).sLL.2.length := by
    intro u hu
    rcases Record.treeBoxed_trees_mem hu with hu | rfl | ⟨j, hj, rfl⟩
    · exact hbel u hu
    · exact trivial
    · exact ⟨RTree.ritems_node_lt _ htu _ (tItem_mem hj), trivial⟩
  rintro κ p' (h | ⟨d', h⟩)
  · unfold Record.crossingItems at h
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
    exact RTree.crossKN_below u (hb u hu) _ hm
  · unfold Record.readoutItems at h
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
    exact RTree.readKND_below u (hb u hu) _ hm

/-- **No node written after the strings of the trees occurs in a content of the record with the closed tree of the
leaf as one tree** (see the head of the file). -/
theorem Record.slTreeRec_late_free (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFR : Cat.FlatReach) {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d) (hcov : r.Covered Cat K)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hRB : Backward R.program) {q : ℕ}
    (hlo : (r.sbParts d).sLL.2.length ≤ q) (hq : q < R.program.length) :
    ∀ f < (r.slTreeRec ops R d).faces.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.slTreeRec ops R d).program)
      (Record.nodeTagged Cat K (r.slTreeRec ops R d) (Record.faceContent (r.slTreeRec ops R d) f))
      (Cat.flatAddr (r.slTreeRec ops R d).program q) B := by
  set T := r.slTreeRec ops R d with hTdef
  have hTp : T.program = R.program := rfl
  have hTe : T.exprs = (r.slCupExprs ops R d).1 := rfl
  have hTB : Backward T.program := hRB
  have hqT : q < T.program.length := hq
  -- the extensions
  obtain ⟨mS, hmS⟩ := Record.slProgram_extends hI d
  have X₀ : r.Extends (r.slRf₀ d).1 := program_extends' r (r.slProgram d) ⟨mS, hmS⟩
  have X₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  have XR : (r.slRf₂ ops d).1.Extends R := slExt_trans (slBoxR_ext_rf₂ ops scale r d N) hR
  have XT : R.Extends T := by
    obtain ⟨es, hes⟩ := slCupExprs_prefix ops r R d
    exact ⟨⟨[], by rw [hTp, List.append_nil]⟩, ⟨es, by rw [hTe, hes]⟩⟩
  have X₂T : (r.slRf₂ ops d).1.Extends T := slExt_trans XR XT
  have hextR : r.Extends T := slExt_trans X₀ (slExt_trans X₂ X₂T)
  have hRold : ∃ more, T.program = r.program ++ more := hextR.program
  have hgrow : Record.ProgGrow r { r with program := T.program } := ⟨hRold, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r { r with program := T.program } := ⟨hCat, hNew, hK, hI.growInv, hcov, hgrow⟩
  have hon := itemsOn_of_wellTyped hI.typed
  obtain ⟨⟨mp, hmp⟩, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  have hr0 : r.program.length ≤ q := by
    have := congrArg List.length hmp; rw [List.length_append] at this; omega
  -- the old contents
  have old : ∀ c < r.exprs.length, T.VacNodeFree Cat K q c ∧ T.VacLegsFree K q c := by
    intro c hc
    refine ⟨fun x hx => ?_, fun la hla i b hib => ?_⟩
    · have e₁ := nodeTagged_of_plusAt (Cat := Cat) (K := K) hx
      rw [nodeTagged_extend hCat hK hI hcov hextR hc] at e₁
      rw [← e₁]
      exact vacLeavesFree_rename E hr0 hqT _
    · rw [exprLegs_extend hK hextR hI.backward hI.exprsBelow hon c hc] at hla
      have hin := Record.exprLegs_inProgram K r hI.typed c la hla _ hib
      exact slGood_lt hTB hqT (by simp only [Item.InProgram] at hin; omega)
  -- the content of `W`
  have hW0 : (r.slRf₀ d).2.node < r.exprs.length := by
    rw [show (r.slRf₀ d).2.node = (r.slW d).2.2 from Record.slFormOf_node r _]
    obtain ⟨its, hl, -⟩ := hI.contentItems _ hWE.W_mem
    exact Record.exprLegs_lt hl
  have X₁T : (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d)).1.Extends T :=
    slExt_trans (slRotItems_extends ops _ _) X₂T
  obtain ⟨hlt₁, hf₁⟩ := slRotItems_vacFree hTB hFR hqT ops _ (r.slRf₀ d) X₁T hW0 (old _ hW0)
  obtain ⟨hlt₂, hf₂⟩ := slRotItems_vacFree hTB hFR hqT ops ((r.slA d).map r.slItemFlag) _ X₂T hlt₁ hf₁
  have hc₂ : (r.slRf₂ ops d).2.node < R.exprs.length := lt_of_lt_of_le hlt₂ XR.length_le
  have hpieces : ∀ p ∈ r.sbIPieces d ++ r.sbLeftPieces d, VacGood T.program q p := fun p hp => by
    have := slPieces_lt hI d p hp
    have e := congrArg List.length hmL; rw [List.length_append] at e
    exact slGood_lt hTB hqT (by omega)
  obtain ⟨hcI, hfI⟩ := slCupWrite_vacFree hTB hFR hqT R.program (r.sbIPieces d) (r.slPosI R d)
    (R.exprs, (r.slRf₂ ops d).2.node) ⟨_, rfl⟩ hc₂ hf₂ (fun p hp => hpieces p (List.mem_append_left _ hp))
  obtain ⟨-, hWc⟩ := slCupWrite_vacFree hTB hFR hqT R.program (r.sbLeftPieces d) (r.slPosL R d) _
    ⟨[], by rw [List.append_nil]; rfl⟩ hcI hfI (fun p hp => hpieces p (List.mem_append_right _ hp))
  -- the faces
  have hfree : ∀ f < T.faces.length, T.VacNodeFree Cat K q (Record.faceContent T f) := by
    intro f hf
    have hfl : f < r.faces.length := by
      have : T.faces.length = r.faces.length := slPreBox_faces_length ops r R d
      omega
    by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
    · have e : Record.faceContent T f = (r.slCupExprs ops R d).2 := by
        subst hfW
        show ((r.slPreBox ops R d).faces.getD _ ([], [], 0)).2.2 = _
        rw [slPreBox_getD_W ops r R d hWE.W_lt]
      rw [e]; exact hWc.1
    · have e : Record.faceContent T f = Record.faceContent r f := by
        show ((r.slPreBox ops R d).faces.getD f ([], [], 0)).2.2 = _
        rw [slPreBox_getD_O ops r R d hfW]
        exact Record.slRrE_faceContent f
      rw [e]
      have hc : Record.faceContent r f < r.exprs.length := by
        obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hfl)
        have : Record.faceContent r f = r.faces[f].2.2 := by
          unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hfl]
        rw [this]; exact Record.exprLegs_lt hl
      exact (old _ hc).1
  intro f hf B hO
  have hv := (hfree f hf).tagged hqT
  obtain ⟨e, he, -, bp, hbp, -, hkd⟩ := hO
  rw [hv e he bp hbp] at hkd
  simp at hkd

/-- **Every occurrence in the diagram of a node written after the strings of the trees stands in the box of the
leaf** (see the head of the file). -/
theorem Record.slTreeBoxed_late_box (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat) {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hcov : r.Covered Cat K) (hR : (r.slBoxR ops scale d N).1.Extends R) (hRB : Backward R.program) {q : ℕ}
    (hlo : (r.sbParts d).sLL.2.length ≤ q) (hq : q < R.program.length) :
    (∀ f < (r.slTreeRec ops R d).faces.length, ∀ B, ¬ OccAt (Cat.plusProgram (r.slTreeRec ops R d).program)
      (Record.nodeTagged Cat K (r.slTreeRec ops R d) (Record.faceContent (r.slTreeRec ops R d) f))
      (Cat.flatAddr (r.slTreeRec ops R d).program q) B) ∧
    ∀ κ p', ((κ, p') ∈ Record.crossingItems (r.slTreeBoxed ops scale R d N) ∨
      ∃ d', (κ, p', d') ∈ Record.readoutItems (r.slTreeBoxed ops scale R d N)) → ∀ b,
      portOccs (Cat.plusProgram (r.slTreeRec ops R d).program) (Cat.flatAddr (r.slTreeRec ops R d).program q)
        (Cat.flatAddr (r.slTreeRec ops R d).program p', b) = [] := by
  refine ⟨Record.slTreeRec_late_free ops scale hCat hNew hK hFR hI hWE hcov hR hRB hlo hq, fun κ p' hp b => ?_⟩
  have := Record.slTreeBoxed_items_low ops scale hI d N R κ p' hp
  exact portOccs_node_later (Cat := Cat) hF hRB hq (by omega) b

/-- **A node written after the strings of the trees has all its occurrences in the box of the leaf.** -/
theorem Record.slTreeBoxed_late_blocks (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat) {r R : Record} {d N : ℕ} {π : TPt → TPt}
    (H : Record.TreeBox Cat K (r.slTreeRec ops R d) (r.slTreeBoxed ops scale R d N) (r.slTu₀ d)
      (r.slBoxKf ops R d) π)
    (hI : RunInv K r) (hWE : SLWEnds r d) (hcov : r.Covered Cat K) (hR : (r.slBoxR ops scale d N).1.Extends R)
    (hRB : Backward R.program) {q : ℕ} (hlo : (r.sbParts d).sLL.2.length ≤ q) (hq : q < R.program.length) :
    ∀ B, Record.WBlockAt Cat K (r.slTreeBoxed ops scale R d N) q B →
      ∃ B₀, B = .content (r.slTreeRec ops R d).faces.length B₀ := by
  obtain ⟨h₁, h₂⟩ := Record.slTreeBoxed_late_box ops scale hCat hNew hK hFR hF hI hWE hcov hR hRB hlo hq
  exact H.blocks_in_box h₁ h₂

end Leaf

end SymPlGH.Paper.Section14Record
