module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafStage
public import SymPlGH.Paper.Section14RecordNodesNormPath
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareBox

/-!
# The normal forms of the closed trees of the shaded doubled leaf write every node for consecutive items
(Lemma 14.39 (b))

A closed tree of the shaded doubled leaf, the tree of an end of the bigon with its graft, is reached from trees of the
record before the box (`Record.slPreBox`) joined by equality tensors: the graft at `P_x` is the crossing of the stretch
`I` attached over the trees of the left side, the graft at `Q_y` the crossings of the trees of the left side attached,
one inside the next, over the trees of the right side (`Record.slX_reach`, `Record.slY_reach`). Its normal form is
reached by operations of Table 20 (`RTree.norm_tableSteps`), and the record after the move holds the normal form, as
the tree of the box (`Record.slRetire_detached`). So every concatenation and every dual that the normal form of a
closed tree writes reads nodes consecutive in a round of an intermediate diagram on the way from the record before the
box to the record after the move (`Record.slX_nodes`, `Record.slY_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem RForest.ofListS_eq_ofTrees : ∀ ts : List RTree, RForest.ofListS ts = RForest.ofTrees ts
  | [] => rfl
  | t :: ts => by simp only [RForest.ofListS, RForest.ofTrees, RForest.ofListS_eq_ofTrees ts]

/-! ## Trees of the diagram -/

section Reach

variable {W : WordProgram} {N : ℕ} {s : Record}

/-- **Trees of the record joined by an equality tensor** are a tree of the diagram. -/
theorem Record.DiagramTree.ofTrees {ts : List RTree} (h : ∀ v ∈ ts, v ∈ s.rtrees) :
    s.DiagramTree (.equality (RForest.ofTrees ts)) :=
  .join ts fun v hv => .tree (h v hv)

/-- **A crossing over an equality tensor without legs, attached over a tree**: the tree becomes the branch below the
crossing. -/
theorem rtg_attach (k p : ℕ) (inv : Bool) {t g : RTree}
    (h : Relation.ReflTransGen (RTree.TableStep W N) t g) :
    Relation.ReflTransGen (RTree.TableStep W N)
      (.equality (RForest.ofTrees [.crossing k p inv (.equality .nil), t])) (.crossing k p inv g) := by
  have h₁ := rtg_leg (ws := W) (N := N) [.crossing k p inv (.equality .nil)] [] h
  have h₂ := RTree.TableStep.nest (ws := W) (N := N) [] [] k p inv g
  have h₃ := RTree.TableStep.collapse (ws := W) (N := N) (.crossing k p inv g)
  simp only [List.cons_append, List.nil_append] at h₁ h₂
  exact (h₁.tail h₂).tail h₃

/-- **The graft at `Q_y` is reached from trees of the diagram**: the trees of the right side and the crossings of the
trees of the left side over equality tensors without legs, joined by equality tensors. -/
theorem ygR_reach : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ f ∈ fs, f.1 = true → f.2 ∈ s.rtrees) → (∀ x ∈ sbStretchCross fs keys nodes, x.2 ∈ s.rtrees) →
    ∃ t, s.DiagramTree t ∧ Relation.ReflTransGen (RTree.TableStep W N) t (ygR fs keys nodes)
  | [], _, _, _, _ => ⟨.equality .nil, .join [] (by simp), by simp only [ygR]; exact .refl⟩
  | f :: fs, keys, nodes, hR, hC => by
    have hR' : ∀ g ∈ fs, g.1 = true → g.2 ∈ s.rtrees := fun g hg => hR g (List.mem_cons_of_mem _ hg)
    rcases hf : f.1 with _ | _
    · rcases hn : nodes.headD none with _ | p
      · have hC' : ∀ x ∈ sbStretchCross fs keys.tail nodes.tail, x.2 ∈ s.rtrees := by
          intro x hx; apply hC; simp only [sbStretchCross, hf, hn]; exact hx
        obtain ⟨t, ht, hr⟩ := ygR_reach fs keys.tail nodes.tail hR' hC'
        exact ⟨t, ht, by simp only [ygR, hf, hn]; exact hr⟩
      · have hC' : ∀ x ∈ sbStretchCross fs keys.tail nodes.tail, x.2 ∈ s.rtrees := by
          intro x hx; apply hC; simp only [sbStretchCross, hf, hn]; exact List.mem_cons_of_mem _ hx
        have hc : RTree.crossing (keys.headD 0) p true (.equality .nil) ∈ s.rtrees := by
          have := hC (0, .crossing (keys.headD 0) p true (.equality .nil)) (by
            simp only [sbStretchCross, hf, hn]; exact List.mem_cons_self)
          exact this
        obtain ⟨t, ht, hr⟩ := ygR_reach fs keys.tail nodes.tail hR' hC'
        refine ⟨.equality (RForest.ofTrees [.crossing (keys.headD 0) p true (.equality .nil), t]),
          .join _ fun v hv => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact .tree hc
          · exact ht
        · simp only [ygR, hf, hn]
          exact rtg_attach _ _ _ hr
    · have hC' : ∀ x ∈ sbStretchCross fs keys nodes, x.2 ∈ s.rtrees := by
        intro x hx; apply hC; simp only [sbStretchCross, hf]; exact hx
      obtain ⟨t, ht, hr⟩ := ygR_reach fs keys nodes hR' hC'
      refine ⟨.equality (RForest.ofTrees [f.2, t]), .join _ fun v hv => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact .tree (hR f List.mem_cons_self hf)
        · exact ht
      · simp only [ygR, hf, ite_true]
        have := rtg_leg (ws := W) (N := N) [f.2] [] hr
        simpa only [List.cons_append, List.nil_append, RForest.ofTrees] using this

end Reach

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ} (R : Record)

theorem slPreBox_rtrees_vertex {v : ℕ × RTree} (hv : v ∈ r.sbRrTrees d ++ r.sbNewCross d) :
    v.2 ∈ (r.slPreBox ops R d).rtrees :=
  List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (by rw [slPreBox_vertexTrees]; exact hv))

theorem slPreBox_rtrees_stretch {t : RTree} (ht : t ∈ r.stretches.flatMap fun s => s.2.map Prod.snd) :
    t ∈ (r.slPreBox ops R d).rtrees :=
  List.mem_append_right _ (by rw [slPreBox_stretches]; exact ht)

theorem slPreBox_rtrees_JI {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) :
    f.2 ∈ (r.slPreBox ops R d).rtrees := by
  refine slPreBox_rtrees_stretch ops R ?_
  rcases List.mem_append.mp hf with hf | hf
  · exact mem_stretches_lookup_sb r _ f hf
  · exact mem_stretches_lookup_sb r _ f hf

theorem slPreBox_rtrees_vx (h : SLShape r d) : (r.sbParts d).vx.1.2 ∈ (r.slPreBox ops R d).rtrees := by
  refine slPreBox_rtrees_vertex ops R (List.mem_append_left _ ?_)
  unfold Record.sbRrTrees
  refine List.mem_iff_getElem.mpr ⟨(r.sbParts d).ix, by simp [h.ix_lt], ?_⟩
  simp [Ne.symm h.ix_ne]

theorem slPreBox_rtrees_vy (h : SLShape r d) : (r.sbParts d).vy.1.2 ∈ (r.slPreBox ops R d).rtrees := by
  refine slPreBox_rtrees_vertex ops R (List.mem_append_left _ ?_)
  unfold Record.sbRrTrees
  refine List.mem_iff_getElem.mpr ⟨(r.sbParts d).iy, by simp [h.iy_lt], ?_⟩
  simp

variable {W : WordProgram} {N : ℕ}

/-- **The closed tree at `x` is reached from trees of the record before the box**: the tree of `x`, the crossing of
the stretch `I` and the trees of the left side joined by an equality tensor, the crossing attached over the trees of
the left side. -/
theorem slX_reach (h : SLShape r d) : ∃ t, (r.slPreBox ops R d).DiagramTree t ∧
    Relation.ReflTransGen (RTree.TableStep W N) t (closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg) := by
  have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) :=
    rfl
  set ls := (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map Prod.snd with hls
  have hL : (r.slPreBox ops R d).DiagramTree (.equality (RForest.ofTrees ls)) := by
    refine DiagramTree.ofTrees fun v hv => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
    exact slPreBox_rtrees_JI ops R (List.mem_filter.mp hf).1
  have hX := slPreBox_rtrees_vx ops R h
  rw [hxg]
  cases hp : (r.sbParts d).sI.1 with
  | none =>
    refine ⟨.equality (RForest.ofTrees [(r.sbParts d).vx.1.2, .equality (RForest.ofTrees ls)]),
      .join _ fun v hv => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact .tree hX
      · exact hL
    · simp only [xgR, closedWith, RForest.ofListS_eq_ofTrees, hls, RForest.ofTrees]
      exact .refl
  | some p =>
    have hc : RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil) ∈ (r.slPreBox ops R d).rtrees := by
      refine slPreBox_rtrees_vertex ops R (v := (0, .crossing (2 * r.sbKeyBound) p true (.equality .nil)))
        (List.mem_append_right _ ?_)
      unfold Record.sbNewCross
      rw [hp]
      exact List.mem_append_left _ List.mem_cons_self
    refine ⟨.equality (RForest.ofTrees [(r.sbParts d).vx.1.2, .equality (RForest.ofTrees
      [.crossing (2 * r.sbKeyBound) p true (.equality .nil), .equality (RForest.ofTrees ls)])]),
      .join _ fun v hv => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact .tree hX
      · refine .join _ fun v hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact .tree hc
        · exact hL
    · have := rtg_leg (ws := W) (N := N) [(r.sbParts d).vx.1.2] []
        (rtg_attach (W := W) (N := N) (2 * r.sbKeyBound) p true
          (Relation.ReflTransGen.refl (r := RTree.TableStep W N) (a := .equality (RForest.ofTrees ls))))
      simp only [List.cons_append, List.nil_append] at this
      simpa only [xgR, closedWith, RForest.ofListS_eq_ofTrees, hls, RForest.ofTrees] using this

/-- **The closed tree at `y` is reached from trees of the record before the box**: the tree of `y` with the graft
at `Q_y` (`ygR_reach`). -/
theorem slY_reach (h : SLShape r d) : ∃ t, (r.slPreBox ops R d).DiagramTree t ∧
    Relation.ReflTransGen (RTree.TableStep W N) t (closedWith (r.sbParts d).vy.1.2 (r.sbParts d).yg) := by
  have hyg : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d) (r.sbParts d).sL.1 := rfl
  obtain ⟨t, ht, hr⟩ := ygR_reach (s := r.slPreBox ops R d) (W := W) (N := N) ((r.sbParts d).J ++ (r.sbParts d).I)
    (r.sbLeftKeys d) (r.sbParts d).sL.1 (fun f hf _ => slPreBox_rtrees_JI ops R hf)
    (fun x hx => slPreBox_rtrees_vertex ops R (List.mem_append_right _ (by
      unfold Record.sbNewCross; exact List.mem_append_right _ hx)))
  refine ⟨.equality (RForest.ofTrees [(r.sbParts d).vy.1.2, t]), .join _ fun v hv => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact .tree (slPreBox_rtrees_vy ops R h)
    · exact ht
  · rw [hyg]
    have := rtg_leg (ws := W) (N := N) [(r.sbParts d).vy.1.2] [] hr
    simpa only [List.cons_append, List.nil_append, closedWith, RForest.ofTrees] using this

/-! ## The nodes of the normal forms of the closed trees -/

/-- **The normal form of the closed tree at `x` writes every node for consecutive items** of an intermediate diagram
on the way from the record before the box to a record holding the normal form. -/
theorem slX_nodes (h : SLShape r d) (hc : r.graph.slClosedX d = true) (hW : r.slProgram d <+: W)
    (hN : N ≤ (r.sbParts d).sLL.2.length) {u : Record} (hu : u.HoldsContour (r.slParts d).nx.1) :
    NodesFrom W N (r.sbParts d).sLL.2.length (r.slParts d).nx.2.1.1.length
      (fun L => (r.slPreBox ops R d).TreeConsecutive W N u L) := by
  have hx : r.slTx d = closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg := by
    unfold Record.slTx; simp only [hc, ↓reduceIte]
  have hnx := Record.slParts_nx r d
  have hWx : (r.slParts d).nx.2.1.1 <+: W := by
    obtain ⟨m, hm⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
    refine List.IsPrefix.trans ⟨m, ?_⟩ hW
    rw [← hm]; rfl
  have hP := RTree.norm_tableSteps (W := W) (N := N) (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (by rw [← hnx]; exact hWx) hN
  rw [← hnx, hx] at hP
  obtain ⟨t, ht, htr⟩ := slX_reach ops R (W := W) (N := N) h
  intro q hq hq' hcd
  obtain ⟨L, hL, t', ha, hb, hr⟩ := hP.2 q hq hq' hcd
  exact ⟨L, hL, t, ht, t', _, htr.trans ha, hb, hu, hr⟩

/-- **The normal form of the closed tree at `y` writes every node for consecutive items** of an intermediate diagram
on the way from the record before the box to a record holding the normal form. -/
theorem slY_nodes (h : SLShape r d) (hc : r.graph.slClosedY d = true) (hW : r.slProgram d <+: W)
    (hN : N ≤ (r.slParts d).nx.2.1.1.length) {u : Record} (hu : u.HoldsContour (r.slParts d).ny.1) :
    NodesFrom W N (r.slParts d).nx.2.1.1.length (r.slProgram d).length
      (fun L => (r.slPreBox ops R d).TreeConsecutive W N u L) := by
  have hy : r.slTy d = closedWith (r.sbParts d).vy.1.2 (r.sbParts d).yg := by
    unfold Record.slTy; simp only [hc, ↓reduceIte]
  have hny := Record.slParts_ny r d
  have hP := RTree.norm_tableSteps (W := W) (N := N) (r.slTy d) (r.slParts d).nx.2.1
    (by rw [← hny]; exact hW) hN
  rw [← hny, hy] at hP
  obtain ⟨t, ht, htr⟩ := slY_reach ops R (W := W) (N := N) h
  intro q hq hq' hcd
  obtain ⟨L, hL, t', ha, hb, hr⟩ := hP.2 q hq hq' hcd
  exact ⟨L, hL, t, ht, t', _, htr.trans ha, hb, hu, hr⟩

end Record

/-! ## The record after the move holds the normal forms -/

/-- **A record holds a tree** whose box it stores, or an equality tensor without legs. -/
theorem Record.holdsContour_of_box {u : Record} {t : RTree} {N : ℕ}
    (h : t.isEmptyEquality = false → ENode.detached t N ∈ u.exprs) : u.HoldsContour t := by
  cases he : t.isEmptyEquality
  · exact .inr ⟨t, N, h he, rfl⟩
  · refine .inl ⟨[], by simp, ?_⟩
    cases t with
    | equality cs =>
      cases cs with
      | nil => rfl
      | cons => simp [RTree.isEmptyEquality] at he
    | crossing => simp [RTree.isEmptyEquality] at he
    | readout => simp [RTree.isEmptyEquality] at he
    | corner => simp [RTree.isEmptyEquality] at he

section Box

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The retirement of a closed tree stores its box**, unless its normal form has no legs. -/
theorem Record.slRetire_detached (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm)
    (he : t.isEmptyEquality = false) :
    ENode.detached t N ∈ (slRetire ops scale s t t₀ N stubs V nX cf rf).1.exprs := by
  have h₀ : ENode.detached t N ∈ (slBoxOf ops scale s t N rf.1).1.exprs := by
    simp [slBoxOf, he, slBoxStep, Record.pushExprs_exprs]
  have hE : (slBoxOf ops scale s t N rf.1).1.Extends (slRetire ops scale s t t₀ N stubs V nX cf rf).1 :=
    slExt_trans (slExt_trans (slRegroup_ext _ _) (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext _ _ _)))
      (slRetBox_ext_retire ops scale s t t₀ N stubs V nX cf rf).1
  obtain ⟨new, hn⟩ := hE.exprs
  rw [hn]; exact List.mem_append_left _ h₀

/-- **The record after the move holds the normal form of the closed tree of the leaf.** -/
theorem Record.sl_leaf_holds (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) : r'.HoldsContour (r.slLeafTree d) := by
  refine Record.holdsContour_of_box (N := N) fun he => ?_
  obtain ⟨n, hn⟩ := (Record.slRf₃_extends_out ops scale test hop hN).exprs
  rw [hn]
  exact List.mem_append_left _ (Record.slRetire_detached ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N
    (r.slStubs d) (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d) he)

/-- **In the final digon the record after the move holds the normal form of the closed tree of the hub.** -/
theorem Record.sl_hub_holds (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true) :
    r'.HoldsContour (r.slHubTree d) := by
  obtain ⟨N, N', -, -, -, he'⟩ := shadedLeafOpAt_final ops test scale hop hf
  refine Record.holdsContour_of_box (N := N') fun he => ?_
  rw [he']
  exact Record.slRetire_detached ops scale _ _ _ N' _ _ _ _ _ he

end Box

end SymPlGH.Paper.Section14Record
