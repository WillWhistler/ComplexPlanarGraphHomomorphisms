module

public import SymPlGH.Decision.Even.Open.StateBBTrees
public import SymPlGH.Decision.Even.Open.StateMergeOuter
public import SymPlGH.Decision.Even.Open.RegionPlane

/-!
# The invariant after a black bigon

Lemma 14.5, Theorem 42.1 and Lemma 14.9 (the shaded bigon): the state after
a black bigon with both opposite faces inner (`OState.bbNext`) keeps the invariant of the open state
(`StateInv.bbNext`). The merged face reads the content of `W₂` around the cup joining the strip legs of the two grafts,
which encloses the cup joining their copy legs around the content of `W₁` (`BBData.reading_items`); its map is plane by
`bbMerge_mem` (`BBData.bb_region_mem`) and reads no mark. The outer region, its pieces and its map are kept, and the
outer darts and the marked vertices are those of the cut (`BBData.bb_outer_iff`, `BBData.bb_marked_iff`), so the
selector data pass to the state after the move (`BBData.bb_sel`). The marks read once by the outer region and the tree
pieces are kept (`OState.MarksOnce.bbNext`, `OState.RootsFirst.bbNext`). A record after the move carries a mark when
its darts lie in an old record with the same marks (`StateInv.marked_rec_of`, `BBXBig.marked_x'`, `BBYBig.marked_y'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section NextCore

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D}

section Reading

variable {K : OpenCut st.S st.C} {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

/-- The readings after the move, at the original addresses. -/
theorem OState.bbNext_reading (L : List K.Dart) :
    (st.bbNextG pl Kt K ws ps om).deco.reading L = (st.bbDeco pl Kt).reading (L.map K.flag) :=
  OState.onCut_reading st K (st.bbDataG pl Kt K ws ps om) rfl L

end Reading

include inv in
/-- **A record after a move carries a mark** exactly when one of its darts is an old marked dart, when its darts are
darts of an old record carrying the same marks. -/
theorem StateInv.marked_rec_of {E : Type} (f : E ↪ D) {v : VRec E} {u : VRec D} (hu : u ∈ st.verts)
    (hd : ∀ g ∈ v.root :: v.ds, f g ∈ u.root :: u.ds)
    (hm : (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      (Sum.inr markOne ∈ u.tree.items ∨ Sum.inr markTwo ∈ u.tree.items)) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ g ∈ v.root :: v.ds, st.markedP (f g) := by
  rw [hm]
  constructor
  · intro h
    exact ⟨v.root, List.mem_cons_self, u, hu, List.mem_cons.mp (hd v.root List.mem_cons_self), h⟩
  · rintro ⟨g, hg, u', hu', hgu', hm'⟩
    have := inv.record_unique _ hu' _ hu (decide_eq_true (List.mem_cons.mpr hgu')) (decide_eq_true (hd g hg))
    rw [this] at hm'
    exact hm'

section X

variable (dat : BBXBig st pl)

include inv dat in
/-- The tree of `x` after the move carries the marks it carried. -/
theorem BBXBig.marksX (m : ℕ) (hm : m = markOne ∨ m = markTwo) :
    Sum.inr m ∈ (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).items ↔ Sum.inr m ∈ pl.Tx.items := by
  have hk : m ≠ st.cname (st.bbRe₂ pl) := by
    rcases hm with rfl | rfl
    · exact fun h => (inv.cname_mark _ (dat.black_re₂ inv)).1 h.symm
    · exact fun h => (inv.cname_mark _ (dat.black_re₂ inv)).2 h.symm
  obtain ⟨lx, -⟩ := inv.bb_graft_leaves (pl := pl)
  rw [dat.itemsX' inv, dat.itemsX inv]
  simp only [List.mem_append, List.mem_singleton, Sum.inr.injEq, hk, or_false]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · obtain ⟨n, hn⟩ := items_legs_of_leaves lx _ h
      cases hn
    · exact .inr h
  · rintro (h | h)
    · exact .inl (.inl h)
    · exact .inr h

include inv dat in
/-- **The record of `x` after the move** lies inside the record of `x` and carries its marks. -/
theorem BBXBig.marked_x' : (∀ f ∈ st.bbRx pl :: (pl.dsX ++ [st.bbH₂ pl]),
      f ∈ st.bbRx pl :: (pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl])) ∧
    ((Sum.inr markOne ∈ (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).items ∨
        Sum.inr markTwo ∈ (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).items) ↔
      (Sum.inr markOne ∈ pl.Tx.items ∨ Sum.inr markTwo ∈ pl.Tx.items)) :=
  ⟨fun f hf => by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf ⊢
    (first | (clear * -; tauto) | tauto), or_congr (dat.marksX inv _ (.inl rfl)) (dat.marksX inv _ (.inr rfl))⟩

end X

section Y

variable (dat : BBYBig st pl)

include inv dat in
/-- The tree of `y` after the move carries the marks it carried. -/
theorem BBYBig.marksY (m : ℕ) (hm : m = markOne ∨ m = markTwo) :
    Sum.inr m ∈ (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items ↔ Sum.inr m ∈ pl.Ty.items := by
  have hk : m ≠ st.cname (st.bbRe₁ pl) := by
    rcases hm with rfl | rfl
    · exact fun h => (inv.cname_mark _ (dat.black_re₁ inv)).1 h.symm
    · exact fun h => (inv.cname_mark _ (dat.black_re₁ inv)).2 h.symm
  obtain ⟨-, ly⟩ := inv.bb_graft_leaves (pl := pl)
  rw [dat.itemsY' inv, dat.itemsY inv]
  simp only [List.mem_append, List.mem_singleton, Sum.inr.injEq, hk, or_false]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · obtain ⟨n, hn⟩ := items_legs_of_leaves ly _ h
      cases hn
    · exact .inr h
  · rintro (h | h)
    · exact .inl (.inl h)
    · exact .inr h

include inv dat in
/-- **The record of `y` after the move** lies inside the record of `y` and carries its marks. -/
theorem BBYBig.marked_y' : (∀ f ∈ st.bbRy pl :: (pl.dsY ++ [st.bbH₁ pl]),
      f ∈ st.bbRy pl :: (pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl])) ∧
    ((Sum.inr markOne ∈ (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items ∨
        Sum.inr markTwo ∈ (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items) ↔
      (Sum.inr markOne ∈ pl.Ty.items ∨ Sum.inr markTwo ∈ pl.Ty.items)) :=
  ⟨fun f hf => by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf ⊢
    (first | (clear * -; tauto) | tauto), or_congr (dat.marksY inv _ (.inl rfl)) (dat.marksY inv _ (.inr rfl))⟩

end Y

section Base

variable (dat : BBBase st pl) {K : OpenCut st.S st.C} {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include dat in
/-- **A black bigon removes one black face.** -/
theorem BBBase.bb_blacks_length : (st.bbNextG pl Kt K ws ps om).blacks.length + 1 = st.blacks.length := by
  change (pl.restB.map (pullList K.flag)).length + 1 = st.blacks.length
  rw [dat.blacks, List.length_map, List.length_cons]

end Base

section Core

variable (dat : BBCore st pl) {K : OpenCut st.S st.C} (hK : st.BBCut pl K) {ws : List (WRec D)}
  {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat in
/-- Grafting at `x` keeps which marks occur in its tree. -/
theorem BBCore.marksX (m : ℕ) (hm : m = markOne ∨ m = markTwo) :
    Sum.inr m ∈ (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).items ↔ Sum.inr m ∈ pl.Tx.items :=
  dat.toXBig.marksX inv m hm

include inv dat in
/-- Grafting at `y` keeps which marks occur in its tree. -/
theorem BBCore.marksY (m : ℕ) (hm : m = markOne ∨ m = markTwo) :
    Sum.inr m ∈ (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items ↔ Sum.inr m ∈ pl.Ty.items :=
  dat.toYBig.marksY inv m hm

include inv dat hK in
/-- **A record after the move carries a mark** exactly when one of its darts is an old marked dart. -/
theorem BBCore.bb_marked_rec {v : VRec K.Dart} (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) ↔
      ∃ f ∈ v.root :: v.ds, st.markedP (K.flag f) := by
  rcases List.mem_cons.mp (dat.bb_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    obtain ⟨hr, hds, htr⟩ := h
    obtain ⟨hsub, hmk⟩ := dat.toXBig.marked_x' inv
    refine inv.marked_rec_of K.flag dat.memX (fun f hf => hsub _ ?_) (by rw [htr]; exact hmk)
    rcases List.mem_cons.mp hf with h | h
    · rw [h, hr]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hds ▸ List.mem_map_of_mem h)
  rcases List.mem_cons.mp h with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨hr, hds, htr⟩ := h
    obtain ⟨hsub, hmk⟩ := dat.toYBig.marked_y' inv
    refine inv.marked_rec_of K.flag dat.memY (fun f hf => hsub _ ?_) (by rw [htr]; exact hmk)
    rcases List.mem_cons.mp hf with h | h
    · rw [h, hr]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hds ▸ List.mem_map_of_mem h)
  · refine inv.marked_rec_of K.flag (dat.memRest h) (fun f hf => ?_) Iff.rfl
    rcases List.mem_cons.mp hf with h' | h'
    · rw [h']
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h')

include inv dat in
/-- **The marked vertices after the move** are those of the cut. -/
theorem BBCore.bb_marked_iff (move : BigonAt st.S st.OuterP pl.e₁) {O₁ O₂ : List D}
    (h₁ : O₁ ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces) (a₁ : st.S.right pl.e₁ ∈ O₁)
    (h₂ : O₂ ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces)
    (b₂ : st.S.right (facePerm st.S pl.e₁) ∈ O₂) (e : (move.cut st.C).Dart) :
    (st.bbNextG pl Kt (move.cut st.C) ws ps om).markedP e ↔ (move.cut st.C).MarkedOf st.markedP e := by
  rw [BigonAt.markedOf_iff st.C move inv.records h₁ a₁ h₂ b₂ st.markedP e,
    ← dat.bb_verts_eq inv move.bbCut (ws := ws) (ps := ps) (om := om)]
  constructor
  · rintro ⟨v, hv, he, hm⟩
    exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_cons.mpr he,
      (dat.bb_marked_rec inv move.bbCut (ws := ws) (ps := ps) (om := om) hv).mp hm⟩
  · rintro ⟨p, hp, he, hf⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨v, hv, List.mem_cons.mp he,
      (dat.bb_marked_rec inv move.bbCut (ws := ws) (ps := ps) (om := om) hv).mpr hf⟩

/-- A black bigon keeps the tree pieces when the pieces after the move carry no new tree. -/
theorem OState.RootsFirst.bbNextG (h : st.RootsFirst)
    (hps : ∀ t, Piece.tree markTwo t ∈ ps → Piece.tree markTwo t ∈ st.pieces) :
    (st.bbNextG pl Kt K ws ps om).RootsFirst :=
  h.of_subset fun t ht => hps t (mem_pullTo_tree K.flag ht)

include dat in
/-- The black-black move removes one black face. -/
theorem BBCore.bb_blacks_length : (st.bbNextG pl Kt K ws ps om).blacks.length + 1 = st.blacks.length :=
  dat.toBase.bb_blacks_length

include inv dat in
/-- **The readings of the two opposite faces and of the merged face, item by item** (`bb_readings`), for the two
faces listed as cycles of the face walk ending at the far ends of the bigon edges. -/
theorem BBCore.reading_itemsG (move : BigonAt st.S st.OuterP pl.e₁)
    (cyc₁ : IsCycleList (facePerm st.S) (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]))
    (cyc₂ : IsCycleList (facePerm st.S) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])) :
    st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) = (intervalLegs (st.bbI pl)).map Sum.inl ++
      (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
        st.seg pl.e₁) ∧
    st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) = (intervalLegs (st.bbJ pl)).map Sum.inl ++
      st.seg (st.bbH₂ pl) ++ (st.deco.chain pl.w₂ pl.L₂ ++
        (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ∧
    (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) =
      (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ++
        (st.bbYg pl Kt).items ++
        (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
          st.seg pl.e₁) ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) := by
  have hL₁ : ∀ z ∈ pl.L₁, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := fun z hz =>
    ⟨fun e => (List.nodup_append.mp cyc₁.nodup).2.2 z (List.mem_cons_of_mem _ hz) _ (List.mem_singleton_self _) e,
      fun e => move.2.2 (cyc₁.sameCycle_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
        (show st.bbRe₂ pl ∈ _ from e ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hz)))⟩
  have hL₂ : ∀ z ∈ pl.L₂, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := fun z hz =>
    ⟨fun e => move.2.2 (cyc₂.sameCycle_of_mem
        (show st.bbRe₁ pl ∈ _ from e ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hz))
        (List.mem_append_right _ (List.mem_singleton_self _))),
      fun e => (List.nodup_append.mp cyc₂.nodup).2.2 z (List.mem_cons_of_mem _ hz) _ (List.mem_singleton_self _) e⟩
  have run : ∀ (w : D) (L : List D) (y : D), IsCycleList (facePerm st.S) (w :: L ++ [y]) →
      (∀ z ∈ L, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl) → (st.bbDeco pl Kt).chain w L = st.deco.chain w L := by
    intro w L y cyc hL
    refine Deco.chain_congr_pairs st.deco (st.bbDeco pl Kt) w L fun pr hpr => ?_
    have hm := mem_pairsOf_fst hpr
    show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.bbSeg pl Kt (st.S.right pr.2) =
      (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
    rw [OState.bbSeg_off st pl Kt (cyc.run_pairs pr hpr) (hL _ hm).1 (hL _ hm).2]
  have last : ∀ (w : D) (L : List D) (y : D), IsCycleList (facePerm st.S) (w :: L ++ [y]) →
      st.S.right ((w :: L).getLast (List.cons_ne_nil _ _)) = st.S.left⁻¹ y := by
    intro w L y cyc
    rw [← cyc.run_last]
    simp [facePerm]
  exact bb_readings (st.bbChange pl Kt (dat.h_ne inv)) pl.L₁ pl.L₂ (re₁ := st.bbRe₁ pl) (re₂ := st.bbRe₂ pl)
    (w₁ := pl.w₁) (w₂ := pl.w₂) (st.C.pairInvolutive pl.e₁) (st.C.pairInvolutive (st.bbE₂ pl)) (last _ _ _ cyc₁)
    (last _ _ _ cyc₂) (run _ _ _ cyc₁ hL₁) (run _ _ _ cyc₂ hL₂) rfl rfl

end Core

end NextCore

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBData st pl)
  (move : BigonAt st.S st.OuterP pl.e₁)

include inv dat move in
/-- **The readings of the two opposite faces and of the merged face, item by item** (`bb_readings`). -/
theorem BBData.reading_items :
    st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) = (intervalLegs (st.bbI pl)).map Sum.inl ++
      (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
        st.seg pl.e₁) ∧
    st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) = (intervalLegs (st.bbJ pl)).map Sum.inl ++
      st.seg (st.bbH₂ pl) ++ (st.deco.chain pl.w₂ pl.L₂ ++
        (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ∧
    (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) =
      (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ++
        (st.bbYg pl Kt).items ++
        (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
          st.seg pl.e₁) ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) :=
  dat.reading_itemsG inv move (inv.records.whiteCycle _ dat.memW₁).1 (inv.records.whiteCycle _ dat.memW₂).1

include inv dat move in
/-- The darts of the merged face survive. -/
theorem BBData.surv_merged {x : D} (hx : x ∈ pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) : ∃ e, (move.cut st.C).flag e = x := by
  rcases List.mem_append.mp hx with h | h
  · exact dat.surv_W₁ inv move h
  · exact dat.surv_W₂ inv move h

include dat in
/-- The white faces of the state are its records of white faces. -/
theorem BBData.memW_rec : (⟨pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl], pl.R₁⟩ : WRec D) ∈ st.whites ∧
    (⟨pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl], pl.R₂⟩ : WRec D) ∈ st.whites ∧ ∀ w ∈ pl.restW, w ∈ st.whites := by
  rw [dat.whites]
  exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
    fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)⟩

include inv dat move in
/-- **The region maps after the move are plane**: the merged face by `bbMerge_mem`, the other faces as before. -/
theorem BBData.bb_region_mem (fresh : BBFresh Kt st pl) : ∀ w ∈ (st.bbNext Kt move).whites,
    PM.mem ((st.bbNext Kt move).legWord (itemLegs ((st.bbNext Kt move).deco.reading w.ds))) w.R := by
  intro w hw
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  obtain ⟨m₁, m₂, mrest⟩ := dat.memW_rec
  rw [OState.bbNext_reading]
  change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading
    ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag)))) w₀.R
  rcases List.mem_cons.mp hw₀ with h | h
  · rw [h]
    change PM.mem (st.legWord (itemLegs ((st.bbDeco pl Kt).reading
      ((pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).map (move.cut st.C).flag))))
      (st.bbMap pl)
    rw [pullList_map_of_surv _ fun x hx => dat.surv_merged inv move hx]
    obtain ⟨r₁, r₂, r'⟩ := dat.readings inv move fresh
    have h₁ : PM.mem (st.legWord (itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])))) pl.R₁ :=
      inv.region_mem _ m₁
    have h₂ : PM.mem (st.legWord (itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])))) pl.R₂ :=
      inv.region_mem _ m₂
    rw [r₁] at h₁
    rw [r₂] at h₂
    rw [r']
    simp only [OState.legWord, List.map_append] at h₁ h₂ ⊢
    have key := bbMerge_mem PM (A₁ := pl.zpy.map st.ltr) (A₂ := pl.zLy.reverse.map st.ltr) h₁ h₂
    have d₁ : WordNode.dualWord (pl.zpy.map st.ltr) = pl.zpx.reverse.map st.ltr := by
      rw [fresh.letters_py, dualWord_eq_map_flip, List.map_reverse, fresh.letters_px]
    have d₂ : WordNode.dualWord (pl.zLy.reverse.map st.ltr) = pl.zLx.map st.ltr := by
      rw [List.map_reverse, fresh.letters_Ly, ← dualWord_eq_map_flip, dualWord_dualWord, fresh.letters_Lx]
    rw [d₁, d₂] at key
    simp only [List.length_map, List.length_reverse] at key
    rw [show pl.zpy.length = pl.zpx.length from fresh.len_py.trans fresh.len_px.symm,
      show pl.zLy.length = pl.zLx.length from fresh.len_Ly.trans fresh.len_Lx.symm] at key
    refine PM.cast key ?_
    simp only [List.append_assoc]
  · rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move h hx,
      inv.bbReading_same (List.mem_append_left _ (dat.memRestW h))
        (fun h' => (dat.restW_apart inv h h').1 (List.mem_append_right _ (List.mem_singleton_self _)))
        (fun h' => (dat.restW_apart inv h h').2 (List.mem_append_right _ (List.mem_singleton_self _)))]
    exact inv.region_mem _ (mrest _ h)

include inv dat move in
/-- **The inner white faces after the move read no mark.** -/
theorem BBData.bb_inner_marks : ∀ w ∈ (st.bbNext Kt move).whites,
    Sum.inr markOne ∉ (st.bbNext Kt move).deco.reading w.ds ∧
      Sum.inr markTwo ∉ (st.bbNext Kt move).deco.reading w.ds := by
  intro w hw
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  obtain ⟨m₁, m₂, mrest⟩ := dat.memW_rec
  rw [OState.bbNext_reading]
  change Sum.inr markOne ∉ (st.bbDeco pl Kt).reading
      ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag) ∧
    Sum.inr markTwo ∉ (st.bbDeco pl Kt).reading ((pullList (move.cut st.C).flag w₀.ds).map (move.cut st.C).flag)
  rcases List.mem_cons.mp hw₀ with h | h
  · rw [h]
    change Sum.inr markOne ∉ (st.bbDeco pl Kt).reading
        ((pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).map (move.cut st.C).flag) ∧
      Sum.inr markTwo ∉ (st.bbDeco pl Kt).reading
        ((pullList (move.cut st.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)).map (move.cut st.C).flag)
    rw [pullList_map_of_surv _ fun x hx => dat.surv_merged inv move hx]
    obtain ⟨ra, rb, rc⟩ := dat.reading_items inv move
    obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl)
    have o₁ := inv.inner_marks _ m₁
    have o₂ := inv.inner_marks _ m₂
    change Sum.inr markOne ∉ st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) ∧
      Sum.inr markTwo ∉ st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) at o₁
    change Sum.inr markOne ∉ st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) ∧
      Sum.inr markTwo ∉ st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) at o₂
    rw [ra] at o₁
    rw [rb] at o₂
    rw [rc]
    have noMark : ∀ m, Sum.inr m ∉ st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) →
        Sum.inr m ∉ st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) →
        Sum.inr m ∉ (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++
          st.seg (st.bbE₂ pl)) ++ (st.bbYg pl Kt).items ++
          (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
            st.seg pl.e₁) ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) := by
      intro m n₁ n₂ hm
      rw [ra] at n₁
      rw [rb] at n₂
      simp only [List.mem_append] at hm n₁ n₂
      rcases hm with (((h' | h') | h') | h') | h'
      · exact n₂ (.inr h')
      · obtain ⟨n, hn⟩ := items_legs_of_leaves ly _ h'
        cases hn
      · exact n₁ (.inr h')
      · obtain ⟨n, hn⟩ := items_legs_of_leaves lx _ h'
        cases hn
      · exact n₂ (.inl (.inr h'))
    exact ⟨noMark _ (by rw [ra]; exact o₁.1) (by rw [rb]; exact o₂.1),
      noMark _ (by rw [ra]; exact o₁.2) (by rw [rb]; exact o₂.2)⟩
  · rw [pullList_map_of_surv _ fun x hx => dat.surv_restW inv move h hx,
      inv.bbReading_same (List.mem_append_left _ (dat.memRestW h))
        (fun h' => (dat.restW_apart inv h h').1 (List.mem_append_right _ (List.mem_singleton_self _)))
        (fun h' => (dat.restW_apart inv h h').2 (List.mem_append_right _ (List.mem_singleton_self _)))]
    exact inv.inner_marks _ (mrest _ h)

include inv dat move in
/-- **The outer reading after the move** is the outer reading of the state. -/
theorem BBData.bb_outerReading : (st.bbNext Kt move).frame.outerReading = st.frame.outerReading := by
  rw [← dat.frameD_outerReading inv move]
  exact (Frame.outerReading_withDarts _ _ _ (OState.onCut_deco _ _ _) (OState.onCut_mate _ _ _ rfl)).symm

include inv dat move in
/-- The reading of an outer piece after the move, at the original addresses, is its reading in the state. -/
theorem BBData.bb_pieceReading {P : Piece D} (hP : P ∈ st.pieces) :
    (st.bbNext Kt move).deco.pieceReading (P.pullTo (move.cut st.C).flag) = st.deco.pieceReading P := by
  rw [OState.bbNext, OState.bbNextG, OState.onCut_pieceReading _ _ _ rfl]
  cases P with
  | face L =>
      simp only [Piece.pullTo, Piece.map]
      rw [pullList_map_of_surv _ fun x hx => dat.surv_piece inv move (mem_facePieces hP) hx]
      exact inv.bbReading_same (List.mem_append_right _ (mem_facePieces hP))
        (fun h => (dat.piece_apart inv (mem_facePieces hP) h).1 rfl)
        (fun h => (dat.piece_apart inv (mem_facePieces hP) h).2 rfl)
  | tree m t => rfl

include inv dat move in
/-- **The outer pieces after the move read the two marks as before.** -/
theorem BBData.bb_pieces_shape :
    (∃ P, (st.bbNext Kt move).pieces = [P] ∧ Sum.inr markOne ∈ (st.bbNext Kt move).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.bbNext Kt move).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.bbNext Kt move).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.bbNext Kt move).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.bbNext Kt move).deco.pieceReading P₂ := by
  have hp : (st.bbNext Kt move).pieces = st.pieces.map (Piece.pullTo (move.cut st.C).flag) := rfl
  rcases inv.pieces_shape with ⟨P, h, h₁, h₂⟩ | ⟨P₁, P₂, h, h₁, h₂⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    refine .inl ⟨P.pullTo (move.cut st.C).flag, by rw [hp, h]; rfl, ?_, ?_⟩ <;>
      rw [dat.bb_pieceReading inv move hP]
    · exact h₁
    · exact h₂
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    refine .inr ⟨P₁.pullTo (move.cut st.C).flag, P₂.pullTo (move.cut st.C).flag, by rw [hp, h]; rfl, ?_, ?_⟩
    · rw [dat.bb_pieceReading inv move hP₁]
      exact h₁
    · rw [dat.bb_pieceReading inv move hP₂]
      exact h₂

include inv dat move in
/-- **The outer region after the move is plane**: its reading and its map are kept. -/
theorem BBData.bb_outer_ok : (st.bbNext Kt move).OuterPlane Kt PM := by
  have hor := dat.bb_outerReading inv move
  have hom : (st.bbNext Kt move).outerMap = st.outerMap := rfl
  have hlw : (st.bbNext Kt move).legWord = st.legWord := rfl
  have hp : (st.bbNext Kt move).pieces = st.pieces.map (Piece.pullTo (move.cut st.C).flag) := rfl
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  rw [hp]
  rcases inv.pieces_one_two with ⟨P, h⟩ | ⟨P₁, P₂, h⟩
  · rw [h] at old ⊢
    simp only [List.map_cons, List.map_nil]
    rw [hor, hom, hlw]
    exact old
  · rw [h] at old ⊢
    simp only [List.map_cons, List.map_nil]
    rw [hor, hom, hlw]
    exact old

include inv dat move in
/-- **The outer darts after the move** are those of the cut. -/
theorem BBData.bb_outer_iff (e : (move.cut st.C).Dart) :
    (st.bbNext Kt move).OuterP e ↔ (move.cut st.C).outerOf st.OuterP e := by
  rw [BigonAt.outerOf_iff st.C move inv.records dat.memFaces_W₁ (List.mem_append_right _ (List.mem_singleton_self _))
    dat.memFaces_W₂ (List.mem_append_right _ (List.mem_singleton_self _)) (fun _ => Iff.rfl) e]
  change OuterListed (facePieces (st.bbData Kt move).pieces) e ↔ _
  rw [dat.bb_outers_eq inv move]

include inv dat move in
/-- **The selector data after the move.** -/
theorem BBData.bb_sel : OpenSelectorData (st.bbNext Kt move).S (st.bbNext Kt move).C (st.bbNext Kt move).OuterP
    (st.bbNext Kt move).markedP := by
  have ho : (st.bbNext Kt move).OuterP = (move.cut st.C).outerOf st.OuterP :=
    funext fun e => propext (dat.bb_outer_iff inv move e)
  have hm : (st.bbNext Kt move).markedP = (move.cut st.C).MarkedOf st.markedP :=
    funext fun e => propext (dat.bb_marked_iff inv move dat.memFaces_W₁
      (List.mem_append_right _ (List.mem_singleton_self _)) dat.memFaces_W₂
      (List.mem_append_right _ (List.mem_singleton_self _)) e)
  rw [ho, hm]
  exact BigonAt.cut_data st.C move inv.sel

include inv dat move in
/-- **The invariant after a black bigon** (Section 14), both opposite faces inner. -/
theorem StateInv.bbNext (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    StateInv Kt letters decs PM (st.bbNext Kt move) where
  records := dat.bb_records inv move
  cname_inj := BBCore.bb_cname_inj inv
  cname_mark := BBCore.bb_cname_mark inv
  corners := dat.bb_corners inv move.bbCut
  items := dat.bb_items inv move.bbCut
  seg_items := dat.bb_seg_items inv
  tree_ok := dat.bb_tree_ok inv move.bbCut laws fresh
  leaves_nodup := dat.bb_leaves_nodup inv move.bbCut
  marks_left := dat.bb_marks_left inv move.bbCut
  fringe_ok := fun e f hf => inv.fringe_ok ((move.cut st.C).flag e) f hf
  piece_ok := fun m t ht => inv.piece_ok m t (mem_pullTo_tree (move.cut st.C).flag ht)
  legs_nodup := fresh.legs_nodup inv
  legs_obj := dat.bb_legs_obj inv move.bbCut fresh rfl
  region_mem := dat.bb_region_mem inv move fresh
  inner_marks := dat.bb_inner_marks inv move
  pieces_shape := dat.bb_pieces_shape inv move
  outer_ok := dat.bb_outer_ok inv move
  sel := dat.bb_sel inv move

include inv dat move in
/-- **A black bigon keeps each mark read once by the outer region**: the outer reading is kept. -/
theorem OState.MarksOnce.bbNext (h : st.MarksOnce) : (st.bbNext Kt move).MarksOnce :=
  h.of_eq (dat.bb_outerReading inv move)

include move in
/-- A black bigon with both opposite faces inner keeps the tree pieces. -/
theorem OState.RootsFirst.bbNext (h : st.RootsFirst) : (st.bbNext Kt move).RootsFirst :=
  h.bbNextG fun _ ht => ht

end Next

end SymPlGH.Decision.Even.Open
