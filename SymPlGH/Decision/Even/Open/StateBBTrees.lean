module

public import SymPlGH.Decision.Even.Open.StateBBInv
public import SymPlGH.Decision.Even.Open.StateMergeTrees
public import SymPlGH.Decision.Even.Open.Surgery
public import SymPlGH.Decision.Even.Open.TreeReroot

/-!
# The trees after a black bigon

Lemma 14.9 (the shaded bigon): after a black bigon with both opposite faces inner (`OState.bbNext`)
the root trees of `x` and `y` carry the grafts in place of their corner leaves `P_x` and `Q_y`. The grafts are
well-formed trees of their shores, with listed decoders only, reading the letters of their legs (`ygTree_ok`,
`BBFresh.xg_ok`, `BBFresh.yg_ok`): the old legs of the intervals read the fringe words, and the new legs read the
letters drawn for them. So the trees after the move keep the invariant of the open state: their contours read the
corners after the move (`BBData.bb_items`), the merged white corners hold legs and marks only (`BBData.bb_seg_items`),
their leaves are the old ones without the two corner names (`BBData.bb_leaves_nodup`), and the summed legs are the old
ones and the new legs (`BBData.bb_legs_obj`). Each record is treated on its own: an end of degree at least four
(`BBXBig.items_x'`, `BBXBig.tree_ok_x'`, `BBYBig.items_y'`, `BBYBig.tree_ok_y'`, `BBYBig.marks_y'`) and the other
records (`BBEnds.items_rest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### The grafts are trees of their shores -/

section Grafts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}

/-- The word of the leaves of the shore `L` of a host interval is the word of its fringe trees of the shore `L`. -/
theorem lWord_map_toFringe : ∀ fs : List (Bool × CTree),
    lWord (fs.map (toFringe Kt)) = (lFringes fs).flatMap fun f => f.2.word (Kt.strand false)
  | [] => rfl
  | (true, t) :: fs => by
      simp only [List.map_cons, lWord, toFringe, ↓reduceIte, lFringes, List.filter_cons, Bool.not_true,
        Bool.false_eq_true]
      exact lWord_map_toFringe fs
  | (false, t) :: fs => by
      simp only [List.map_cons, lWord, toFringe, Bool.false_eq_true, ↓reduceIte, lFringes, List.filter_cons,
        Bool.not_false, List.flatMap_cons]
      rw [lWord_map_toFringe fs]
      rfl

/-- **The graft at `Q_y` is a tree of the shore `R`** with listed decoders, reading the letters of its legs, when the
first legs read the word of the interval and the strip legs read the word of its leaves of the shore `L` with the
other orientations. -/
theorem ygTree_ok (laws : KitLaws Kt letters decs) (ltr : ℕ → Letter) :
    ∀ (fs : List (Bool × CTree)) (zs zLs : List ℕ),
      (∀ f ∈ fs, f.2.WF (Kt.strand f.1) letters ∧ f.2.DecsIn (decs f.1) ∧ f.2.legs.Nodup) →
      zs.map ltr = intervalWord Kt fs → zLs.map ltr = (lWord (fs.map (toFringe Kt))).map flipLetter →
      (ygTree Kt fs zs zLs).WF (Kt.strand true) letters ∧ (ygTree Kt fs zs zLs).DecsIn (decs true) ∧
        (ygTree Kt fs zs zLs).word (Kt.strand true) = (ygTree Kt fs zs zLs).legs.map ltr
  | [], _, _, _, _, _ => ⟨trivial, trivial, rfl⟩
  | f :: fs, zs, zLs, hf, hz, hL => by
      obtain ⟨wf, dec, nd⟩ := hf f List.mem_cons_self
      have hf' : ∀ g ∈ fs, g.2.WF (Kt.strand g.1) letters ∧ g.2.DecsIn (decs g.1) ∧ g.2.legs.Nodup :=
        fun g hg => hf g (List.mem_cons_of_mem _ hg)
      have hk : f.2.legs.length = (f.2.word (Kt.strand f.1)).length := CTree.legs_length letters f.2 wf
      have hz' : zs.map ltr = f.2.word (Kt.strand f.1) ++ intervalWord Kt fs := hz
      have htake : (zs.take f.2.legs.length).map ltr = f.2.word (Kt.strand f.1) := by
        rw [List.map_take, hz', hk, List.take_left' rfl]
      have hdrop : (zs.drop f.2.legs.length).map ltr = intervalWord Kt fs := by
        rw [List.map_drop, hz', hk, List.drop_left' rfl]
      have htl : (zs.take f.2.legs.length).length = f.2.legs.length := by
        have := congrArg List.length htake
        rw [List.length_map, ← hk] at this
        exact this
      by_cases hs : f.1
      · have hL' : zLs.map ltr = (lWord (fs.map (toFringe Kt))).map flipLetter := by
          rw [hL]
          simp only [List.map_cons, lWord, toFringe, hs, ↓reduceIte]
        obtain ⟨w', d', e'⟩ := ygTree_ok laws ltr fs (zs.drop f.2.legs.length) zLs hf' hdrop hL'
        rw [hs] at wf dec htake
        simp only [ygTree, hs, ↓reduceIte, CTree.WF, CForest.WF, CTree.DecsIn, CForest.DecsIn, CTree.word,
          CForest.word, CTree.legs, CForest.legs]
        refine ⟨⟨(CTree.WF_mapLegs _ _ _).mpr wf, w', trivial⟩, ⟨(CTree.DecsIn_mapLegs _ _ _).mpr dec, d', trivial⟩,
          ?_⟩
        rw [CTree.word_mapLegs, CTree.legs_mapLegs, map_renameTo _ _ nd htl.symm, List.append_nil, List.append_nil,
          List.map_append, htake, e']
      · have hs' : f.1 = false := by simpa using hs
        rw [hs'] at wf dec htake hk
        have hLf : zLs.map ltr = (f.2.word (Kt.strand false)).map flipLetter ++
            (lWord (fs.map (toFringe Kt))).map flipLetter := by
          rw [hL]
          simp only [List.map_cons, lWord, toFringe, hs', Bool.false_eq_true, ↓reduceIte, List.map_append]
        have hLtake : (zLs.take f.2.legs.length).map ltr = (f.2.word (Kt.strand false)).map flipLetter := by
          rw [List.map_take, hLf, hk, List.take_left' (List.length_map _)]
        have hLdrop : (zLs.drop f.2.legs.length).map ltr = (lWord (fs.map (toFringe Kt))).map flipLetter := by
          rw [List.map_drop, hLf, hk, List.drop_left' (List.length_map _)]
        have hLtl : (zLs.take f.2.legs.length).length = f.2.legs.length := by
          have := congrArg List.length hLtake
          rw [List.length_map, List.length_map, ← hk] at this
          exact this
        obtain ⟨w', d', e'⟩ :=
          ygTree_ok laws ltr fs (zs.drop f.2.legs.length) (zLs.drop f.2.legs.length) hf' hdrop hLdrop
        simp only [ygTree, hs', Bool.false_eq_true, ↓reduceIte, CTree.WF, CTree.DecsIn, CTree.word, CTree.legs]
        refine ⟨⟨by rw [htl, dualWord_length, ← hk], by rw [List.length_reverse, hLtl, dualWord_length, ← hk],
          onWord_dualWord (CTree.onWord_word laws false f.2 wf dec), w'⟩, d', ?_⟩
        rw [dualWord_dualWord, List.map_append, List.map_append, htake, ← e', List.map_reverse, hLtake,
          ← dualWord_eq_map_flip]

end Grafts

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The grafts of a black bigon in a state -/

section State

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBBase st pl)

include inv in
/-- The old legs of an interval read its word. -/
theorem StateInv.intervalLegs_read (e : D) :
    (intervalLegs (st.fringes e)).map st.ltr = fringeWord ((st.fringes e).map (toFringe Kt)) := by
  rw [fringeWord_map_toFringe]
  exact (inv.intervalWord_eq e).symm

include inv in
/-- **The graft at `P_x` is a tree of the shore `L`** with listed decoders, reading the letters of its legs. -/
theorem BBFresh.xg_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    (st.bbXg pl Kt).WF (Kt.strand false) letters ∧ (st.bbXg pl Kt).DecsIn (decs false) ∧
      (st.bbXg pl Kt).word (Kt.strand false) = st.legWord (st.bbXg pl Kt).legs := by
  have okL : ∀ f ∈ lFringes (st.bbJ pl ++ st.bbI pl),
      f.2.WF (Kt.strand false) letters ∧ f.2.DecsIn (decs false) := by
    intro f hf
    obtain ⟨hm, hs⟩ := List.mem_filter.mp hf
    have h1 : f.1 = false := by simpa using hs
    have ok : f.2.WF (Kt.strand f.1) letters ∧ f.2.DecsIn (decs f.1) := by
      rcases List.mem_append.mp hm with h | h
      · exact ⟨(inv.fringe_ok _ f h).2.1, (inv.fringe_ok _ f h).2.2.2⟩
      · exact ⟨(inv.fringe_ok _ f h).2.1, (inv.fringe_ok _ f h).2.2.2⟩
    rw [h1] at ok
    exact ok
  have hI : (intervalLegs (st.bbI pl)).map st.ltr = fringeWord ((st.bbI pl).map (toFringe Kt)) :=
    inv.intervalLegs_read pl.e₁
  have hlen : (intervalLegs (st.bbI pl)).length = (fringeWord ((st.bbI pl).map (toFringe Kt))).length := by
    rw [← hI, List.length_map]
  have onI : MagicBlocks.OnWord letters (fringeWord ((st.bbI pl).map (toFringe Kt))) := by
    intro x hx
    rw [fringeWord_map_toFringe] at hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact CTree.onWord_word laws f.1 f.2 (inv.fringe_ok _ f hf).2.1 (inv.fringe_ok _ f hf).2.2.2 x hx
  have hcw : (xgCopy (st.bbJ pl ++ st.bbI pl) (renameTo (lLegs (st.bbJ pl ++ st.bbI pl)) pl.zLx)).word
      (Kt.strand false) = pl.zLx.map st.ltr := by
    simp only [xgCopy, CTree.word, CForest.word_ofList, List.flatMap_map, CTree.word_mapLegs]
    rw [fresh.letters_Lx, lWord_map_toFringe]
  have hcl : (xgCopy (st.bbJ pl ++ st.bbI pl) (renameTo (lLegs (st.bbJ pl ++ st.bbI pl)) pl.zLx)).legs = pl.zLx := by
    simp only [xgCopy, CTree.legs, CForest.legs_ofList, List.flatMap_map, CTree.legs_mapLegs]
    rw [← List.map_flatMap, show (lFringes (st.bbJ pl ++ st.bbI pl)).flatMap (fun f => f.2.legs) =
      lLegs (st.bbJ pl ++ st.bbI pl) from rfl,
      map_renameTo _ _ ((lLegs_sublist _).nodup (by rw [intervalLegs_append]; exact fresh.nodup_JI))
        fresh.len_Lx.symm]
  simp only [OState.bbXg, xgTree, CTree.WF, CTree.DecsIn, CTree.word, CTree.legs, OState.legWord]
  refine ⟨⟨by rw [dualWord_length, hlen], by rw [List.length_reverse, fresh.len_px, dualWord_length, hlen],
    onWord_dualWord onI, ?_⟩, ?_, ?_⟩
  · simp only [xgCopy, CTree.WF, CForest.WF_ofList, List.mem_map]
    rintro t ⟨f, hf, rfl⟩
    exact (CTree.WF_mapLegs _ _ _).mpr (okL f hf).1
  · simp only [xgCopy, CTree.DecsIn, CForest.DecsIn_ofList, List.mem_map]
    rintro t ⟨f, hf, rfl⟩
    exact (CTree.DecsIn_mapLegs _ _ _).mpr (okL f hf).2
  · rw [dualWord_dualWord, hcw, hcl, List.map_append, List.map_append, hI, List.map_reverse, fresh.letters_px,
      ← dualWord_eq_map_flip]

include inv dat in
/-- **The graft at `Q_y` is a tree of the shore `R`** with listed decoders, reading the letters of its legs. -/
theorem BBBase.yg_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    (st.bbYg pl Kt).WF (Kt.strand true) letters ∧ (st.bbYg pl Kt).DecsIn (decs true) ∧
      (st.bbYg pl Kt).word (Kt.strand true) = st.legWord (st.bbYg pl Kt).legs := by
  have ok : ∀ f ∈ st.bbJ pl ++ st.bbI pl, f.2.WF (Kt.strand f.1) letters ∧ f.2.DecsIn (decs f.1) ∧
      f.2.legs.Nodup := fun f hf => by
    refine ⟨?_, ?_, dat.fringe_nodup inv f hf⟩ <;> rcases List.mem_append.mp hf with h | h
    · exact (inv.fringe_ok _ f h).2.1
    · exact (inv.fringe_ok _ f h).2.1
    · exact (inv.fringe_ok _ f h).2.2.2
    · exact (inv.fringe_ok _ f h).2.2.2
  have hz : (intervalLegs (st.bbJ pl) ++ pl.zpy).map st.ltr = intervalWord Kt (st.bbJ pl ++ st.bbI pl) := by
    have hJ : (intervalLegs (st.bbJ pl)).map st.ltr = fringeWord ((st.bbJ pl).map (toFringe Kt)) :=
      inv.intervalLegs_read (st.bbE₂ pl)
    rw [List.map_append, hJ, fresh.letters_py]
    show _ = (st.bbJ pl ++ st.bbI pl).flatMap fun f => f.2.word (Kt.strand f.1)
    rw [List.flatMap_append, ← fringeWord_map_toFringe, ← fringeWord_map_toFringe]
  exact ygTree_ok laws st.ltr _ _ _ ok hz fresh.letters_Ly

include inv dat in
/-- The corner of `x` at `e₁` is white: it lies on the face of `re₁`. -/
theorem BBBase.white_e₁ : st.black pl.e₁ = false := by
  have e : st.S.left pl.e₁ = facePerm st.S (st.bbRe₁ pl) := by
    show _ = st.S.left (st.S.right (st.S.right pl.e₁))
    rw [st.C.pairInvolutive]
  unfold OState.black
  rw [e, st.C.colourAtFace]
  exact dat.white_re₁ inv

include inv dat in
/-- The corner of `y` at `e₂` is white: it lies on the face of `re₂`. -/
theorem BBBase.white_e₂ : st.black (st.bbE₂ pl) = false := by
  have e : st.S.left (st.bbE₂ pl) = facePerm st.S (st.bbRe₂ pl) := by
    show _ = st.S.left (st.S.right (st.S.right (st.bbE₂ pl)))
    rw [st.C.pairInvolutive]
  unfold OState.black
  rw [e, st.C.colourAtFace]
  exact dat.white_re₂ inv

include inv in
/-- The grafts have no leaves. -/
theorem StateInv.bb_graft_leaves : (st.bbXg pl Kt).leaves = [] ∧ (st.bbYg pl Kt).leaves = [] := by
  have hl : ∀ f ∈ st.bbJ pl ++ st.bbI pl, f.2.leaves = [] := fun f hf =>
    (List.mem_append.mp hf).elim (fun h => (inv.fringe_ok _ f h).1) (fun h => (inv.fringe_ok _ f h).1)
  exact ⟨xgTree_leaves _ _ _ _ _ hl, ygTree_leaves Kt _ _ _ hl⟩

/-- The contour of a tree without leaves holds legs only. -/
theorem items_legs_of_leaves {t : CTree} (h : t.leaves = []) : ∀ x ∈ t.items, ∃ n, x = Sum.inl n := by
  intro x hx
  cases x with
  | inl n => exact ⟨n, rfl⟩
  | inr k =>
      have : k ∈ t.leaves := by
        rw [CTree.leaves_eq_items]
        exact List.mem_filterMap.mpr ⟨Sum.inr k, hx, rfl⟩
      rw [h] at this
      exact absurd this List.not_mem_nil

include inv in
/-- The corners of a record other than the black corner `x` do not read the name of `x`. -/
theorem StateInv.corners_off {x : D} (hx : st.black x = true) {ds : List D} (hxd : x ∉ ds) :
    Sum.inr (st.cname x) ∉ (ds.map st.cornerItems).flatten := by
  intro h
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
  unfold OState.cornerItems at hxl
  split_ifs at hxl with hb
  · have e : st.cname x = st.cname d := by simpa using hxl
    exact hxd (by rw [inv.cname_inj _ _ hx hb e]; exact hd)
  · rcases inv.seg_items d (by simpa using hb) _ hxl with ⟨n, hn⟩ | hn | hn
    · cases hn
    · exact (inv.cname_mark x hx).1 (Sum.inr.inj hn)
    · exact (inv.cname_mark x hx).2 (Sum.inr.inj hn)

end State

section StateX

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBXBig st pl)

include inv dat in
/-- **The contour of the tree of `x`**: its corners before `e₁`, its white corner at `e₁`, the leaf `P_x`, its white
corner at `h₂`. -/
theorem BBXBig.itemsX : pl.Tx.items = (pl.dsX.map st.cornerItems).flatten ++ st.seg pl.e₁ ++
    [Sum.inr (st.cname (st.bbRe₂ pl))] ++ st.seg (st.bbH₂ pl) := by
  rw [inv.items _ dat.memX]
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, OState.cornerItems, dat.white_e₁ inv, dat.black_re₂ inv, dat.white_h₂ inv, ↓reduceIte,
    Bool.false_eq_true, List.append_assoc]

include inv dat in
/-- **The contour of the tree of `x` after the move**: the graft at `P_x` in place of its leaf. -/
theorem BBXBig.itemsX' : (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).items =
    (pl.dsX.map st.cornerItems).flatten ++ st.seg pl.e₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := nodup_root_tail3 (dat.cycX inv).nodup
  have off₁ : Sum.inr (st.cname (st.bbRe₂ pl)) ∉ (pl.dsX.map st.cornerItems).flatten :=
    inv.corners_off (dat.black_re₂ inv) fun h => (n₈ _ h).2.1 rfl
  have segOff : ∀ {d : D}, st.black d = false → Sum.inr (st.cname (st.bbRe₂ pl)) ∉ st.seg d := fun hd h => by
    rcases inv.seg_items _ hd _ h with ⟨n, hn⟩ | hn | hn
    · cases hn
    · exact (inv.cname_mark _ (dat.black_re₂ inv)).1 (Sum.inr.inj hn)
    · exact (inv.cname_mark _ (dat.black_re₂ inv)).2 (Sum.inr.inj hn)
  have k₁ : ∀ i ∈ (pl.dsX.map st.cornerItems).flatten, i ≠ Sum.inr (st.cname (st.bbRe₂ pl)) := fun i hi e =>
    off₁ (e ▸ hi)
  have k₂ : ∀ {d : D}, st.black d = false → ∀ i ∈ st.seg d, i ≠ Sum.inr (st.cname (st.bbRe₂ pl)) :=
    fun hd i hi e => segOff hd (e ▸ hi)
  rw [CTree.items_substAt, dat.itemsX inv, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    flatMap_replace_of_not_mem _ _ _ k₁, flatMap_replace_of_not_mem _ _ _ (k₂ (dat.white_e₁ inv)),
    flatMap_replace_of_not_mem _ _ _ (k₂ (dat.white_h₂ inv)), List.flatMap_cons, ite_eq_left rfl, List.flatMap_nil,
    List.append_nil]

end StateX

section StateY

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBYBig st pl)

include inv dat in
/-- **The contour of the tree of `y`**: its corners before `e₂`, its white corner at `e₂`, the leaf `Q_y`, its white
corner at `h₁`. -/
theorem BBYBig.itemsY : pl.Ty.items = (pl.dsY.map st.cornerItems).flatten ++ st.seg (st.bbE₂ pl) ++
    [Sum.inr (st.cname (st.bbRe₁ pl))] ++ st.seg (st.bbH₁ pl) := by
  rw [inv.items _ dat.memY]
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, OState.cornerItems, dat.white_e₂ inv, dat.black_re₁ inv, dat.white_h₁ inv, ↓reduceIte,
    Bool.false_eq_true, List.append_assoc]

include inv dat in
/-- **The contour of the tree of `y` after the move**: the graft at `Q_y` in place of its leaf. -/
theorem BBYBig.itemsY' : (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items =
    (pl.dsY.map st.cornerItems).flatten ++ st.seg (st.bbE₂ pl) ++ (st.bbYg pl Kt).items ++ st.seg (st.bbH₁ pl) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := nodup_root_tail3 (dat.cycY inv).nodup
  have off₁ : Sum.inr (st.cname (st.bbRe₁ pl)) ∉ (pl.dsY.map st.cornerItems).flatten :=
    inv.corners_off (dat.black_re₁ inv) fun h => (n₈ _ h).2.1 rfl
  have segOff : ∀ {d : D}, st.black d = false → Sum.inr (st.cname (st.bbRe₁ pl)) ∉ st.seg d := fun hd h => by
    rcases inv.seg_items _ hd _ h with ⟨n, hn⟩ | hn | hn
    · cases hn
    · exact (inv.cname_mark _ (dat.black_re₁ inv)).1 (Sum.inr.inj hn)
    · exact (inv.cname_mark _ (dat.black_re₁ inv)).2 (Sum.inr.inj hn)
  have k₁ : ∀ i ∈ (pl.dsY.map st.cornerItems).flatten, i ≠ Sum.inr (st.cname (st.bbRe₁ pl)) := fun i hi e =>
    off₁ (e ▸ hi)
  have k₂ : ∀ {d : D}, st.black d = false → ∀ i ∈ st.seg d, i ≠ Sum.inr (st.cname (st.bbRe₁ pl)) :=
    fun hd i hi e => segOff hd (e ▸ hi)
  rw [CTree.items_substAt, dat.itemsY inv, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    flatMap_replace_of_not_mem _ _ _ k₁, flatMap_replace_of_not_mem _ _ _ (k₂ (dat.white_e₂ inv)),
    flatMap_replace_of_not_mem _ _ _ (k₂ (dat.white_h₁ inv)), List.flatMap_cons, ite_eq_left rfl, List.flatMap_nil,
    List.append_nil]

end StateY

section StateCore

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBCore st pl)

include inv dat in
/-- With fresh names and the kit laws, the grafted tree at `y` is well formed with its decoders in
    range. -/
theorem BBFresh.yg_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    (st.bbYg pl Kt).WF (Kt.strand true) letters ∧ (st.bbYg pl Kt).DecsIn (decs true) ∧
      (st.bbYg pl Kt).word (Kt.strand true) = st.legWord (st.bbYg pl Kt).legs :=
  dat.toBase.yg_ok inv laws fresh

include inv dat in
/-- The first bigon dart is white. -/
theorem BBCore.white_e₁ : st.black pl.e₁ = false := dat.toBase.white_e₁ inv

include inv dat in
/-- The second bigon dart is white. -/
theorem BBCore.white_e₂ : st.black (st.bbE₂ pl) = false := dat.toBase.white_e₂ inv

include inv dat in
/-- The items of the tree at `x` are its corner items, the segment of the first bigon dart, the
    re-entry leaf and the hinge segment. -/
theorem BBCore.itemsX : pl.Tx.items = (pl.dsX.map st.cornerItems).flatten ++ st.seg pl.e₁ ++
    [Sum.inr (st.cname (st.bbRe₂ pl))] ++ st.seg (st.bbH₂ pl) := dat.toXBig.itemsX inv

include inv dat in
/-- The items of the tree at `y` are its corner items, the segment of the second bigon dart, the
    re-entry leaf and the hinge segment. -/
theorem BBCore.itemsY : pl.Ty.items = (pl.dsY.map st.cornerItems).flatten ++ st.seg (st.bbE₂ pl) ++
    [Sum.inr (st.cname (st.bbRe₁ pl))] ++ st.seg (st.bbH₁ pl) := dat.toYBig.itemsY inv

include inv dat in
/-- After grafting at `x`, the re-entry leaf is replaced by the items of the grafted tree. -/
theorem BBCore.itemsX' : (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).items =
    (pl.dsX.map st.cornerItems).flatten ++ st.seg pl.e₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) :=
  dat.toXBig.itemsX' inv

include inv dat in
/-- After grafting at `y`, the re-entry leaf is replaced by the items of the grafted tree. -/
theorem BBCore.itemsY' : (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items =
    (pl.dsY.map st.cornerItems).flatten ++ st.seg (st.bbE₂ pl) ++ (st.bbYg pl Kt).items ++ st.seg (st.bbH₁ pl) :=
  dat.toYBig.itemsY' inv

end StateCore

/-! ### The trees after the move -/

/-- The contents of the corners after a black bigon, read at the original addresses. -/
def OState.bbCornerItems (st : OState D) (pl : BBPlan D) (Kt : OpenKit) (x : D) : List Item :=
  if st.black x then [Sum.inr (st.cname x)] else st.bbSeg pl Kt x

/-- Away from the two merged white corners the contents of the corners are kept. -/
theorem OState.bbCornerItems_off (st : OState D) (pl : BBPlan D) (Kt : OpenKit) {x : D} (h₁ : x ≠ st.bbH₁ pl)
    (h₂ : x ≠ st.bbH₂ pl) : st.bbCornerItems pl Kt x = st.cornerItems x := by
  unfold OState.bbCornerItems OState.cornerItems OState.bbSeg
  rw [Function.update_of_ne h₂, Function.update_of_ne h₁]

/-- **The flatMap of a contour that replaces only the leaf `k` by nothing is a sublist.** -/
theorem flatMap_erase_sublist (k : ℕ) : ∀ l : List ℕ, (l.flatMap fun j => if j = k then [] else [j]).Sublist l
  | [] => List.Sublist.slnil
  | j :: l => by
      rw [List.flatMap_cons]
      split_ifs
      · exact (flatMap_erase_sublist k l).cons j
      · exact (flatMap_erase_sublist k l).cons_cons j

section NextBase

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBBase st pl)
  {K : OpenCut st.S st.C} {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat in
/-- **The white corners after the move hold legs and marks only.** -/
theorem BBBase.bb_seg_items :
    ∀ e, (st.bbNextG pl Kt K ws ps om).black e = false → ∀ x ∈ (st.bbNextG pl Kt K ws ps om).seg e,
      (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro e he x hx
  rw [OState.bbNextG, OState.onCut_black] at he
  change x ∈ st.bbSeg pl Kt (K.flag e) at hx
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl)
  by_cases h₂ : K.flag e = st.bbH₂ pl
  · rw [h₂] at hx
    unfold OState.bbSeg at hx
    rw [Function.update_self] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact inv.seg_items _ (dat.white_e₁ inv) x hx
      · exact .inl (items_legs_of_leaves lx x hx)
    · exact inv.seg_items _ (dat.white_h₂ inv) x hx
  by_cases h₁ : K.flag e = st.bbH₁ pl
  · rw [h₁] at hx
    unfold OState.bbSeg at hx
    rw [Function.update_of_ne (dat.h_ne inv), Function.update_self] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact inv.seg_items _ (dat.white_e₂ inv) x hx
      · exact .inl (items_legs_of_leaves ly x hx)
    · exact inv.seg_items _ (dat.white_h₁ inv) x hx
  · unfold OState.bbSeg at hx
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁] at hx
    exact inv.seg_items _ he x hx

end NextBase

section NextX

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBXBig st pl)

include inv dat in
/-- **The contour of the tree of `x` after the move** reads the corners of `x` after the move. -/
theorem BBXBig.items_x' : (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).items =
    ((pl.dsX ++ [st.bbH₂ pl]).map (st.bbCornerItems pl Kt)).flatten := by
  obtain ⟨-, -, -, -, -, -, -, n₈⟩ := nodup_root_tail3 (dat.cycX inv).nodup
  have hmap : pl.dsX.map (st.bbCornerItems pl Kt) = pl.dsX.map st.cornerItems :=
    List.map_congr_left fun d hd' => st.bbCornerItems_off pl Kt
      (fun e => by
        have s := dat.shore_x inv (List.mem_cons_of_mem _ (List.mem_append_left _ hd'))
        rw [e, dat.shore_h₁] at s
        exact absurd s (by decide)) (n₈ d hd').2.2
  have hh₂ : st.bbCornerItems pl Kt (st.bbH₂ pl) =
      st.seg pl.e₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) := by
    unfold OState.bbCornerItems OState.bbSeg
    rw [dat.white_h₂ inv]
    simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
  rw [dat.itemsX' inv, List.map_append, List.flatten_append, hmap, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, hh₂]
  simp only [List.append_assoc]

include inv dat in
/-- **The tree of `x` after the move is well formed**, reads the letters of its legs and has listed decoders. -/
theorem BBXBig.tree_ok_x' (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).WF (Kt.strand false) letters ∧
      (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).word (Kt.strand false) =
        st.legWord (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).legs ∧
      (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).DecsIn (decs false) := by
  obtain ⟨hwf, hword, hdec⟩ := inv.tree_ok _ dat.memX
  change pl.Tx.WF (Kt.strand (st.C.shore (st.bbRx pl))) letters at hwf
  change pl.Tx.word (Kt.strand (st.C.shore (st.bbRx pl))) = st.legWord pl.Tx.legs at hword
  change pl.Tx.DecsIn (decs (st.C.shore (st.bbRx pl))) at hdec
  rw [dat.shore_rx inv] at hwf hword hdec
  obtain ⟨xw, xd, xr⟩ := fresh.xg_ok inv laws
  exact ⟨CTree.WF_substAt _ xw _ hwf, CTree.wordLegs_substAt st.ltr _ xr _ hwf hword,
    CTree.DecsIn_substAt _ _ xd _ hdec⟩

end NextX

section NextY

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBYBig st pl)

include inv dat in
/-- **The contour of the tree of `y` after the move** reads the corners of `y` after the move. -/
theorem BBYBig.items_y' : (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items =
    ((pl.dsY ++ [st.bbH₁ pl]).map (st.bbCornerItems pl Kt)).flatten := by
  obtain ⟨-, -, -, -, -, -, -, n₈⟩ := nodup_root_tail3 (dat.cycY inv).nodup
  have hmap : pl.dsY.map (st.bbCornerItems pl Kt) = pl.dsY.map st.cornerItems :=
    List.map_congr_left fun d hd' => st.bbCornerItems_off pl Kt (n₈ d hd').2.2
      (fun e => by
        have s := dat.shore_y inv (List.mem_cons_of_mem _ (List.mem_append_left _ hd'))
        rw [e, dat.shore_h₂ inv] at s
        exact absurd s (by decide))
  have hh₁ : st.bbCornerItems pl Kt (st.bbH₁ pl) =
      st.seg (st.bbE₂ pl) ++ (st.bbYg pl Kt).items ++ st.seg (st.bbH₁ pl) := by
    unfold OState.bbCornerItems OState.bbSeg
    rw [dat.white_h₁ inv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Function.update_of_ne (dat.h_ne inv), Function.update_self]
  rw [dat.itemsY' inv, List.map_append, List.flatten_append, hmap, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, hh₁]
  simp only [List.append_assoc]

include inv dat in
/-- **The tree of `y` after the move is well formed**, reads the letters of its legs and has listed decoders. -/
theorem BBYBig.tree_ok_y' (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).WF (Kt.strand true) letters ∧
      (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).word (Kt.strand true) =
        st.legWord (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).legs ∧
      (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).DecsIn (decs true) := by
  obtain ⟨hwf, hword, hdec⟩ := inv.tree_ok _ dat.memY
  change pl.Ty.WF (Kt.strand (st.C.shore (st.bbRy pl))) letters at hwf
  change pl.Ty.word (Kt.strand (st.C.shore (st.bbRy pl))) = st.legWord pl.Ty.legs at hword
  change pl.Ty.DecsIn (decs (st.C.shore (st.bbRy pl))) at hdec
  rw [dat.shore_ry] at hwf hword hdec
  obtain ⟨yw, yd, yr⟩ := dat.yg_ok inv laws fresh
  exact ⟨CTree.WF_substAt _ yw _ hwf, CTree.wordLegs_substAt st.ltr _ yr _ hwf hword,
    CTree.DecsIn_substAt _ _ yd _ hdec⟩

include inv dat in
/-- The tree of `y` after the move carries the marks of the tree of `y`, so none: `y` lies on the shore `R`. -/
theorem BBYBig.marks_y' (hm : Sum.inr markOne ∈ (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items ∨
      Sum.inr markTwo ∈ (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items) :
    st.C.shore (st.bbRy pl) = false := by
  obtain ⟨-, ly⟩ := inv.bb_graft_leaves (pl := pl)
  have sub : ∀ m, Sum.inr m ∈ (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).items →
      Sum.inr m ∈ pl.Ty.items := by
    intro m hm'
    rw [dat.itemsY' inv] at hm'
    rw [dat.itemsY inv]
    simp only [List.mem_append] at hm' ⊢
    rcases hm' with ((h' | h') | h') | h'
    · exact .inl (.inl (.inl h'))
    · exact .inl (.inl (.inr h'))
    · obtain ⟨n, hn⟩ := items_legs_of_leaves ly _ h'
      cases hn
    · exact .inr h'
  exact inv.marks_left _ dat.memY (hm.imp (sub _) (sub _))

end NextY

section NextEnds

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {recX recY : VRec D}
  (dat : BBEnds st pl recX recY)

include inv dat in
/-- **The contours of the other records** read their corners after the move. -/
theorem BBEnds.items_rest {v : VRec D} (hv : v ∈ pl.restV) :
    v.tree.items = (v.ds.map (st.bbCornerItems pl Kt)).flatten := by
  have hr : ∀ z ∈ v.root :: v.ds, z ∈ pl.restV.flatMap fun v => v.root :: v.ds := fun z hz =>
    List.mem_flatMap.mpr ⟨_, hv, hz⟩
  have hmap : v.ds.map (st.bbCornerItems pl Kt) = v.ds.map st.cornerItems :=
    List.map_congr_left fun d hd => st.bbCornerItems_off pl Kt
      (fun e => dat.rest_apart inv (List.mem_append_right _ (e ▸ dat.h₁_mem inv)) (hr d (List.mem_cons_of_mem _ hd)))
      (fun e => dat.rest_apart inv (List.mem_append_left _ (e ▸ dat.h₂_mem inv)) (hr d (List.mem_cons_of_mem _ hd)))
  rw [hmap]
  exact inv.items _ (dat.memRest hv)

end NextEnds

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K) {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

/-- The contents of the corners after the move, read at the original addresses. -/
theorem OState.bbNext_cornerItems (e : K.Dart) :
    (st.bbNextG pl Kt K ws ps om).cornerItems e = st.bbCornerItems pl Kt (K.flag e) :=
  OState.onCut_cornerItems st K (st.bbDataG pl Kt K ws ps om) e

include inv dat hK in
/-- **A record after the move**, read at the original addresses, is `x` or `y` with the grafts or an other record. -/
theorem BBCore.bb_vert_cases {v : VRec K.Dart}
    (hv : v ∈ (st.bbNextG pl Kt K ws ps om).verts) :
    (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈
      st.bbX' pl Kt :: st.bbY' pl Kt :: pl.restV := by
  have hv' : (⟨K.flag v.root, v.ds.map K.flag, v.tree⟩ : VRec D) ∈
      (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts := List.mem_map_of_mem hv
  rwa [dat.frameD_verts inv hK] at hv'

include inv dat hK in
/-- **The contours of the trees after the move read the corners after the move.** -/
theorem BBCore.bb_items : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    v.tree.items = (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten := by
  intro v hv
  have hds : (v.ds.map (st.bbNextG pl Kt K ws ps om).cornerItems).flatten =
      ((v.ds.map K.flag).map (st.bbCornerItems pl Kt)).flatten := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => OState.bbNext_cornerItems e
  rw [hds]
  rcases List.mem_cons.mp (dat.bb_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    obtain ⟨-, hd, ht⟩ := h
    rw [hd, ht]
    exact dat.toXBig.items_x' inv
  rcases List.mem_cons.mp h with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨-, hd, ht⟩ := h
    rw [hd, ht]
    exact dat.toYBig.items_y' inv
  · exact dat.toEnds.items_rest inv h

include inv dat in
/-- After the black-black move, every item of a white segment is a leg or a mark. -/
theorem BBCore.bb_seg_items :
    ∀ e, (st.bbNextG pl Kt K ws ps om).black e = false → ∀ x ∈ (st.bbNextG pl Kt K ws ps om).seg e,
      (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo :=
  dat.toBase.bb_seg_items inv

include inv dat hK in
/-- **The trees after the move are well formed**, read the letters of their legs and have listed decoders. -/
theorem BBCore.bb_tree_ok (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
      v.tree.WF (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) letters ∧
      v.tree.word (Kt.strand ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) =
        (st.bbNextG pl Kt K ws ps om).legWord v.tree.legs ∧
      v.tree.DecsIn (decs ((st.bbNextG pl Kt K ws ps om).C.shore v.root)) := by
  intro v hv
  have hs : (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) :=
    K.shore v.root
  have hl : (st.bbNextG pl Kt K ws ps om).legWord = st.legWord := rfl
  rw [hs, hl]
  rcases List.mem_cons.mp (dat.bb_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    obtain ⟨hr, -, ht⟩ := h
    rw [hr, ht, dat.shore_rx inv]
    exact dat.toXBig.tree_ok_x' inv laws fresh
  rcases List.mem_cons.mp h with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨hr, -, ht⟩ := h
    rw [hr, ht, dat.shore_ry]
    exact dat.toYBig.tree_ok_y' inv laws fresh
  · exact inv.tree_ok _ (dat.memRest h)

include inv dat hK in
/-- The trees after the move, read at the original addresses, are those of the frame after the move. -/
theorem BBCore.bb_trees {β : Type} (g : CTree → List β) :
    (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) =
      g (st.bbX' pl Kt).tree ++ (g (st.bbY' pl Kt).tree ++ pl.restV.flatMap fun v => g v.tree) := by
  have e : (st.frameD K (st.bbDataG pl Kt K ws ps om)).verts.flatMap (fun v => g v.tree) =
      (st.bbNextG pl Kt K ws ps om).verts.flatMap (fun v => g v.tree) := by
    show ((st.bbNextG pl Kt K ws ps om).verts.map fun v => (⟨K.flag v.root, v.ds.map K.flag,
      v.tree⟩ : VRec D)).flatMap (fun v => g v.tree) = _
    rw [List.flatMap_map]
  rw [← e, dat.frameD_verts inv hK]
  simp only [List.flatMap_cons]

include inv dat hK in
/-- **The leaves of the trees after the move are distinct**: they are the old leaves without the two corner names. -/
theorem BBCore.bb_leaves_nodup :
    ((st.bbNextG pl Kt K ws ps om).verts.flatMap fun v => v.tree.leaves).Nodup := by
  rw [dat.bb_trees inv hK CTree.leaves]
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  simp only [List.flatMap_cons] at h
  obtain ⟨lx, ly⟩ := inv.bb_graft_leaves (pl := pl)
  refine List.Sublist.nodup ?_ h
  simp only [OState.bbX', OState.bbY', CTree.leaves_substAt, lx, ly]
  exact (flatMap_erase_sublist _ _).append ((flatMap_erase_sublist _ _).append (List.Sublist.refl _))

include inv dat hK in
/-- The trees after the move carrying a mark lie on the shore `L`. -/
theorem BBCore.bb_marks_left : ∀ v ∈ (st.bbNextG pl Kt K ws ps om).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) →
      (st.bbNextG pl Kt K ws ps om).C.shore v.root = false := by
  intro v hv hm
  rw [show (st.bbNextG pl Kt K ws ps om).C.shore v.root = st.C.shore (K.flag v.root) from K.shore v.root]
  rcases List.mem_cons.mp (dat.bb_vert_cases inv hK hv) with h | h
  · simp only [OState.bbX', VRec.mk.injEq] at h
    rw [h.1]
    exact dat.shore_rx inv
  rcases List.mem_cons.mp h with h | h
  · simp only [OState.bbY', VRec.mk.injEq] at h
    obtain ⟨hr, -, ht⟩ := h
    rw [ht] at hm
    rw [hr]
    exact dat.toYBig.marks_y' inv hm
  · exact inv.marks_left _ (dat.memRest h) hm

include inv in
/-- **The summed legs after the move are distinct.** -/
theorem BBFresh.legs_nodup (fresh : BBFresh Kt st pl) : (st.legs ++ pl.fresh).Nodup := by
  have h := fresh.nodup
  have e : intervalLegs (st.bbJ pl) ++ intervalLegs (st.bbI pl) ++ pl.zpx ++ pl.zpy ++ pl.zLx ++ pl.zLy =
      (intervalLegs (st.bbJ pl) ++ intervalLegs (st.bbI pl)) ++ pl.fresh := by
    simp only [BBPlan.fresh, List.append_assoc]
  rw [e] at h
  exact List.nodup_append.mpr ⟨inv.legs_nodup, (List.nodup_append.mp h).2.1,
    fun a ha b hb e => fresh.fresh a ha (by rw [e]; exact hb)⟩

include inv dat hK in
/-- **The legs of the trees after the move are the summed legs**: the old legs and the new legs. -/
theorem BBCore.bb_legs_obj (fresh : BBFresh Kt st pl)
    (hps : treePieces ps = treePieces st.pieces) :
    (st.bbNextG pl Kt K ws ps om).objLegs.Perm (st.bbNextG pl Kt K ws ps om).legs := by
  have survB : ∀ x ∈ pl.restB.flatten, ∃ e, K.flag e = x := fun x hx => by
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    exact dat.surv_restB inv hK hL hxL
  have hnew : (st.bbNextG pl Kt K ws ps om).objLegs = ((pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).legs ++
      ((pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).legs ++ pl.restV.flatMap fun v => v.tree.legs)) ++
      pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) ++ (treePieces st.pieces).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [dat.bb_trees inv hK CTree.legs]
    have hf : (st.bbNextG pl Kt K ws ps om).blacks.flatten.flatMap
        (fun e => (st.bbNextG pl Kt K ws ps om).deco.fringeLegs e) =
        pl.restB.flatten.flatMap (fun e => st.deco.fringeLegs e) := by
      change ((pl.restB.map (pullList K.flag)).flatten.flatMap
        (fun e => st.deco.fringeLegs (K.flag e))) = _
      rw [flatten_map_pullList]
      conv_rhs => rw [← pullList_map_of_surv K.flag survB]
      rw [List.flatMap_map]
    have hp : (treePieces (st.bbNextG pl Kt K ws ps om).pieces).flatMap CTree.legs =
        (treePieces st.pieces).flatMap CTree.legs := by
      change (treePieces (ps.map (Piece.pullTo K.flag))).flatMap CTree.legs = _
      rw [treePieces_map_pullTo, hps]
    rw [hf, hp]
    rfl
  have hold : st.objLegs = (pl.Tx.legs ++ (pl.Ty.legs ++ pl.restV.flatMap fun v => v.tree.legs)) ++
      (intervalLegs (st.bbI pl) ++ (intervalLegs (st.bbJ pl) ++
        pl.restB.flatten.flatMap fun e => st.deco.fringeLegs e)) ++ (treePieces st.pieces).flatMap CTree.legs := by
    unfold OState.objLegs
    rw [dat.verts, dat.blacks]
    simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.nil_append]
    rfl
  have il : ∀ t : CTree, t.legs = itemLegs t.items := CTree.legs_eq_items
  have hk : ∀ k, itemLegs [Sum.inr k] = [] := fun _ => rfl
  have tx : pl.Tx.legs = itemLegs (pl.dsX.map st.cornerItems).flatten ++ itemLegs (st.seg pl.e₁) ++
      itemLegs (st.seg (st.bbH₂ pl)) := by
    rw [il, dat.itemsX inv]
    simp only [itemLegs_append, hk, List.append_nil]
  have ty : pl.Ty.legs = itemLegs (pl.dsY.map st.cornerItems).flatten ++ itemLegs (st.seg (st.bbE₂ pl)) ++
      itemLegs (st.seg (st.bbH₁ pl)) := by
    rw [il, dat.itemsY inv]
    simp only [itemLegs_append, hk, List.append_nil]
  have lx : (pl.Tx.substAt (st.cname (st.bbRe₂ pl)) (st.bbXg pl Kt)).legs =
      itemLegs (pl.dsX.map st.cornerItems).flatten ++ itemLegs (st.seg pl.e₁) ++ (st.bbXg pl Kt).legs ++
        itemLegs (st.seg (st.bbH₂ pl)) := by
    rw [il, dat.itemsX' inv, itemLegs_append, itemLegs_append, itemLegs_append, ← il]
  have ly : (pl.Ty.substAt (st.cname (st.bbRe₁ pl)) (st.bbYg pl Kt)).legs =
      itemLegs (pl.dsY.map st.cornerItems).flatten ++ itemLegs (st.seg (st.bbE₂ pl)) ++ (st.bbYg pl Kt).legs ++
        itemLegs (st.seg (st.bbH₁ pl)) := by
    rw [il, dat.itemsY' inv, itemLegs_append, itemLegs_append, itemLegs_append, ← il]
  have hperm : (st.bbNextG pl Kt K ws ps om).objLegs.Perm (st.objLegs ++ pl.fresh) := by
    rw [hnew, hold, lx, ly, tx, ty, fresh.xg_legs, fresh.yg_legs inv dat]
    refine List.perm_iff_count.mpr fun n => ?_
    simp only [List.count_append, List.count_reverse, BBPlan.fresh]
    omega
  exact hperm.trans (inv.legs_obj.append_right _)

end Next

end SymPlGH.Decision.Even.Open
