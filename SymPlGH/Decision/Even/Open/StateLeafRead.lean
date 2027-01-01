module

public import SymPlGH.Decision.Even.Open.StateLeafStep

/-!
# The names, the legs and the readings around the move of a folded white petal

Lemma 14.11 (the unshaded leaf with repeated host), on the open state, with
the data of the move (`LeafData`):

* the names of the corners `P_i`, `P_j` and of the corner of `u` (`LeafData.names_ne`, `LeafData.corners_perm`,
  `LeafData.nj_mem`);
* the trees of the interval (`LeafData.interval_ok`, `LeafData.intervalWord_eq`) and the legs the move removes: the two
  sides of the stack of `P_i` and the legs of the interval, distinct legs of the state (`LeafData.del_nodup`,
  `LeafData.del_legs`, `LeafData.legs_perm`);
* the readings: the faces other than the face beyond the stem of `P_i` read as before the move, that face reads the
  renamed interval and the legs of the decoder where it read the second sides of the stack
  (`StateInv.lpReading_same`, `LeafData.reading_beyond`), no other face reads the second sides of the stack
  (`LeafData.reading_off_beyond`), and no face other than the petal reads a leg of the petal
  (`LeafData.reading_off_petal`);
* the map reading the term on the legs after the move (`OState.lpCompose_apply`), and the frame after the move at the
  original addresses (`LeafData.frameD_whites`, `LeafData.frameD_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The names -/

section Names

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)

include inv dat in
/-- The names of `P_i`, of the corner of `u` and of `P_j` are distinct. -/
theorem LeafData.names_ne : st.cname (st.lpKi pl) ≠ st.cname pl.d ∧ st.cname (st.lpR₂ pl) ≠ st.cname (st.lpKi pl) ∧
    st.cname (st.lpR₂ pl) ≠ st.cname pl.d := by
  have hnd := (dat.cyc_h inv).nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hkd : st.lpKi pl ≠ pl.d := fun e => by
    have h := dat.shore_ki inv
    rw [e] at h
    exact st.lp_shore_ne pl h
  have hrd : st.lpR₂ pl ≠ pl.d := fun e => st.lp_shore_ne pl (by rw [e])
  refine ⟨fun e => hkd (inv.cname_inj _ _ (dat.black_ki inv) (dat.black_d inv) e),
    fun e => hnd.1.2.1 (inv.cname_inj _ _ (dat.black_r₂ inv) (dat.black_ki inv) e),
    fun e => hrd (inv.cname_inj _ _ (dat.black_r₂ inv) (dat.black_d inv) e)⟩

include inv dat in
/-- **The corner names before the move**: those of `P_i` and of `u`, and the rest. -/
theorem LeafData.corners_perm : st.corners.Perm ([st.cname (st.lpKi pl), st.cname pl.d] ++
    ((st.corners.erase (st.cname (st.lpKi pl))).erase (st.cname pl.d))) := by
  have h₁ := inv.cname_mem_corners (dat.black_ki inv)
  have h₂ : st.cname pl.d ∈ st.corners.erase (st.cname (st.lpKi pl)) :=
    (List.mem_erase_of_ne (dat.names_ne inv).1.symm).mpr (inv.cname_mem_corners (dat.black_d inv))
  exact (List.perm_cons_erase h₁).trans ((List.perm_cons_erase h₂).cons _)

include inv dat in
/-- The name of `P_j` stays a corner name after the move. -/
theorem LeafData.nj_mem : st.cname (st.lpR₂ pl) ∈ (st.corners.erase (st.cname (st.lpKi pl))).erase (st.cname pl.d) :=
  (List.mem_erase_of_ne (dat.names_ne inv).2.2).mpr ((List.mem_erase_of_ne (dat.names_ne inv).2.1).mpr
    (inv.cname_mem_corners (dat.black_r₂ inv)))

include inv dat in
/-- **The dimensions of the sides of the stack of `P_i`**: the first sides read the dual of its word, the second sides
its word. -/
theorem LeafData.dims_ab : (stackFirst pl.ps).map (fun m => (st.ltr m).1) = ((stackWord pl.ps).map Prod.fst).reverse ∧
    (stackSecond pl.ps).map (fun m => (st.ltr m).1) = (stackWord pl.ps).map Prod.fst := by
  obtain ⟨-, hr⟩ := inv.stack_first dat.mem_h
  obtain ⟨h₁, h₂⟩ := stack_sides_read hr
  refine ⟨?_, ?_⟩
  · rw [← map_fst_dualWord, ← h₁, List.map_map]
    rfl
  · rw [← h₂, List.map_map]
    rfl

include dat in
/-- The new names of the interval have the dimensions of its word. -/
theorem LeafData.dims_y' : pl.y'.map (fun m => (st.ltr m).1) = (intervalWord Kt (st.lpInterval pl)).map Prod.fst := by
  rw [← dat.letters_y]
  simp only [OState.legWord, List.map_map]
  rfl

end Names

/-! ### The interval and the legs removed by the move -/

/-- The legs of the interval: the fringe legs of `right d`, the legs of the tree of `u`, the fringe legs of
`left d`. -/
theorem OState.lpInterval_legs (st : OState D) (pl : LeafPlan D) : intervalLegs (st.lpInterval pl) =
    st.deco.fringeLegs (st.S.right pl.d) ++ (pl.Tu.legs ++ st.deco.fringeLegs (st.S.left pl.d)) := by
  simp only [OState.lpInterval, intervalLegs, List.flatMap_append, List.flatMap_cons, Deco.fringeLegs, OState.deco]

/-- The legs of the tree of the hub before the move: the sides of the stack, then the other children. -/
theorem OState.lpH_legs (st : OState D) (pl : LeafPlan D) :
    (st.lpH pl).tree.legs = (stackFirst pl.ps ++ stackSecond pl.ps) ++ (CForest.ofList pl.Th).legs := by
  simp only [OState.lpH, CTree.legs, CForest.ofList, CForest.legs, legs_stackOn_leaf]

/-- The second sides of the stack are legs of the tree of the hub. -/
theorem OState.lp_second_mem_H (st : OState D) (pl : LeafPlan D) {m : ℕ} (hm : m ∈ stackSecond pl.ps) :
    m ∈ (st.lpH pl).tree.legs := by
  rw [OState.lpH_legs]
  exact List.mem_append_left _ (List.mem_append_right _ hm)

/-- The legs off the stack of `P_i` and off the interval. -/
def OState.lpOthers (st : OState D) (pl : LeafPlan D) : List ℕ :=
  st.legs.filter fun m => m ∉ stackFirst pl.ps ++ stackSecond pl.ps ++ intervalLegs (st.lpInterval pl)

section Interval

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)

include inv dat in
/-- **The trees of the interval**: the fringes of `right d` and of `left d` and the tree of `u`, without leaves, well
formed, reading the words of their legs, with the listed decoders of their shores. -/
theorem LeafData.interval_ok : ∀ f ∈ st.lpInterval pl, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧
    f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧ f.2.DecsIn (decs f.1) := by
  intro f hf
  unfold OState.lpInterval at hf
  rcases List.mem_append.mp hf with h | h
  · exact inv.fringe_ok _ f h
  · rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨hwf, hword, hdecs⟩ := inv.tree_ok _ dat.memU
      exact ⟨(dat.u_legs inv).2, hwf, hword, hdecs⟩
    · exact inv.fringe_ok _ f h

include inv dat in
/-- The interval word reads the letters of the legs of the interval. -/
theorem LeafData.intervalWord_eq :
    intervalWord Kt (st.lpInterval pl) = st.legWord (intervalLegs (st.lpInterval pl)) := by
  unfold intervalWord intervalLegs OState.legWord
  rw [List.map_flatMap]
  exact List.flatMap_congr fun f hf => (dat.interval_ok inv f hf).2.2.1

include inv dat in
/-- **The legs of the interval have the dimensions of its word.** -/
theorem LeafData.dims_y : (intervalLegs (st.lpInterval pl)).map (fun m => (st.ltr m).1) =
    (intervalWord Kt (st.lpInterval pl)).map Prod.fst := by
  rw [dat.intervalWord_eq inv]
  simp only [OState.legWord, List.map_map]
  rfl

include dat in
/-- The edges of `u` are darts of black faces. -/
theorem LeafData.edges_black : st.S.right pl.d ∈ st.blacks.flatten ∧ st.S.left pl.d ∈ st.blacks.flatten :=
  ⟨List.mem_flatten.mpr ⟨_, dat.memF, List.mem_cons_self⟩,
    List.mem_flatten.mpr ⟨_, dat.memF, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

include inv dat in
/-- The legs of the interval are legs of the state. -/
theorem LeafData.interval_legs : ∀ m ∈ intervalLegs (st.lpInterval pl), m ∈ st.legs := by
  intro m hm
  rw [OState.lpInterval_legs] at hm
  rcases List.mem_append.mp hm with h | h
  · exact inv.fringe_legs dat.edges_black.1 m h
  · rcases List.mem_append.mp h with h | h
    · exact inv.tree_legs dat.memU m h
    · exact inv.fringe_legs dat.edges_black.2 m h

include inv dat in
/-- **The legs removed by the move are distinct**: the second sides, the first sides of the stack of `P_i` and the
legs of the interval. -/
theorem LeafData.del_nodup :
    (stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl))).Nodup := by
  have nd : st.objLegs.Nodup := inv.legs_obj.nodup_iff.mpr inv.legs_nodup
  rw [List.nodup_iff_count_le_one] at nd ⊢
  intro m
  have h := nd m
  unfold OState.objLegs at h
  rw [dat.verts, dat.blacks] at h
  simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.flatMap_append, List.count_append,
    OState.lpH_legs, OState.lpU] at h
  rw [OState.lpInterval_legs]
  simp only [List.count_append]
  omega

include inv dat in
/-- The legs removed by the move are legs of the state. -/
theorem LeafData.del_legs : ∀ m ∈ stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl)),
    m ∈ st.legs := by
  intro m hm
  have hH : ∀ m ∈ stackFirst pl.ps ++ stackSecond pl.ps, m ∈ st.legs := fun m hm =>
    inv.tree_legs dat.mem_h m (by rw [OState.lpH_legs]; exact List.mem_append_left _ hm)
  rcases List.mem_append.mp hm with h | h
  · exact hH m (List.mem_append_right _ h)
  · rcases List.mem_append.mp h with h | h
    · exact hH m (List.mem_append_left _ h)
    · exact dat.interval_legs inv m h

include inv dat in
/-- **The legs before the move**: the legs off the stack and the interval, the second sides, the first sides of the
stack and the legs of the interval. -/
theorem LeafData.legs_perm :
    st.legs.Perm (st.lpOthers pl ++ (stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl)))) := by
  have nd := dat.del_nodup inv
  have sub := dat.del_legs inv
  have hmem : ∀ m, m ∈ st.lpOthers pl ↔
      m ∈ st.legs ∧ m ∉ stackFirst pl.ps ++ stackSecond pl.ps ++ intervalLegs (st.lpInterval pl) := fun m => by
    unfold OState.lpOthers
    simp only [List.mem_filter, decide_eq_true_eq]
  have hdel : ∀ m, m ∈ stackFirst pl.ps ++ stackSecond pl.ps ++ intervalLegs (st.lpInterval pl) ↔
      m ∈ stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl)) := fun m => by
    simp only [List.mem_append]
    tauto
  refine (List.perm_ext_iff_of_nodup inv.legs_nodup (List.nodup_append.mpr ⟨inv.legs_nodup.filter _, nd,
    fun x hx y hy e => ((hmem x).mp hx).2 (by rw [e]; exact (hdel y).mpr hy)⟩)).mpr fun m => ?_
  constructor
  · intro h
    by_cases h' : m ∈ stackSecond pl.ps ++ (stackFirst pl.ps ++ intervalLegs (st.lpInterval pl))
    · exact List.mem_append_right _ h'
    · exact List.mem_append_left _ ((hmem m).mpr ⟨h, fun h'' => h' ((hdel m).mp h'')⟩)
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact ((hmem m).mp h).1
    · exact sub m h

end Interval

/-! ### The readings -/

/-- The face walk takes the mate of the corner after the stem of `P_i` to `P_i`. -/
theorem OState.lp_phi_kb (st : OState D) (pl : LeafPlan D) :
    facePerm st.S (st.S.right (st.lpKb pl)) = st.lpKi pl := by
  show st.S.left (st.S.right (st.S.right (st.lpKb pl))) = st.lpKi pl
  rw [st.C.pairInvolutive]
  show st.S.left (st.S.left⁻¹ (st.lpKi pl)) = st.lpKi pl
  simp

/-- The fringe legs after the move off the edge before `P_i` are the old ones. -/
theorem OState.lpDeco_fringeLegs_off (st : OState D) (pl : LeafPlan D) {x : D} (h : x ≠ st.S.right (st.lpKi pl)) :
    (st.lpDeco pl).fringeLegs x = st.deco.fringeLegs x := by
  show (st.lpFringes pl x).flatMap _ = (st.fringes x).flatMap _
  rw [st.lpFringes_off pl h]

/-- The fringe legs after the move on the edge before `P_i`: the old ones, then those of the renamed interval. -/
theorem OState.lpDeco_fringeLegs_ki (st : OState D) (pl : LeafPlan D) :
    (st.lpDeco pl).fringeLegs (st.S.right (st.lpKi pl)) =
      st.deco.fringeLegs (st.S.right (st.lpKi pl)) ++ intervalLegs (m2Renamed (st.lpInterval pl) pl.y') := by
  show (st.lpFringes pl (st.S.right (st.lpKi pl))).flatMap _ = (st.fringes (st.S.right (st.lpKi pl))).flatMap _ ++ _
  unfold OState.lpFringes
  rw [Function.update_self, List.flatMap_append]
  rfl

section Readings

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)

include inv dat in
/-- The new names of the interval are as many as its legs. -/
theorem LeafData.len_y' : pl.y'.length = (intervalLegs (st.lpInterval pl)).length := by
  have h := congrArg List.length (dat.letters_y.trans (dat.intervalWord_eq inv))
  simpa [OState.legWord] using h

include inv dat in
/-- **The renamed interval carries the new names.** -/
theorem LeafData.renamed : intervalLegs (m2Renamed (st.lpInterval pl) pl.y') = pl.y' := by
  have nd := dat.del_nodup inv
  rw [m2Renamed, intervalLegs_mapLegs]
  exact map_renameTo _ _ (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1 (dat.len_y' inv).symm

include dat in
/-- The other inner white faces and the outer faces are faces of the state. -/
theorem LeafData.rest_mem {L : List D} (hL : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) :
    L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
  rcases List.mem_append.mp hL with h | h
  · rw [dat.whites, List.map_cons]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
  · exact List.mem_append_right _ h

include inv dat in
/-- The petal is not among the other inner white faces and the outer faces. -/
theorem LeafData.petal_not_mem : [st.lpR₂ pl, pl.d] ∉ pl.restW.map (·.ds) ++ facePieces st.pieces := by
  have nd := inv.records.faces_nodup
  rw [dat.whites, List.map_cons] at nd
  intro h
  rcases List.mem_append.mp h with h | h
  · exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1).1 h
  · exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ List.mem_cons_self) _ h rfl

include inv in
/-- **A face without `P_i` reads as before the move.** -/
theorem StateInv.lpReading_same {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hk : st.lpKi pl ∉ L) : (st.lpDeco pl).reading L = st.deco.reading L :=
  Deco.reading_congr _ _ L fun w hw w' hw' => by
    show ((st.lpDeco pl).fringeLegs (st.S.right w)).map Sum.inl ++ st.lpSeg pl (st.S.right w') =
      (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.seg (st.S.right w')
    rw [st.lpDeco_fringeLegs_off pl fun e => hk (by rw [← st.S.right.injective e]; exact hw)]
    unfold OState.lpSeg
    rw [Function.update_of_ne fun e => hk (by
      rw [← st.lp_phi_kb pl, ← e, st.C.pairInvolutive]
      exact (inv.white_face hL).1.apply_mem hw')]

include inv dat in
/-- **A face without `P_i` reads no second side of the stack.** -/
theorem LeafData.reading_off_beyond {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hk : st.lpKi pl ∉ L) {m : ℕ} (hr : Sum.inl m ∈ st.deco.reading L) : m ∉ stackSecond pl.ps := by
  intro hm
  obtain ⟨S, hS⟩ := dat.seg_kb inv
  have hseg : Sum.inl m ∈ st.seg (st.lpKb pl) := by
    rw [hS]
    exact List.mem_append_left _ (List.mem_map_of_mem hm)
  have h := inv.seg_leg_face (dat.white_kb inv) hseg hL hr
  exact hk (by rw [← st.lp_phi_kb pl]; exact (inv.white_face hL).1.apply_mem h)

include inv dat in
/-- **The face beyond the stem of `P_i`** reads the renamed interval and the legs of the decoder where it read the
second sides of the stack. -/
theorem LeafData.reading_beyond {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hk : st.lpKi pl ∈ L) : ∃ A B, st.deco.reading L = A ++ (stackSecond pl.ps).map Sum.inl ++ B ∧
      (st.lpDeco pl).reading L = A ++ (pl.y' ++ pl.n).map Sum.inl ++ B := by
  obtain ⟨cyc, -⟩ := inv.white_face hL
  obtain ⟨S, hS⟩ := dat.seg_kb inv
  have e₁ : st.deco.reading L = st.deco.chain (L.getLast cyc.ne_nil) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast cyc.ne_nil]
  have e₂ : (st.lpDeco pl).reading L = (st.lpDeco pl).chain (L.getLast cyc.ne_nil) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast cyc.ne_nil]
  rw [e₁, e₂]
  have step := pairsOf_step cyc
  -- the pair whose second dart turns into the corner after the stem is the pair of `P_i`
  have key : ∀ pr ∈ pairsOf (L.getLast cyc.ne_nil) L, (st.S.right pr.2 = st.lpKb pl ↔ pr.1 = st.lpKi pl) := by
    intro pr hpr
    constructor
    · intro h
      rw [← step pr hpr, ← st.lp_phi_kb pl, ← h, st.C.pairInvolutive]
    · intro h
      have h' : facePerm st.S pr.2 = facePerm st.S (st.S.right (st.lpKb pl)) := by
        rw [step pr hpr, h, st.lp_phi_kb pl]
      rw [(facePerm st.S).injective h', st.C.pairInvolutive]
  have hd : ((stackSecond pl.ps).map Sum.inl ++ S).drop (stackSecond pl.ps).length = S := List.drop_left' (by simp)
  refine Deco.chain_replace_pairs st.deco (st.lpDeco pl) (st.lpKi pl)
    ((st.deco.fringeLegs (st.S.right (st.lpKi pl))).map Sum.inl) ((stackSecond pl.ps).map Sum.inl)
    ((pl.y' ++ pl.n).map Sum.inl) _ L hk cyc.nodup (fun pr hpr hne => ?_) (fun pr hpr he => ?_)
  · show ((st.lpDeco pl).fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.lpSeg pl (st.S.right pr.2) =
      (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
    rw [st.lpDeco_fringeLegs_off pl fun h => hne (st.S.right.injective h)]
    unfold OState.lpSeg
    rw [Function.update_of_ne fun h => hne ((key pr hpr).mp h)]
  · refine ⟨S, ?_, ?_⟩
    · show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2) = _
      rw [(key pr hpr).mpr he, he, hS, List.append_assoc]
    · show ((st.lpDeco pl).fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.lpSeg pl (st.S.right pr.2) = _
      rw [(key pr hpr).mpr he, he, st.lpDeco_fringeLegs_ki pl, dat.renamed inv]
      unfold OState.lpSeg
      rw [Function.update_self, hS, hd]
      simp only [List.map_append, List.append_assoc]

include inv in
/-- **Without `P_i` on the outer faces, the outer reading is kept.** -/
theorem StateInv.lpOuterReading_same (hk : st.lpKi pl ∉ (facePieces st.pieces).flatten) :
    st.lpOuterReading pl = st.frame.outerReading := by
  refine Frame.outerReading_congr_pieces rfl fun P hP => ?_
  cases P with
  | face L =>
      show (st.lpDeco pl).reading L = st.deco.reading L
      exact inv.lpReading_same (List.mem_append_right _ (mem_facePieces hP))
        fun h => hk (List.mem_flatten.mpr ⟨L, mem_facePieces hP, h⟩)
  | tree m t => rfl

include inv dat in
/-- **The outer reading after the move**, when the face beyond the stem of `P_i` is outer: every leg read before is a
second side of the stack or read after, and the new names are read after. -/
theorem LeafData.outer_beyond (hk : st.lpKi pl ∈ (facePieces st.pieces).flatten) :
    (∀ m ∈ itemLegs st.frame.outerReading, m ∈ stackSecond pl.ps ∨ m ∈ itemLegs (st.lpOuterReading pl)) ∧
      ∀ m ∈ pl.y' ++ pl.n, m ∈ itemLegs (st.lpOuterReading pl) := by
  have hP : ∀ P ∈ st.pieces, ∀ x ∈ (st.lpDeco pl).pieceReading P, x ∈ st.lpOuterReading pl :=
    fun P hP x hx => Frame.mem_outerReading_of
      (fr := ⟨st.lpDeco pl, [], [], [], st.pieces, fun _ => 0, st.ltr, [], []⟩) inv.pieces_one_two hP hx
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨P, hPm, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hm)
    cases P with
    | face L =>
        have hLp : L ∈ facePieces st.pieces := mem_facePieces hPm
        have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hLp
        change Sum.inl m ∈ st.deco.reading L at hx
        by_cases hkL : st.lpKi pl ∈ L
        · obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hkL
          have hnew : ∀ x, x ∈ A ∨ x ∈ B → x ∈ st.lpOuterReading pl := by
            intro x hx'
            refine hP _ hPm _ ?_
            show x ∈ (st.lpDeco pl).reading L
            rw [h₂]
            rcases hx' with hx' | hx'
            · exact List.mem_append_left _ (List.mem_append_left _ hx')
            · exact List.mem_append_right _ hx'
          rw [h₁] at hx
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact .inr (mem_itemLegs.mpr (hnew _ (.inl hx)))
            · obtain ⟨m', hm', e⟩ := List.mem_map.mp hx
              rw [Sum.inl.inj e] at hm'
              exact .inl hm'
          · exact .inr (mem_itemLegs.mpr (hnew _ (.inr hx)))
        · refine .inr (mem_itemLegs.mpr (hP _ hPm _ ?_))
          show _ ∈ (st.lpDeco pl).reading L
          rw [inv.lpReading_same hL hkL]
          exact hx
    | tree m' t => exact .inr (mem_itemLegs.mpr (hP _ hPm _ hx))
  · obtain ⟨L, hLp, hkL⟩ := List.mem_flatten.mp hk
    have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hLp
    obtain ⟨A, B, -, h₂⟩ := dat.reading_beyond inv hL hkL
    refine mem_itemLegs.mpr (hP _ (face_mem_of_mem_facePieces hLp) _ ?_)
    show _ ∈ (st.lpDeco pl).reading L
    rw [h₂]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm))

include inv dat in
/-- The outer content does not read the second sides of the stack when the face beyond the stem of `P_i` is inner, and
its trees never do. -/
theorem LeafData.outer_off_beyond (κ ℓ ℓ₁ : ℕ → ℕ) (hv : ∀ m, m ∉ stackSecond pl.ps → ℓ₁ m = ℓ m) :
    (st.pieces.map fun P => pieceVal Kt P κ ℓ₁).prod = (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod ∧
      (st.lpKi pl ∉ (facePieces st.pieces).flatten →
        (itemLegs st.frame.outerReading).map ℓ₁ = (itemLegs st.frame.outerReading).map ℓ) := by
  refine ⟨?_, fun hk => ?_⟩
  · congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L => rfl
    | tree m t =>
        show t.val (Kt.strand false) (κ m) κ ℓ₁ = t.val (Kt.strand false) (κ m) κ ℓ
        exact CTree.val_congr_legs t _ κ fun n hn => hv n fun h =>
          inv.tree_leg_not_piece dat.mem_h (st.lp_second_mem_H pl h) hP hn
  · refine List.map_congr_left fun n hn => hv n fun h => ?_
    obtain ⟨P, hP, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hn)
    cases P with
    | face L =>
        have hLp := mem_facePieces hP
        exact dat.reading_off_beyond inv (List.mem_append_right _ hLp)
          (fun h' => hk (List.mem_flatten.mpr ⟨L, hLp, h'⟩)) hx h
    | tree m t =>
        have hx' : Sum.inl n ∈ t.items ++ [Sum.inr m] := hx
        rcases List.mem_append.mp hx' with hx' | hx'
        · have hn' : n ∈ t.legs := by
            rw [CTree.legs_eq_items]
            exact mem_itemLegs.mpr hx'
          exact inv.tree_leg_not_piece dat.mem_h (st.lp_second_mem_H pl h) hP hn'
        · simp at hx'

include inv dat in
/-- **No face other than the petal reads a leg of the petal**: neither the first sides of the stack nor the legs of
the interval. -/
theorem LeafData.reading_off_petal {L : List D} (hL : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) {m : ℕ}
    (hr : m ∈ itemLegs (st.deco.reading L)) : m ∉ stackFirst pl.ps ++ intervalLegs (st.lpInterval pl) := by
  intro hm
  have hP : [st.lpR₂ pl, pl.d] ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ dat.memP
  have hpm : m ∈ itemLegs (st.deco.reading [st.lpR₂ pl, pl.d]) := by
    rw [dat.petal_reading inv]
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  have same := inv.readings_apart (dat.rest_mem hL) hP hr hpm
  exact dat.petal_not_mem inv (same ▸ hL)

end Readings

/-! ### The map reading the term -/

/-- **The map reading the term, on the legs after the move**: the sum over the second sides of the stack of `c · L`
times the old map, when every old leg is a second side of the stack or a new leg and the new names are new legs. -/
theorem OState.lpCompose_apply (st : OState D) (pl : LeafPlan D) (Kt : OpenKit) (old new : List ℕ)
    (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) (hold : ∀ m ∈ old, m ∈ stackSecond pl.ps ∨ m ∈ new)
    (hyn : ∀ m ∈ pl.y' ++ pl.n, m ∈ new) :
    st.lpCompose pl Kt old new R (new.map ℓ) = sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps)
      (fun ℓ₁ => pl.c * pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
        R (old.map ℓ₁)) ℓ := by
  unfold OState.lpCompose
  rw [ite_eq_left (List.length_map _)]
  refine sumVars_base_on _ _ (fun m => m ∈ stackSecond pl.ps ∨ m ∈ pl.y' ++ pl.n ∨ m ∈ old)
    (fun ℓ₁ ℓ₂ h => ?_) _ _ _ fun m hm hmN => ?_
  · rw [List.map_congr_left fun m hm => h m (.inl hm),
      List.map_congr_left fun m hm => h m (.inr (.inl (List.mem_append_left _ hm))),
      List.map_congr_left fun m hm => h m (.inr (.inl (List.mem_append_right _ hm))),
      List.map_congr_left fun m hm => h m (.inr (.inr hm))]
  · have hnew : m ∈ new := by
      rcases hm with hm | hm | hm
      · exact absurd hm hmN
      · exact hyn m hm
      · exact (hold m hm).resolve_left hmN
    exact assign_map_mem ℓ _ new hnew

/-! ### The frame after the move -/

section Frame

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)
  (move : LeafAt st.S st.OuterP st.markedP pl.d)

include inv dat move in
/-- **The darts of the other inner white faces and of the outer faces survive.** -/
theorem LeafData.surv_restFaces {L : List D} (hL : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) {x : D}
    (hx : x ∈ L) : ∃ e, (move.cut st.C).flag e = x := by
  have hL' := dat.rest_mem hL
  have hall : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := by
    rcases List.mem_append.mp hL' with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h
  refine dat.surv_face inv move hall (fun e => ?_) (fun e => dat.petal_not_mem inv (e ▸ hL)) hx
  have h₁ := (inv.white_face hL').2 _ (by rw [e]; exact List.mem_cons_self)
  rw [(inv.records.blackCycle _ dat.memF).2 _ List.mem_cons_self] at h₁
  exact absurd h₁ (by decide)

include inv dat move in
/-- **The inner white faces after the move at the original addresses**: the petal gone, the others kept. -/
theorem LeafData.frameD_whites :
    (st.frameD (move.cut st.C) (st.lpData Kt move)).whites = st.lpWhitesD pl Kt := by
  show ((st.lpWhitesD pl Kt).map (fun w => (⟨pullList (move.cut st.C).flag w.ds, w.R⟩ : WRec _))).map
    (fun w => (⟨w.ds.map (move.cut st.C).flag, w.R⟩ : WRec D)) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (st.lpWhitesD pl Kt)]
  refine List.map_congr_left fun w hw => ?_
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  simp only [Function.comp_apply, id]
  rw [pullList_map_of_surv _ fun x hx => dat.surv_restFaces inv move
    (List.mem_append_left _ (List.mem_map.mpr ⟨w₀, hw₀, rfl⟩)) hx]

include inv dat move in
/-- **The outer pieces after the move at the original addresses** are kept. -/
theorem LeafData.frameD_pieces : (st.frameD (move.cut st.C) (st.lpData Kt move)).pieces = st.pieces := by
  show (st.pieces.map (Piece.pullTo (move.cut st.C).flag)).map (Piece.map (move.cut st.C).flag) = _
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st.pieces]
  refine List.map_congr_left fun P hP => ?_
  cases P with
  | face L =>
      simp only [Function.comp_apply, Piece.pullTo, Piece.map, id]
      rw [pullList_map_of_surv _ fun x hx => dat.surv_restFaces inv move
        (List.mem_append_right _ (mem_facePieces hP)) hx]
  | tree m t => rfl

include inv dat move in
/-- The outer reading after the move at the original addresses. -/
theorem LeafData.frameD_outerReading :
    (st.frameD (move.cut st.C) (st.lpData Kt move)).outerReading = st.lpOuterReading pl :=
  Frame.outerReading_congr rfl (dat.frameD_pieces inv move)

end Frame

end SymPlGH.Decision.Even.Open
