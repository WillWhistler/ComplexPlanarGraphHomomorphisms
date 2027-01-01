module

public import SymPlGH.Decision.Even.Open.StateBBNext
public import SymPlGH.Decision.Even.Open.RecInvLeaf
public import SymPlGH.Decision.Even.Open.OpenLaws

/-!
# The state after a black leaf petal

Lemma 14.9 (the shaded bigon, including a shaded leaf); every component losing its last incidence is a
tree. An unmarked tree is replaced by its expansion (Theorem 42.1; Lemmas 14.5 and 14.9 at a black face),
on the open state. The petal is the black bigon `B = [e₁, e₂]` whose end `u` on the shore `s` has degree two and no
mark: `u` holds the dart `blU` of `B` (`e₂` when `s` is `R`, `e₁` when `L`) and its corner `blR` in `B`, the root of
its record. The move deletes the two edges of `B` (the cut of the leaf is a cut of the two edges, `BLBase.leafCut`):
the hub, the other end, carries its graft as after a black bigon, `u` keeps no edge, and its tree with the graft at its
corner is closed; it is retired into the white face `W` on the other side of `u`, read from `right blU`, then `blR`.
The reading of `W` loses the block `blK` (the white corner of `u` and the fringes of its edge), and the map of `W`
sums the old map against the state of the closed tree over the summed legs `blKc` (`OState.blMap`).

* `OState.blData`, `OState.blNext`: the data and the state after the move on a cut, as after a black bigon with the
  legs of the closed tree no longer summed.
* `BLBase`: the black faces of the bigon and the record of `u`; the facts of `u`, of its closed tree and of the summed
  legs read from it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### The names of a black leaf petal, by the shore of `u` -/

namespace BBPlan

variable {D : Type} (pl : BBPlan D) (s : Bool)

/-- **The root tree of `u`**: that of `y` when `u` lies on the shore `R`, of `x` when on `L`. -/
def blT : CTree := if s then pl.Ty else pl.Tx

/-- The new legs of the graft at the corner of `u` joined to the new legs `blC₁` read by `W`. -/
def blD₁ : List ℕ := if s then pl.zLy else pl.zpx

/-- The new legs of the graft at the corner of `u` joined to the new legs `blC₂` read by `W`. -/
def blD₂ : List ℕ := if s then pl.zpy else pl.zLx

/-- The new legs of the graft at the hub read first by `W`. -/
def blC₁ : List ℕ := if s then pl.zLx else pl.zpy

/-- The new legs of the graft at the hub read reversed by `W` after `blC₁`. -/
def blC₂ : List ℕ := if s then pl.zpx else pl.zLy

end BBPlan

/-! ### The state of the closed tree on assignments of its new names -/

open Classical in
/-- **The state of a closed tree on assignments of its new names**: `closedState` on the index lists whose entries
after the first `nK` (those of the block) are an assignment of the word `wd` of the new names, zero on the others. -/
def closedStateOn (K₀ : StrandKit) (dim : ℕ → ℕ) (wd : Word) (nK : ℕ) (T g : CTree) (N v : List ℕ) : ℂ :=
  if Valid dim wd (v.drop nK) then closedState K₀ T g N v else 0

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (pl : BBPlan D)

/-- **The dart of `u` in the bigon**: `e₂` when `u` lies on the shore `R`, `e₁` when on `L`. -/
def blU (s : Bool) : D := if s then st.bbE₂ pl else pl.e₁

/-- **The corner of `u` in the bigon**, the root of `u`: `Q_y` when `u` lies on `R`, `P_x` when on `L`. -/
def blR (s : Bool) : D := if s then st.bbRe₁ pl else st.bbRe₂ pl

/-- **The block of the reading of `W` read by the closed tree**: the white corner of `u` and the fringe legs of the
edge of `blU`. -/
def blK (s : Bool) : List ℕ := itemLegs (st.seg (st.blU pl s)) ++ intervalLegs (st.fringes (st.blU pl s))

/-- **The summed legs of the closed tree**: the block and the new legs of the graft at the corner of `u`. -/
def blKc (s : Bool) : List ℕ := st.blK pl s ++ pl.blD₁ s ++ pl.blD₂ s

/-- **The white corner of the hub read last by `W`**: `h₂` when `u` lies on `R`, `h₁` when on `L`; after the move it
reads the graft at the hub. -/
def blH (s : Bool) : D := st.S.left⁻¹ (st.S.right (st.blU pl s))

variable (Kt : OpenKit) (s : Bool)

/-- **The graft at the corner of `u`**: at `Q_y` when `u` lies on `R`, at `P_x` when on `L`. -/
def blG : CTree := if s then st.bbYg pl Kt else st.bbXg pl Kt

/-- **The graft at the hub**: at `P_x` when `u` lies on `R`, at `Q_y` when on `L`. -/
def blGh : CTree := if s then st.bbXg pl Kt else st.bbYg pl Kt

/-- **The map of `W` after the retirement** (`retireMap`): on a reading of `W` with `nP` legs before the block, the old
map `R` summed against the state of the closed tree of `u` (on assignments of its new legs) over the summed legs. -/
def blMap (R : List ℕ → ℂ) (nP : ℕ) : List ℕ → ℂ :=
  retireMap Kt.dim ((st.blK pl s).map st.ltr) R
    (closedStateOn (Kt.strand s) Kt.dim ((pl.blD₁ s ++ pl.blD₂ s).map st.ltr) (st.blK pl s).length (pl.blT s)
      (st.blG pl Kt s) (st.blKc pl s)) nP (pl.blC₁ s).length (pl.blC₂ s).length

variable (K : OpenCut st.S st.C)

/-- **The data after a black leaf petal** on the cut `K`, with the inner white faces `ws`, the outer pieces `ps` and
the outer map `om`: those after a black bigon, the summed legs of the closed tree of `u` no longer summed. -/
def blData (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ) : CutData D K.Dart :=
  { st.bbDataG pl Kt K ws ps om with legs := (st.legs ++ pl.fresh).filter fun n => n ∉ st.blKc pl s }

/-- **The state after a black leaf petal** on the cut `K`. -/
def blNext (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ) : OState K.Dart :=
  st.onCut K (st.blData pl Kt s K ws ps om)

end OState

/-- **A black leaf petal** in a state, `u` the end of the bigon on the shore `s`: the black faces of the bigon
(`BBBase`), and the record of `u`, rooted at its corner in the bigon and holding its dart of the bigon besides. -/
structure BLBase (st : OState D) (pl : BBPlan D) (s : Bool) : Prop extends BBBase st pl where
  memU : (⟨st.blR pl s, [st.blU pl s], pl.blT s⟩ : VRec D) ∈ st.verts

/-! ### The vertex `u` -/

section U

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

include inv dat in
/-- The record of `u` is a cycle of two darts. -/
theorem BLBase.cycU : IsCycleList st.S.left⁻¹ [st.blR pl s, st.blU pl s] :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memU, rfl⟩)

include inv dat in
/-- **The rotation at `u` turns its dart of the bigon to its corner.** -/
theorem BLBase.left_u : st.S.left (st.blU pl s) = st.blR pl s := by
  have h := (dat.cycU inv).2.2 0 (by simp)
  simp only [List.getElem_cons_zero, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
    List.getElem_cons_succ] at h
  rw [← h]
  simp

include inv dat in
/-- The rotation at `u` turns its corner to its dart of the bigon. -/
theorem BLBase.left_r : st.S.left (st.blR pl s) = st.blU pl s := by
  have h := (dat.cycU inv).2.2 1 (by simp)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mod_self, List.getElem_cons_succ,
    List.getElem_cons_zero] at h
  rw [← h]
  simp

/-- The mate of the corner of `u` is the dart of the bigon at the hub. -/
theorem OState.right_blR (st : OState D) (pl : BBPlan D) (s : Bool) :
    st.S.right (st.blR pl s) = if s then pl.e₁ else st.bbE₂ pl := by
  cases s
  · exact st.C.pairInvolutive (st.bbE₂ pl)
  · exact st.C.pairInvolutive pl.e₁

/-- The mate of the dart of `u` in the bigon is the corner of the hub in the bigon. -/
theorem OState.right_blU (st : OState D) (pl : BBPlan D) (s : Bool) :
    st.S.right (st.blU pl s) = if s then st.bbRe₂ pl else st.bbRe₁ pl := by
  cases s <;> rfl

include inv dat in
/-- **The four darts of the leaf petal at `blU` are the two darts of the bigon and their mates.** -/
theorem BLBase.leaf_darts (z : D) :
    (z ≠ st.blU pl s ∧ z ≠ st.S.left (st.blU pl s) ∧ z ≠ st.S.right (st.blU pl s) ∧
      z ≠ st.S.right (st.S.left (st.blU pl s))) ↔
    (z ≠ pl.e₁ ∧ z ≠ st.bbE₂ pl ∧ z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl) := by
  rw [dat.left_u inv, st.right_blR, st.right_blU]
  cases s <;> simp only [OState.blU, OState.blR, Bool.false_eq_true, ↓reduceIte] <;> tauto

include inv dat in
/-- **The cut of the leaf petal at `blU` is a cut of the two edges of the bigon.** -/
theorem BLBase.leafCut (move : LeafAt st.S st.OuterP st.markedP (st.blU pl s)) : st.BBCut pl (move.cut st.C) :=
  fun z => (move.cut_flag_iff st.C z).trans (dat.leaf_darts inv z)

include inv dat in
/-- The corner of `u` at its dart of the bigon is white. -/
theorem BLBase.white_u : st.black (st.blU pl s) = false := by
  cases s
  · exact dat.white_e₁ inv
  · exact dat.white_e₂ inv

include inv dat in
/-- **`u` lies on the shore `s`.** -/
theorem BLBase.shore_r : st.C.shore (st.blR pl s) = s := by
  cases s
  · exact dat.shore_re₂ inv
  · exact dat.shore_re₁

include inv dat in
/-- **The tree of `u` reads its white corner.** -/
theorem BLBase.items_u : (pl.blT s).items = st.seg (st.blU pl s) := by
  rw [inv.items _ dat.memU]
  simp [OState.cornerItems, dat.white_u inv]

include inv dat in
/-- The legs of the tree of `u` are the legs of its white corner. -/
theorem BLBase.legsU : (pl.blT s).legs = itemLegs (st.seg (st.blU pl s)) := by
  rw [CTree.legs_eq_items, dat.items_u inv]
  rfl

include inv dat in
/-- **The tree of `u` has no leaves**, `u` carrying no mark. -/
theorem BLBase.leavesU (hm : ¬ st.markedP (st.blU pl s)) : (pl.blT s).leaves = [] := by
  rw [CTree.leaves_eq_items]
  refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
  obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.mp hk
  cases x with
  | inl n => cases hxk
  | inr k' =>
      cases hxk
      have hx' := hx
      rw [dat.items_u inv] at hx'
      rcases inv.seg_items _ (dat.white_u inv) _ hx' with ⟨n, hn⟩ | hn | hn
      · cases hn
      · exact hm ⟨_, dat.memU, .inr List.mem_cons_self, .inl (hn ▸ hx)⟩
      · exact hm ⟨_, dat.memU, .inr List.mem_cons_self, .inr (hn ▸ hx)⟩

include inv dat in
/-- **The tree of `u` is a tree of its shore**, well formed, reading the letters of its legs, with listed decoders. -/
theorem BLBase.ok_u : (pl.blT s).WF (Kt.strand s) letters ∧
    (pl.blT s).word (Kt.strand s) = st.legWord (pl.blT s).legs ∧ (pl.blT s).DecsIn (decs s) := by
  have h := inv.tree_ok _ dat.memU
  rw [show st.C.shore (st.blR pl s) = s from dat.shore_r inv] at h
  exact h

include inv dat in
/-- The legs of the tree of `u` are summed. -/
theorem BLBase.legsU_mem : ∀ n ∈ (pl.blT s).legs, n ∈ st.legs := inv.tree_legs dat.memU

include dat in
/-- The dart of `u` in the bigon is a dart of a black face. -/
theorem BLBase.u_flat : st.blU pl s ∈ st.blacks.flatten := by
  cases s
  · exact dat.bigon_flat.1
  · exact dat.bigon_flat.2

include inv dat in
/-- **The legs of the white corner of `u` and of the fringes of its edge are distinct.** -/
theorem BLBase.blK_nodup : (st.blK pl s).Nodup := by
  refine List.nodup_append.mpr ⟨inv.seg_legs_nodup (dat.white_u inv), (inv.fringe_legs_ok).1 _ dat.u_flat,
    fun a ha b hb e => ?_⟩
  rw [← e] at hb
  exact inv.seg_leg_not_fringe (dat.white_u inv) (mem_itemLegs.mp ha) dat.u_flat hb

include inv dat in
/-- The legs of the block are summed. -/
theorem BLBase.blK_mem : ∀ n ∈ st.blK pl s, n ∈ st.legs := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact dat.legsU_mem inv n (by rw [dat.legsU inv]; exact h)
  · exact inv.fringe_legs dat.u_flat n h

end U

/-! ### The grafts and the new legs -/

section Graft

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

include inv dat in
/-- **The graft at the corner of `u` is a tree of its shore**, with listed decoders, reading the letters of its legs. -/
theorem BLBase.okG (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) :
    (st.blG pl Kt s).WF (Kt.strand s) letters ∧ (st.blG pl Kt s).DecsIn (decs s) ∧
      (st.blG pl Kt s).word (Kt.strand s) = st.legWord (st.blG pl Kt s).legs := by
  cases s
  · exact fresh.xg_ok inv laws
  · exact dat.yg_ok inv laws fresh

include inv in
/-- The graft at the corner of `u` has no leaves. -/
theorem BLBase.leaves_g : (st.blG pl Kt s).leaves = [] := by
  cases s
  · exact (inv.bb_graft_leaves (pl := pl)).1
  · exact (inv.bb_graft_leaves (pl := pl)).2

include inv dat in
/-- **The legs of the graft at the corner of `u`**: the old legs of the edge of `blU`, the new legs `blD₂`, the new legs
`blD₁` reversed. -/
theorem BLBase.legsG (fresh : BBFresh Kt st pl) :
    (st.blG pl Kt s).legs = intervalLegs (st.fringes (st.blU pl s)) ++ pl.blD₂ s ++ (pl.blD₁ s).reverse := by
  cases s
  · show (st.bbXg pl Kt).legs = intervalLegs (st.bbI pl) ++ pl.zLx ++ pl.zpx.reverse
    rw [fresh.xg_legs, List.append_assoc]
  · exact dat.yg_legs inv fresh

include inv dat in
/-- **The legs of the closed tree of `u`**: the block, the new legs `blD₂`, the new legs `blD₁` reversed. -/
theorem BLBase.legs_closed (fresh : BBFresh Kt st pl) :
    (pl.blT s).legs ++ (st.blG pl Kt s).legs = st.blK pl s ++ pl.blD₂ s ++ (pl.blD₁ s).reverse := by
  rw [dat.legsU inv, dat.legsG inv fresh, OState.blK]
  simp only [List.append_assoc]

/-- The new legs read by `W` read the flipped letters of the new legs of the graft of `u` they are joined to. -/
theorem BBFresh.letters_c₁ {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (fresh : BBFresh Kt st pl) (s : Bool) :
    (pl.blC₁ s).map st.ltr = ((pl.blD₁ s).map st.ltr).map flipLetter := by
  have ff : ∀ w : Word, (w.map flipLetter).map flipLetter = w := fun w => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun a _ => by simp [flipLetter, SymPlGH.Record.Direct.dualLetter]
  cases s
  · show pl.zpy.map st.ltr = (pl.zpx.map st.ltr).map flipLetter
    rw [fresh.letters_py, fresh.letters_px, ff]
  · show pl.zLx.map st.ltr = (pl.zLy.map st.ltr).map flipLetter
    rw [fresh.letters_Lx, fresh.letters_Ly, ff]

/-- The new legs read reversed by `W` read the flipped letters of the new legs of the graft of `u` joined to them. -/
theorem BBFresh.letters_c₂ {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (fresh : BBFresh Kt st pl) (s : Bool) :
    (pl.blC₂ s).map st.ltr = ((pl.blD₂ s).map st.ltr).map flipLetter := by
  have ff : ∀ w : Word, (w.map flipLetter).map flipLetter = w := fun w => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun a _ => by simp [flipLetter, SymPlGH.Record.Direct.dualLetter]
  cases s
  · show pl.zLy.map st.ltr = (pl.zLx.map st.ltr).map flipLetter
    rw [fresh.letters_Ly, fresh.letters_Lx]
  · show pl.zpx.map st.ltr = (pl.zpy.map st.ltr).map flipLetter
    rw [fresh.letters_px, fresh.letters_py]

/-- The new legs of the graft of `u` and those read by `W` are the new legs of the move. -/
theorem BBPlan.bl_fresh_perm {D : Type} (pl : BBPlan D) (s : Bool) :
    (pl.blD₁ s ++ pl.blD₂ s ++ (pl.blC₁ s ++ pl.blC₂ s)).Perm pl.fresh := by
  refine List.perm_iff_count.mpr fun n => ?_
  cases s <;> simp only [BBPlan.blD₁, BBPlan.blD₂, BBPlan.blC₁, BBPlan.blC₂, BBPlan.fresh, Bool.false_eq_true,
    ↓reduceIte, List.count_append] <;> omega

/-- The new legs of the move are distinct. -/
theorem BBFresh.fresh_nodup {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (fresh : BBFresh Kt st pl) :
    pl.fresh.Nodup := by
  have h := fresh.nodup
  have e : intervalLegs (st.bbJ pl) ++ intervalLegs (st.bbI pl) ++ pl.zpx ++ pl.zpy ++ pl.zLx ++ pl.zLy =
      (intervalLegs (st.bbJ pl) ++ intervalLegs (st.bbI pl)) ++ pl.fresh := by
    simp only [BBPlan.fresh, List.append_assoc]
  rw [e] at h
  exact (List.nodup_append.mp h).2.1

include inv dat in
/-- **The summed legs of the closed tree are distinct**, old legs of the block and new legs of the graft of `u`. -/
theorem BLBase.blKc_nodup (fresh : BBFresh Kt st pl) : (st.blKc pl s).Nodup := by
  have hnd : (pl.blD₁ s ++ pl.blD₂ s).Nodup :=
    (List.nodup_append.mp ((pl.bl_fresh_perm s).nodup_iff.mpr fresh.fresh_nodup)).1
  have hD : ∀ n ∈ pl.blD₁ s ++ pl.blD₂ s, n ∈ pl.fresh := fun n hn =>
    (pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ hn)
  unfold OState.blKc
  rw [List.append_assoc]
  exact List.nodup_append.mpr ⟨dat.blK_nodup inv, hnd, fun a ha b hb e =>
    fresh.fresh a (dat.blK_mem inv a ha) (by rw [e]; exact hD b hb)⟩

include inv dat in
/-- **The summed legs of the closed tree are legs of the state or new legs.** -/
theorem BLBase.blKc_mem : ∀ n ∈ st.blKc pl s, n ∈ st.legs ++ pl.fresh := by
  intro n hn
  unfold OState.blKc at hn
  rw [List.append_assoc] at hn
  rcases List.mem_append.mp hn with h | h
  · exact List.mem_append_left _ (dat.blK_mem inv n h)
  · exact List.mem_append_right _ ((pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ h))

end Graft

/-! ### The graft at the hub -/

section Hub

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

include inv dat in
/-- **The white corner of the hub read last by `W` after the move** reads its old corner at the hub's dart of the
bigon, the graft at the hub and its old corner. -/
theorem BLBase.bbSeg_blH : st.bbSeg pl Kt (st.blH pl s) =
    st.seg (st.S.right (st.blR pl s)) ++ (st.blGh pl Kt s).items ++ st.seg (st.blH pl s) := by
  rw [st.right_blR]
  cases s
  · show st.bbSeg pl Kt (st.bbH₁ pl) = st.seg (st.bbE₂ pl) ++ (st.bbYg pl Kt).items ++ st.seg (st.bbH₁ pl)
    unfold OState.bbSeg
    rw [Function.update_of_ne (dat.h_ne inv), Function.update_self]
  · show st.bbSeg pl Kt (st.bbH₂ pl) = st.seg pl.e₁ ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl)
    unfold OState.bbSeg
    rw [Function.update_self]

include inv in
/-- The graft at the hub has no leaves. -/
theorem BLBase.leaves_gh : (st.blGh pl Kt s).leaves = [] := by
  cases s
  · exact (inv.bb_graft_leaves (pl := pl)).2
  · exact (inv.bb_graft_leaves (pl := pl)).1

include inv dat in
/-- **The legs of the graft at the hub**: the old legs of the edge of the hub's dart of the bigon, the new legs `blC₁`,
the new legs `blC₂` reversed. -/
theorem BLBase.legs_gh (fresh : BBFresh Kt st pl) :
    (st.blGh pl Kt s).legs =
      intervalLegs (st.fringes (st.S.right (st.blR pl s))) ++ pl.blC₁ s ++ (pl.blC₂ s).reverse := by
  rw [st.right_blR]
  cases s
  · exact dat.yg_legs inv fresh
  · show (st.bbXg pl Kt).legs = intervalLegs (st.bbI pl) ++ pl.zLx ++ pl.zpx.reverse
    rw [fresh.xg_legs, List.append_assoc]

end Hub

/-! ### The summed legs after the move -/

/-- A list without repetitions is its entries outside a sublist of distinct entries followed by that sublist. -/
theorem perm_filter_not_mem_append {l k : List ℕ} (hl : l.Nodup) (hk : k.Nodup) (hsub : ∀ n ∈ k, n ∈ l) :
    l.Perm (l.filter (fun n => n ∉ k) ++ k) := by
  have h₁ : (l.filter fun n => n ∈ k).Perm k := by
    refine (List.perm_ext_iff_of_nodup (hl.filter _) hk).mpr fun n => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub n h, h⟩⟩
  have h₂ := List.filter_append_perm (fun n => decide (n ∉ k)) l
  refine h₂.symm.trans (List.Perm.append_left _ ?_)
  refine (List.Perm.of_eq ?_).trans h₁
  congr 1
  funext n
  simp

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)
  {K : OpenCut st.S st.C} {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}

include inv dat in
/-- **The summed legs before the move with the new legs are the summed legs after it** (`blData`) **and those of the
closed tree.** -/
theorem BLBase.bl_legs (fresh : BBFresh Kt st pl) :
    (st.legs ++ pl.fresh).Perm ((st.legs ++ pl.fresh).filter (fun n => n ∉ st.blKc pl s) ++ st.blKc pl s) :=
  perm_filter_not_mem_append (fresh.legs_nodup inv) (dat.blKc_nodup inv fresh) (dat.blKc_mem inv)

include inv in
/-- **The summed legs after the move are distinct.** -/
theorem BLBase.bl_legs_nodup (fresh : BBFresh Kt st pl) : (st.blNext pl Kt s K ws ps om).legs.Nodup :=
  (fresh.legs_nodup inv).filter _

end Legs

end SymPlGH.Decision.Even.Open
