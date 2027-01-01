module

public import SymPlGH.Decision.Even.Open.StateNorm
public import SymPlGH.Decision.Even.Open.TreeReroot
public import SymPlGH.Decision.Even.Open.KitLaws

/-!
# Re-rooting the vertex records of a state

Section 14 (inverses move a strip in the other direction): the
record of a vertex is rooted at one of its black corners; a move reads the root tree of a vertex from the corner where
it acts. Re-rooting a record at another black corner `r'` (`VRec.reroot`) lists the darts from `r'`, reads the tree
from the leaf of `r'` with the leaf of the old root attached at the old root leg (`CTree.rerootIn`), and keeps the
value and the invariant of the state (`OState.value_reroot`, `StateInv.reroot`):

* the contour of the re-rooted tree is the contour of the corners listed from `r'` (`StateInv.reroot_split`, through
  the unique place of the leaf of `r'` in the contour);
* its contour word is the word of its legs, it is well formed and has the same decoders;
* its tensor at the colour of `r'` is the old tensor at the colour of the old root (`CTree.val_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A vertex record re-rooted at its dart `r'`**: the darts after `r'`, the old root, the darts before `r'`; the tree
seen from the leaf of `r'`, with the leaf of the old root attached at the old root leg. A dart that is not among the
other darts of the record leaves it unchanged. -/
def VRec.reroot (cname : D → ℕ) (v : VRec D) (r' : D) : VRec D :=
  if r' ∈ v.ds then
    ⟨r', v.ds.drop (v.ds.idxOf r' + 1) ++ v.root :: v.ds.take (v.ds.idxOf r'),
      v.tree.rerootIn (cname r') (.leaf (cname v.root))⟩
  else v

namespace VRec

variable (cname : D → ℕ) (v : VRec D) (r' : D)

omit [Fintype D] in
/-- Rerooting a vertex record at one of its darts rotates the darts and reroots the tree at its
    corner. -/
theorem reroot_of_mem (h : r' ∈ v.ds) : v.reroot cname r' =
    ⟨r', v.ds.drop (v.ds.idxOf r' + 1) ++ v.root :: v.ds.take (v.ds.idxOf r'),
      v.tree.rerootIn (cname r') (.leaf (cname v.root))⟩ := by
  unfold reroot
  rw [ite_eq_left h]

omit [Fintype D] in
/-- Rerooting a vertex record at a dart not among its darts keeps it. -/
theorem reroot_of_not_mem (h : r' ∉ v.ds) : v.reroot cname r' = v := by
  unfold reroot
  rw [ite_eq_right h]

omit [Fintype D] in
/-- The darts of a re-rooted record are the old darts rotated. -/
theorem reroot_list : ∃ j, (v.reroot cname r').root :: (v.reroot cname r').ds = (v.root :: v.ds).rotate j := by
  by_cases h : r' ∈ v.ds
  · rw [v.reroot_of_mem cname r' h]
    refine ⟨v.ds.idxOf r' + 1, ?_⟩
    have lt := List.idxOf_lt_length_of_mem h
    rw [List.rotate_eq_drop_append_take (by simp only [List.length_cons]; omega), List.drop_succ_cons,
      List.take_succ_cons, List.drop_eq_getElem_cons lt, List.getElem_idxOf lt]
    rfl
  · rw [v.reroot_of_not_mem cname r' h]
    exact ⟨0, (List.rotate_zero _).symm⟩

end VRec

/-- Summing `f` against the indicator of `c` gives `f c`. -/
theorem sum_fin_indicator {q : ℕ} (f : Fin q → ℂ) {c : ℕ} (hc : c < q) :
    ∑ p : Fin q, f p * (if p.val = c then 1 else 0) = f ⟨c, hc⟩ := by
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro p _ hp
    have : p.val ≠ c := fun h => hp (Fin.ext h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

section State

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The name of a black corner is a summed corner name**: the corner lies on a black face, whose host reads it. -/
theorem StateInv.cname_mem_corners {e : D} (he : st.black e = true) : st.cname e ∈ st.corners := by
  have colour : st.C.faceColour (st.S.right e) = true := by
    rw [st.C.colourAcrossEdge, ← st.C.colour_at_next_vertex]
    exact he
  have cover := inv.records.face_cover (st.S.right e)
  have inBlack : st.S.right e ∈ st.blacks.flatten := by
    simp only [List.flatten_append, List.mem_append] at cover
    rcases cover with (h | h) | h
    · exact h
    · obtain ⟨L, hL, hx⟩ := List.mem_flatten.mp h
      have white := (inv.records.whiteCycle L hL).2 _ hx
      rw [colour] at white
      exact absurd white (by decide)
    · obtain ⟨L, hL, hx⟩ := List.mem_flatten.mp h
      have white := (inv.records.outerCycle L hL).2 _ hx
      rw [colour] at white
      exact absurd white (by decide)
  have mem := inv.corners.mem_iff.mpr (List.mem_map.mpr ⟨st.S.right e, inBlack, rfl⟩)
  rwa [st.C.pairInvolutive e] at mem

include inv in
/-- The other darts of a listed vertex are distinct and differ from its root. -/
theorem StateInv.vert_nodup {v : VRec D} (hv : v ∈ st.verts) : (v.root :: v.ds).Nodup :=
  (inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)).nodup

include inv in
/-- The root of a listed vertex has a black corner. -/
theorem StateInv.root_black {v : VRec D} (hv : v ∈ st.verts) : st.black v.root = true :=
  inv.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)

include inv in
/-- The leaf of a black corner occurs in the contour of the corners of a record only at that corner. -/
theorem StateInv.not_mem_corners {v : VRec D} {r' : D} (hb : st.black r' = true)
    {M : List D} (hM : ∀ p ∈ M, p ∈ v.ds ∧ p ≠ r') :
    Sum.inr (st.cname r') ∉ (M.map st.cornerItems).flatten := by
  intro h
  obtain ⟨items, hitems, hx⟩ := List.mem_flatten.mp h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hitems
  unfold OState.cornerItems at hx
  split_ifs at hx with hbp
  · have same : st.cname r' = st.cname p := by simpa using hx
    exact (hM p hp).2 (inv.cname_inj p r' hbp hb same.symm)
  · rcases inv.seg_items p (by simpa using hbp) _ hx with ⟨n, hn⟩ | hn | hn
    · exact absurd hn (by simp)
    · exact (inv.cname_mark r' hb).1 (Sum.inr_injective hn)
    · exact (inv.cname_mark r' hb).2 (Sum.inr_injective hn)

include inv in
/-- **The contour and word of a re-rooted tree, cut at the new root**: the contour of the old tree is the contour of
the corners before `r'`, the leaf of `r'`, the contour of the corners after `r'`; the re-rooted tree reads the corners
after `r'`, the leaf of the old root, the corners before `r'`, and its word is the old word rotated at the same place. -/
theorem StateInv.reroot_split {v : VRec D} (hv : v ∈ st.verts) {r' : D} (hr : r' ∈ v.ds)
    (hb : st.black r' = true) :
    ∃ WP WQ,
      v.tree.items = ((v.ds.take (v.ds.idxOf r')).map st.cornerItems).flatten ++
        Sum.inr (st.cname r') :: ((v.ds.drop (v.ds.idxOf r' + 1)).map st.cornerItems).flatten ∧
      (v.reroot st.cname r').tree.items = ((v.ds.drop (v.ds.idxOf r' + 1)).map st.cornerItems).flatten ++
        [Sum.inr (st.cname v.root)] ++ ((v.ds.take (v.ds.idxOf r')).map st.cornerItems).flatten ∧
      v.tree.word (Kt.strand (st.C.shore v.root)) = WP ++ WQ ∧
      (v.reroot st.cname r').tree.word (Kt.strand (st.C.shore v.root)) = WQ ++ WP ∧
      (itemLegs ((v.ds.take (v.ds.idxOf r')).map st.cornerItems).flatten).length = WP.length := by
  set i := v.ds.idxOf r'
  set Pi := ((v.ds.take i).map st.cornerItems).flatten
  set Qi := ((v.ds.drop (i + 1)).map st.cornerItems).flatten
  have split : v.ds = v.ds.take i ++ r' :: v.ds.drop (i + 1) := eq_take_idxOf_append hr
  have nd := List.nodup_cons.mp (inv.vert_nodup hv)
  have ndSplit := nd.2
  rw [split] at ndSplit
  have notBefore : r' ∉ v.ds.take i := fun h =>
    (List.nodup_append.mp ndSplit).2.2 r' h r' List.mem_cons_self rfl
  have hitems : v.tree.items = Pi ++ Sum.inr (st.cname r') :: Qi := by
    rw [inv.items v hv]
    conv_lhs => rw [split]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, Pi, Qi]
    unfold OState.cornerItems
    rw [ite_eq_left hb]
    rfl
  have wf := (inv.tree_ok v hv).1
  have kin : st.cname r' ∈ v.tree.leaves := by
    rw [CTree.leaves_eq_items, hitems]
    simp
  obtain ⟨P, Q, WP, WQ, e₁, e₂, e₃, e₄, e₅⟩ := CTree.word_rerootIn (Kt.strand (st.C.shore v.root))
    (st.cname r') v.tree (.leaf (st.cname v.root)) wf kin
  have leavesNodup : v.tree.leaves.Nodup :=
    (List.nodup_flatMap.mp inv.leaves_nodup).1 v hv
  have notP : Sum.inr (st.cname r') ∉ P := by
    intro h
    rw [CTree.leaves_eq_items, e₁, List.filterMap_append, List.filterMap_cons] at leavesNodup
    simp only [Sum.getRight?_inr] at leavesNodup
    exact (List.nodup_append.mp leavesNodup).2.2 _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩) _ List.mem_cons_self rfl
  have notPi : Sum.inr (st.cname r') ∉ Pi :=
    inv.not_mem_corners hb fun p hp => ⟨List.mem_of_mem_take hp, fun e => notBefore (e ▸ hp)⟩
  obtain ⟨eP, eQ⟩ := split_unique (hitems.symm.trans e₁) notPi notP
  refine ⟨WP, WQ, hitems, ?_, e₃, ?_, ?_⟩
  · rw [v.reroot_of_mem st.cname r' hr]
    change (v.tree.rerootIn (st.cname r') (.leaf (st.cname v.root))).items = _
    rw [e₂, ← eP, ← eQ]
    rfl
  · rw [v.reroot_of_mem st.cname r' hr]
    change (v.tree.rerootIn (st.cname r') (.leaf (st.cname v.root))).word _ = _
    rw [e₄]
    simp [CTree.word]
  · rw [eP]
    exact e₅

include inv in
/-- The other darts of a listed vertex lie on the shore of its root. -/
theorem StateInv.shore_of_mem {v : VRec D} (hv : v ∈ st.verts) {x : D} (hx : x ∈ v.ds) :
    st.C.shore x = st.C.shore v.root := by
  have cyc := inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have same : st.S.left.SameCycle v.root x :=
    Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self (List.mem_cons_of_mem _ hx))
  exact st.C.sameShore_of_sameVertex same

include inv in
/-- **A re-rooted record keeps the facts of the invariant for its vertex**: its contour is the contour of its corners,
its tree is well formed with the word of its legs and the decoders of its shore, its legs are the old legs, and it
holds the same marks. -/
theorem StateInv.reroot_record {v : VRec D} (hv : v ∈ st.verts) {r' : D} (hr : r' ∈ v.ds)
    (hb : st.black r' = true) :
    (v.reroot st.cname r').tree.items = ((v.reroot st.cname r').ds.map st.cornerItems).flatten ∧
    ((v.reroot st.cname r').tree.WF (Kt.strand (st.C.shore (v.reroot st.cname r').root)) letters ∧
      (v.reroot st.cname r').tree.word (Kt.strand (st.C.shore (v.reroot st.cname r').root)) =
        st.legWord (v.reroot st.cname r').tree.legs ∧
      (v.reroot st.cname r').tree.DecsIn (decs (st.C.shore (v.reroot st.cname r').root))) ∧
    (v.reroot st.cname r').tree.legs.Perm v.tree.legs ∧
    ∀ m, m ≠ st.cname r' → m ≠ st.cname v.root →
      (Sum.inr m ∈ (v.reroot st.cname r').tree.items ↔ Sum.inr m ∈ v.tree.items) := by
  obtain ⟨WP, WQ, hitems, hitems', hword, hword', hlen⟩ := inv.reroot_split hv hr hb
  have hroot : (v.reroot st.cname r').root = r' := by rw [v.reroot_of_mem st.cname r' hr]
  have hds : (v.reroot st.cname r').ds =
      v.ds.drop (v.ds.idxOf r' + 1) ++ v.root :: v.ds.take (v.ds.idxOf r') := by
    rw [v.reroot_of_mem st.cname r' hr]
  have htree : (v.reroot st.cname r').tree = v.tree.rerootIn (st.cname r') (.leaf (st.cname v.root)) := by
    rw [v.reroot_of_mem st.cname r' hr]
  have shore : st.C.shore r' = st.C.shore v.root := inv.shore_of_mem hv hr
  have rootItems : st.cornerItems v.root = [Sum.inr (st.cname v.root)] := by
    unfold OState.cornerItems
    rw [ite_eq_left (inv.root_black hv)]
  obtain ⟨wf, word, decsOk⟩ := inv.tree_ok v hv
  set Pi := ((v.ds.take (v.ds.idxOf r')).map st.cornerItems).flatten
  set Qi := ((v.ds.drop (v.ds.idxOf r' + 1)).map st.cornerItems).flatten
  have legsOld : v.tree.legs = itemLegs Pi ++ itemLegs Qi := by
    rw [CTree.legs_eq_items, hitems, List.filterMap_append, List.filterMap_cons]
    simp only [Sum.getLeft?_inr]
    rfl
  have legsNew : (v.reroot st.cname r').tree.legs = itemLegs Qi ++ itemLegs Pi := by
    rw [CTree.legs_eq_items, hitems', List.filterMap_append, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil]
    simp only [Sum.getLeft?_inr, List.append_nil]
    rfl
  have parts : WP = st.legWord (itemLegs Pi) ∧ WQ = st.legWord (itemLegs Qi) := by
    have joined : WP ++ WQ = st.legWord (itemLegs Pi) ++ st.legWord (itemLegs Qi) := by
      rw [← hword, word, legsOld, OState.legWord, List.map_append]
      rfl
    exact List.append_inj joined (by simp only [OState.legWord, List.length_map, hlen])
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hitems', hds, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, rootItems]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  · rw [htree, hroot, shore]
    exact CTree.WF_rerootIn (Kt.strand (st.C.shore v.root)) (st.cname r') v.tree _ trivial wf
  · rw [hroot, shore, hword', legsNew, parts.1, parts.2, OState.legWord, OState.legWord, OState.legWord,
      List.map_append]
  · rw [htree, hroot, shore]
    exact CTree.DecsIn_rerootIn _ (st.cname r') v.tree _ trivial decsOk
  · rw [legsNew, legsOld]
    exact List.perm_append_comm
  · intro m h₁ h₂
    rw [hitems', hitems]
    simp only [List.mem_append, List.mem_cons, Sum.inr.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inr h)
      · exact absurd h h₂
      · exact Or.inl h
    · rintro (h | h | h)
      · exact Or.inr h
      · exact absurd h h₁
      · exact Or.inl (Or.inl h)

include inv in
/-- **A re-rooted record has the tensor of the old record** at colours of the two roots within range. -/
theorem StateInv.reroot_val (laws : KitLaws Kt letters decs) {v : VRec D} (hv : v ∈ st.verts) {r' : D}
    (hr : r' ∈ v.ds) (hb : st.black r' = true) (κ ℓ : ℕ → ℕ) (hq₁ : κ (st.cname r') < Kt.q)
    (hq₂ : κ (st.cname v.root) < Kt.q) :
    st.deco.vertexVal Kt (v.reroot st.cname r') κ ℓ = st.deco.vertexVal Kt v κ ℓ := by
  obtain ⟨WP, WQ, hitems, -, -, -, -⟩ := inv.reroot_split hv hr hb
  have shore : st.C.shore r' = st.C.shore v.root := inv.shore_of_mem hv hr
  have wf := (inv.tree_ok v hv).1
  have kin : st.cname r' ∈ v.tree.leaves := by
    rw [CTree.leaves_eq_items, hitems]
    simp
  have leavesNodup : v.tree.leaves.Nodup := (List.nodup_flatMap.mp inv.leaves_nodup).1 v hv
  have hH : st.cname r' ∉ (CTree.leaf (st.cname v.root)).leaves := by
    simp only [CTree.leaves, List.mem_singleton]
    intro same
    have := inv.cname_inj r' v.root hb (inv.root_black hv) same
    rw [this] at hr
    exact (List.nodup_cons.mp (inv.vert_nodup hv)).1 hr
  rw [v.reroot_of_mem st.cname r' hr]
  simp only [Deco.vertexVal]
  change CTree.val (Kt.strand (st.C.shore r')) (v.tree.rerootIn (st.cname r') (.leaf (st.cname v.root)))
      (κ (st.cname r')) κ ℓ = CTree.val (Kt.strand (st.C.shore v.root)) v.tree (κ (st.cname v.root)) κ ℓ
  rw [shore, CTree.val_rerootIn (laws.mate _) (st.cname r') _ hH v.tree wf kin leavesNodup _ hq₁ κ ℓ,
    Function.update_eq_self]
  simp only [CTree.val]
  exact sum_fin_indicator (fun p => CTree.val (Kt.strand (st.C.shore v.root)) v.tree p.val κ ℓ) hq₂

include inv in
/-- **The leaves of a root tree** are the names of the black corners of its vertex and the marks. -/
theorem StateInv.leaf_of_items {v : VRec D} (hv : v ∈ st.verts) {x : ℕ} (hx : x ∈ v.tree.leaves) :
    (∃ e ∈ v.ds, st.black e = true ∧ x = st.cname e) ∨ x = markOne ∨ x = markTwo := by
  rw [CTree.leaves_eq_items, inv.items v hv] at hx
  obtain ⟨item, hitem, hget⟩ := List.mem_filterMap.mp hx
  obtain ⟨items, hitems, hin⟩ := List.mem_flatten.mp hitem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hitems
  have hitem' : item = Sum.inr x := by
    cases item with
    | inl n => simp at hget
    | inr n => simpa using hget
  subst hitem'
  unfold OState.cornerItems at hin
  split_ifs at hin with hbe
  · exact Or.inl ⟨e, he, hbe, by simpa using hin⟩
  · rcases inv.seg_items e (by simpa using hbe) _ hin with ⟨n, hn⟩ | hn | hn
    · exact absurd hn (by simp)
    · exact Or.inr (Or.inl (Sum.inr_injective hn))
    · exact Or.inr (Or.inr (Sum.inr_injective hn))

include inv in
/-- The name of the root of a vertex is not a leaf of its tree. -/
theorem StateInv.root_not_leaf {v : VRec D} (hv : v ∈ st.verts) : st.cname v.root ∉ v.tree.leaves := by
  intro h
  rcases inv.leaf_of_items hv h with ⟨e, he, hbe, same⟩ | hm | hm
  · have := inv.cname_inj v.root e (inv.root_black hv) hbe same
    rw [← this] at he
    exact (List.nodup_cons.mp (inv.vert_nodup hv)).1 he
  · exact (inv.cname_mark _ (inv.root_black hv)).1 hm
  · exact (inv.cname_mark _ (inv.root_black hv)).2 hm

include inv in
/-- **The leaves of a re-rooted tree**: distinct, the old leaves and the name of the old root. -/
theorem StateInv.reroot_leaves {v : VRec D} (hv : v ∈ st.verts) {r' : D} (hr : r' ∈ v.ds)
    (hb : st.black r' = true) :
    (v.reroot st.cname r').tree.leaves.Nodup ∧
      ∀ x ∈ (v.reroot st.cname r').tree.leaves, x ∈ v.tree.leaves ∨ x = st.cname v.root := by
  obtain ⟨WP, WQ, hitems, hitems', -, -, -⟩ := inv.reroot_split hv hr hb
  set Pi := ((v.ds.take (v.ds.idxOf r')).map st.cornerItems).flatten
  set Qi := ((v.ds.drop (v.ds.idxOf r' + 1)).map st.cornerItems).flatten
  have old : v.tree.leaves = Pi.filterMap Sum.getRight? ++ st.cname r' :: Qi.filterMap Sum.getRight? := by
    rw [CTree.leaves_eq_items, hitems, List.filterMap_append, List.filterMap_cons]
    simp only [Sum.getRight?_inr]
  have new : (v.reroot st.cname r').tree.leaves =
      Qi.filterMap Sum.getRight? ++ st.cname v.root :: Pi.filterMap Sum.getRight? := by
    rw [CTree.leaves_eq_items, hitems', List.filterMap_append, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil]
    simp only [Sum.getRight?_inr, List.append_assoc, List.singleton_append]
  have nd : v.tree.leaves.Nodup := (List.nodup_flatMap.mp inv.leaves_nodup).1 v hv
  have notRoot := inv.root_not_leaf hv
  rw [old] at nd notRoot
  refine ⟨?_, fun x hx => ?_⟩
  · rw [new, List.nodup_middle]
    refine List.nodup_cons.mpr ⟨fun h => notRoot ?_, ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · exact List.mem_append_left _ h
    · have sub : (Pi.filterMap Sum.getRight? ++ Qi.filterMap Sum.getRight?).Nodup :=
        nd.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
      exact (List.perm_append_comm.nodup_iff).mp sub
  · rw [new] at hx
    rw [old]
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h | h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr h
    · exact Or.inl (Or.inl h)

end State

/-- **The state with its vertex records re-rooted** at the chosen darts (a record whose chosen dart is not among its
other darts is kept). -/
def OState.reroot (st : OState D) (r : VRec D → D) : OState D :=
  st.withRecords (st.verts.map fun v => v.reroot st.cname (r v)) st.blacks st.whites

section Reroot

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {r : VRec D → D}
  (hr : ∀ v ∈ st.verts, r v ∈ v.ds → st.black (r v) = true)

include inv hr in
/-- **Re-rooting keeps the value of the state.** -/
theorem OState.value_reroot (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.reroot r).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  simp only [OState.value, Frame.value]
  refine sumVars_congr_on _ _ _ _ _ fun κ hκ => sumVars_congr _ _ _ _ _ fun ℓ => ?_
  have verts : ((st.verts.map fun v => v.reroot st.cname (r v)).map fun v => st.deco.vertexVal Kt v κ ℓ).prod =
      (st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    simp only [Function.comp_apply]
    by_cases hmem : r v ∈ v.ds
    · exact inv.reroot_val laws hv hmem (hr v hv hmem) κ ℓ
        (hκ.1 _ (inv.cname_mem_corners (hr v hv hmem))) (hκ.1 _ (inv.cname_mem_corners (inv.root_black hv)))
    · rw [v.reroot_of_not_mem st.cname (r v) hmem]
  have lhs : (st.reroot r).frame.integrand Kt κ ℓ =
      ((st.verts.map fun v => v.reroot st.cname (r v)).map fun v => st.deco.vertexVal Kt v κ ℓ).prod *
        st.frame.hostProd Kt κ ℓ * st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ := rfl
  have rhs : st.frame.integrand Kt κ ℓ = (st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod *
        st.frame.hostProd Kt κ ℓ * st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ := rfl
  rw [lhs, rhs, verts]

include inv hr in
/-- **Re-rooting keeps the invariant of the state.** -/
theorem StateInv.reroot : StateInv Kt letters decs PM (st.reroot r) := by
  have keep : ∀ v ∈ st.verts, r v ∉ v.ds → v.reroot st.cname (r v) = v := fun v _ h =>
    v.reroot_of_not_mem st.cname (r v) h
  have darts : ∀ v ∈ st.verts, ∀ d,
      (d = (v.reroot st.cname (r v)).root ∨ d ∈ (v.reroot st.cname (r v)).ds) ↔ (d = v.root ∨ d ∈ v.ds) := by
    intro v _ d
    obtain ⟨j, e⟩ := v.reroot_list st.cname (r v)
    have := congrArg (d ∈ ·) e
    simp only [List.mem_cons, List.mem_rotate] at this
    exact Iff.of_eq this
  have marks : ∀ v ∈ st.verts, ∀ m, (m = markOne ∨ m = markTwo) →
      (Sum.inr m ∈ (v.reroot st.cname (r v)).tree.items ↔ Sum.inr m ∈ v.tree.items) := by
    intro v hv m hm
    by_cases hmem : r v ∈ v.ds
    · refine (inv.reroot_record hv hmem (hr v hv hmem)).2.2.2 m ?_ ?_
      · rcases hm with rfl | rfl
        · exact fun e => (inv.cname_mark _ (hr v hv hmem)).1 e.symm
        · exact fun e => (inv.cname_mark _ (hr v hv hmem)).2 e.symm
      · rcases hm with rfl | rfl
        · exact fun e => (inv.cname_mark _ (inv.root_black hv)).1 e.symm
        · exact fun e => (inv.cname_mark _ (inv.root_black hv)).2 e.symm
    · rw [keep v hv hmem]
  have markedSame : (st.reroot r).markedP = st.markedP := by
    funext d
    apply propext
    simp only [OState.markedP, OState.reroot, OState.withRecords, List.mem_map]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hd, hm⟩
      exact ⟨v, hv, (darts v hv d).mp hd, hm.imp ((marks v hv _ (Or.inl rfl)).mp)
        ((marks v hv _ (Or.inr rfl)).mp)⟩
    · rintro ⟨v, hv, hd, hm⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (darts v hv d).mpr hd, hm.imp ((marks v hv _ (Or.inl rfl)).mpr)
        ((marks v hv _ (Or.inr rfl)).mpr)⟩
  have legsPerm : ((st.verts.map fun v => v.reroot st.cname (r v)).flatMap fun v => v.tree.legs).Perm
      (st.verts.flatMap fun v => v.tree.legs) := by
    rw [List.flatMap_map]
    simp only [List.flatMap_def]
    refine flatten_map_perm_of_forall fun v hv => ?_
    by_cases hmem : r v ∈ v.ds
    · exact (inv.reroot_record hv hmem (hr v hv hmem)).2.2.1
    · rw [keep v hv hmem]
  have shoreSame : ∀ v ∈ st.verts, st.C.shore (v.reroot st.cname (r v)).root = st.C.shore v.root := by
    intro v hv
    by_cases hmem : r v ∈ v.ds
    · rw [v.reroot_of_mem st.cname (r v) hmem]
      exact inv.shore_of_mem hv hmem
    · rw [keep v hv hmem]
  have leavesOf : ∀ v ∈ st.verts, (v.reroot st.cname (r v)).tree.leaves.Nodup ∧
      ∀ x ∈ (v.reroot st.cname (r v)).tree.leaves, x ∈ v.tree.leaves ∨ x = st.cname v.root := by
    intro v hv
    by_cases hmem : r v ∈ v.ds
    · exact inv.reroot_leaves hv hmem (hr v hv hmem)
    · rw [keep v hv hmem]
      exact ⟨(List.nodup_flatMap.mp inv.leaves_nodup).1 v hv, fun x hx => Or.inl hx⟩
  have leavesNodup : ((st.verts.map fun v => v.reroot st.cname (r v)).flatMap fun v => v.tree.leaves).Nodup := by
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun v hv => (leavesOf v hv).1, ?_⟩
    have oldDis := (List.nodup_flatMap.mp inv.leaves_nodup).2
    have dartDis := (List.nodup_flatMap.mp inv.records.vertNodup).2
    rw [List.pairwise_map] at dartDis
    refine (oldDis.and dartDis).imp_of_mem fun {v w} hv hw ⟨dis, disd⟩ x hx₁ hx₂ => ?_
    have rootNotIn : ∀ u ∈ st.verts, ∀ u' ∈ st.verts, st.cname u'.root ∈ u.tree.leaves → u'.root ∈ u.ds := by
      intro u hu u' hu' h
      rcases inv.leaf_of_items hu h with ⟨e, he, hbe, same⟩ | hm | hm
      · rw [inv.cname_inj u'.root e (inv.root_black hu') hbe same]
        exact he
      · exact absurd hm (inv.cname_mark _ (inv.root_black hu')).1
      · exact absurd hm (inv.cname_mark _ (inv.root_black hu')).2
    rcases (leavesOf v hv).2 x hx₁ with h₁ | h₁ <;> rcases (leavesOf w hw).2 x hx₂ with h₂ | h₂
    · exact dis h₁ h₂
    · rw [h₂] at h₁
      exact disd (List.mem_cons_of_mem _ (rootNotIn v hv w hw h₁)) List.mem_cons_self
    · rw [h₁] at h₂
      exact disd List.mem_cons_self (List.mem_cons_of_mem _ (rootNotIn w hw v hv h₂))
    · have := inv.cname_inj v.root w.root (inv.root_black hv) (inv.root_black hw) (h₁.symm.trans h₂)
      exact disd List.mem_cons_self (this ▸ List.mem_cons_self)
  refine ⟨?_, inv.cname_inj, inv.cname_mark, inv.corners, ?_, inv.seg_items, ?_, leavesNodup, ?_,
    inv.fringe_ok, inv.piece_ok,
    inv.legs_nodup, ?_, inv.region_mem, inv.inner_marks, inv.pieces_shape, inv.outer_ok, ?_⟩
  · refine RecInv.of_rotations inv.records (fun v' h => ?_) (fun v' h => ?_)
      (fun L' h => ⟨L', h, 0, (List.rotate_zero L').symm⟩) (fun L' h => ⟨L', h, 0, (List.rotate_zero L').symm⟩)
      (fun L' h => ⟨L', h, 0, (List.rotate_zero L').symm⟩) ?_ (List.Perm.refl _)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, e⟩ := v.reroot_list st.cname (r v)
      exact ⟨(v.root, v.ds), List.mem_map.mpr ⟨v, hv, rfl⟩, j, e⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      by_cases hmem : r v ∈ v.ds
      · change st.black (v.reroot st.cname (r v)).root = true
        rw [v.reroot_of_mem st.cname (r v) hmem]
        exact hr v hv hmem
      · rw [keep v hv hmem]
        exact inv.root_black hv
    · change (((st.verts.map fun v => v.reroot st.cname (r v)).map fun v => (v.root, v.ds)).flatMap
          fun v => v.1 :: v.2).Perm ((st.verts.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2)
      rw [List.map_map, List.flatMap_map, List.flatMap_map]
      simp only [List.flatMap_def]
      refine flatten_map_perm_of_forall fun v _ => ?_
      obtain ⟨j, e⟩ := v.reroot_list st.cname (r v)
      simp only [Function.comp_apply]
      rw [e]
      exact List.rotate_perm _ _
  · intro v' h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    by_cases hmem : r v ∈ v.ds
    · exact (inv.reroot_record hv hmem (hr v hv hmem)).1
    · rw [keep v hv hmem]
      exact inv.items v hv
  · intro v' h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    by_cases hmem : r v ∈ v.ds
    · exact (inv.reroot_record hv hmem (hr v hv hmem)).2.1
    · rw [keep v hv hmem]
      exact inv.tree_ok v hv
  · intro v' h hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    change st.C.shore (v.reroot st.cname (r v)).root = false
    rw [shoreSame v hv]
    exact inv.marks_left v hv (hm.imp ((marks v hv _ (Or.inl rfl)).mp) ((marks v hv _ (Or.inr rfl)).mp))
  · refine List.Perm.trans ?_ inv.legs_obj
    exact (legsPerm.append (List.Perm.refl _)).append (List.Perm.refl _)
  · rw [markedSame]
    exact inv.sel

end Reroot

end SymPlGH.Decision.Even.Open
