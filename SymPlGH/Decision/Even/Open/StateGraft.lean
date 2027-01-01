module

public import SymPlGH.Decision.Even.Open.StateRootBare
public import SymPlGH.Decision.Even.Open.GraftStep

/-!
# The transfer of root grafts in the state

Theorem 14.10 (the grafts in the sector of the bigon become fringe maps of a host, each transfer by
`f_i P_i = P_i j_L(f)` or `g_j Q_j = Q_j j_R(g)`): the first children `gs` of the root COPY
vertex of a vertex, trees without leaves, leave the root tree and are appended, on the shore of the vertex, to the
fringes of the edge `right r` that ends at the root corner `r`, where the host reads them just before that corner
(`OState.graftOut`). Their legs leave the start of
the white corner `left⁻¹ r` after the root, which every reading takes right after the fringes of that edge, so every
reading is kept (`GraftData.reading`). The transfer keeps the invariant (`StateInv.graftOut`) and is a `GraftStep`
(`GraftData.step`), so it keeps the value (`OState.value_graftOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Runs with the same entries -/

section Runs

variable {D : Type}

/-- **A face listed as a cycle of the face walk keeps its reading** when the entries of its consecutive darts are
kept. -/
theorem Deco.reading_congr_step [Fintype D] [DecidableEq D] {S : PermutationSystem D} (dc dc' : Deco D) {L : List D}
    (hL : IsCycleList (facePerm S) L)
    (h : ∀ w w' : D, facePerm S w' = w → dc'.entry w w' = dc.entry w w') : dc'.reading L = dc.reading L := by
  unfold Deco.reading
  rw [List.getLast?_eq_some_getLast hL.ne_nil]
  exact Deco.chain_congr_pairs dc dc' _ L fun pr hpr => h pr.1 pr.2 (pairsOf_step hL pr hpr)

end Runs

/-! ### A prefix of legs before a leaf -/

/-- **A prefix of legs** of a contour that reads `S` and then a leaf (or nothing) lies in `S`. -/
theorem prefix_of_legs {G R S X : List Item} (hG : ∀ x ∈ G, ∃ n, x = Sum.inl n)
    (hX : X = [] ∨ ∃ k X', X = Sum.inr k :: X') (h : G ++ R = S ++ X) :
    S = G ++ S.drop G.length ∧ R = S.drop G.length ++ X := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hS, hR⟩ | ⟨c', hG', hX'⟩
  · subst hS
    rw [List.drop_left]
    exact ⟨rfl, hR⟩
  · cases c' with
    | nil =>
        rw [List.append_nil] at hG'
        rw [List.nil_append] at hX'
        rw [hG', List.drop_length, List.append_nil, List.nil_append]
        exact ⟨rfl, hX'.symm⟩
    | cons y c'' =>
        have hy : y ∈ G := by rw [hG']; exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨n, rfl⟩ := hG y hy
        rcases hX with hX | ⟨k, X', hX⟩
        · rw [hX] at hX'; simp at hX'
        · rw [hX] at hX'; simp at hX'

/-- The contour of a tree without leaves is its legs. -/
theorem items_of_leaves_nil {t : CTree} (h : t.leaves = []) : t.items = t.legs.map Sum.inl := by
  have hl := CTree.legs_eq_items t
  have hr := CTree.leaves_eq_items t
  rw [h] at hr
  rw [hl]
  have all : ∀ x ∈ t.items, ∃ n, x = Sum.inl n := by
    intro x hx
    cases x with
    | inl n => exact ⟨n, rfl⟩
    | inr m =>
        have : m ∈ t.items.filterMap Sum.getRight? := List.mem_filterMap.mpr ⟨_, hx, rfl⟩
        rw [← hr] at this
        exact absurd this List.not_mem_nil
  exact eq_map_inl_of_legs all

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The transfer -/

namespace OState

variable (st : OState D) (pre post : List (VRec D)) (r : D) (ds : List D) (gs rest : List CTree)

/-- **The root grafts of a vertex moved into the host**: the record `⟨r, ds, …⟩` keeps the children `rest` of its root
COPY vertex; the grafts `gs` are appended, on the shore of `r`, to the fringes of the edge `right r`, and their legs
leave the start of the white corner `left⁻¹ r` after the root. -/
def graftOut : OState D :=
  { st with
    verts := pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post
    seg := Function.update st.seg (st.S.left⁻¹ r) ((st.seg (st.S.left⁻¹ r)).drop (gs.flatMap CTree.legs).length)
    fringes := Function.update st.fringes (st.S.right r)
      (st.fringes (st.S.right r) ++ gs.map fun g => (st.C.shore r, g)) }

end OState

/-- **The data of a transfer of root grafts**: the record of the vertex with the grafts first under its root COPY
vertex, and the grafts without leaves. -/
structure GraftData (st : OState D) (pre post : List (VRec D)) (r : D) (ds : List D) (gs rest : List CTree) :
    Prop where
  verts : st.verts = pre ++ ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ :: post
  leafless : ∀ g ∈ gs, g.leaves = []

section Facts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {r : D} {ds : List D}
  {gs rest : List CTree} (dat : GraftData st pre post r ds gs rest)

include dat in
/-- The vertex record with the grafted forest is a vertex of the state. -/
theorem GraftData.mem : (⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_append_right _ List.mem_cons_self

include dat in
/-- The other vertex records are vertices of the state. -/
theorem GraftData.mem_other {u : VRec D} (hu : u ∈ pre ++ post) : u ∈ st.verts := by
  rw [dat.verts]
  rcases List.mem_append.mp hu with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

include inv dat in
/-- The other records hold none of the darts of the vertex. -/
theorem GraftData.disjoint {u : VRec D} (hu : u ∈ pre ++ post) {x : D} (hx : x ∈ u.root :: u.ds) :
    x ∉ r :: ds := by
  intro hxd
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have ne : u ≠ ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ := by
    intro e
    rw [e] at hu
    rw [List.nodup_append] at nd
    rcases List.mem_append.mp hu with h | h
    · exact nd.2.2 _ h _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp nd.2.1).1 h
  exact ne (inv.record_unique _ (dat.mem_other hu) _ dat.mem (decide_eq_true hx) (decide_eq_true hxd))

include inv dat in
/-- **The white corner after the root** heads the darts of the vertex, followed by a black corner if any. -/
theorem GraftData.ds_head : ∃ ds', ds = st.S.left⁻¹ r :: ds' ∧ st.black (st.S.left⁻¹ r) = false ∧
    ((ds'.map st.cornerItems).flatten = [] ∨ ∃ k X', (ds'.map st.cornerItems).flatten = Sum.inr k :: X') := by
  have cyc : IsCycleList st.S.left⁻¹ (r :: ds) :=
    inv.records.vertCycle (r, ds) (List.mem_map.mpr ⟨_, dat.mem, rfl⟩)
  have alt := inv.alt_darts dat.mem
  cases ds with
  | nil => exact absurd alt id
  | cons w ds' =>
      have hw : st.S.left⁻¹ r = w := by
        have h := cyc.2.2 0 (by simp only [List.length_cons]; omega)
        have e : (0 + 1) % (r :: w :: ds').length = 1 := Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
        simp only [e] at h
        exact h
      subst hw
      refine ⟨ds', rfl, ?_, ?_⟩
      · cases ds' with
        | nil => exact alt
        | cons b rest' =>
            obtain ⟨h₁, -⟩ := alt
            exact h₁
      · cases ds' with
        | nil => exact .inl rfl
        | cons b rest' =>
            right
            obtain ⟨-, hb, -⟩ := alt
            refine ⟨st.cname b, ((rest'.map st.cornerItems).flatten), ?_⟩
            simp [OState.cornerItems, hb]

/-- The legs of the grafts. -/
abbrev graftLegs (gs : List CTree) : List ℕ := gs.flatMap CTree.legs

include inv dat in
/-- **The white corner after the root starts with the legs of the grafts**, and the other children read the rest of
the contour. -/
theorem GraftData.split : ∃ ds', ds = st.S.left⁻¹ r :: ds' ∧ st.black (st.S.left⁻¹ r) = false ∧
    st.seg (st.S.left⁻¹ r) = (graftLegs gs).map Sum.inl ++ (st.seg (st.S.left⁻¹ r)).drop (graftLegs gs).length ∧
    rest.flatMap CTree.items =
      (st.seg (st.S.left⁻¹ r)).drop (graftLegs gs).length ++ (ds'.map st.cornerItems).flatten := by
  obtain ⟨ds', hds, hw, hX⟩ := dat.ds_head inv
  have hT := inv.items _ dat.mem
  rw [hds] at hT
  simp only [CTree.items, CForest.items_ofList, List.flatMap_append, List.map_cons, List.flatten_cons,
    OState.cornerItems, hw, Bool.false_eq_true, ↓reduceIte] at hT
  have hgs : gs.flatMap CTree.items = (graftLegs gs).map Sum.inl := by
    simp only [graftLegs, List.map_flatMap]
    exact List.flatMap_congr fun g hg => items_of_leaves_nil (dat.leafless g hg)
  rw [hgs] at hT
  have hlen : ((graftLegs gs).map Sum.inl : List Item).length = (graftLegs gs).length := List.length_map _
  obtain ⟨h₁, h₂⟩ := prefix_of_legs (fun x hx => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨n, rfl⟩) hX hT
  rw [hlen] at h₁ h₂
  exact ⟨ds', hds, hw, h₁, h₂⟩

/-! #### The readings -/

/-- The fringe legs after the transfer. -/
theorem OState.graftOut_fringeLegs (x : D) :
    (st.graftOut pre post r ds gs rest).deco.fringeLegs x =
      if x = st.S.right r then st.deco.fringeLegs x ++ graftLegs gs else st.deco.fringeLegs x := by
  by_cases hx : x = st.S.right r
  · subst hx
    rw [ite_eq_left rfl]
    show ((Function.update st.fringes (st.S.right r)
      (st.fringes (st.S.right r) ++ gs.map fun g => (st.C.shore r, g))) (st.S.right r)).flatMap _ = _
    rw [Function.update_self, List.flatMap_append, List.flatMap_map]
    rfl
  · rw [ite_eq_right hx]
    show ((Function.update st.fringes (st.S.right r)
      (st.fringes (st.S.right r) ++ gs.map fun g => (st.C.shore r, g))) x).flatMap _ = _
    rw [Function.update_of_ne hx]
    rfl

include inv dat in
/-- **The entries are kept** along the face walk. -/
theorem GraftData.entry {w w' : D} (hw : facePerm st.S w' = w) :
    (st.graftOut pre post r ds gs rest).deco.entry w w' = st.deco.entry w w' := by
  obtain ⟨ds', -, -, hseg, -⟩ := dat.split inv
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have hstep : st.S.left (st.S.right w') = w := hw
  have hseg' : ∀ x, (st.graftOut pre post r ds gs rest).deco.seg x =
      if x = st.S.left⁻¹ r then (st.seg (st.S.left⁻¹ r)).drop (graftLegs gs).length else st.seg x := by
    intro x
    show Function.update st.seg (st.S.left⁻¹ r) _ x = _
    by_cases hx : x = st.S.left⁻¹ r
    · rw [hx, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne hx, ite_eq_right hx]
  show ((st.graftOut pre post r ds gs rest).deco.fringeLegs (st.S.right w)).map Sum.inl ++
      (st.graftOut pre post r ds gs rest).deco.seg (st.S.right w') =
    (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.seg (st.S.right w')
  rw [OState.graftOut_fringeLegs, hseg']
  by_cases hwr : w = r
  · have hw' : st.S.right w' = st.S.left⁻¹ r := by
      rw [← hwr, ← hstep]
      simp
    rw [hwr, ite_eq_left rfl, hw', ite_eq_left rfl, List.map_append, List.append_assoc, ← hseg]
  · have h₁ : st.S.right w ≠ st.S.right r := fun e => hwr (inv'.injective e)
    have h₂ : st.S.right w' ≠ st.S.left⁻¹ r := by
      intro e
      apply hwr
      rw [← hstep, e]
      simp
    rw [ite_eq_right h₁, ite_eq_right h₂]

include inv dat in
/-- **Every face listed along the face walk keeps its reading.** -/
theorem GraftData.reading {L : List D} (hL : IsCycleList (facePerm st.S) L) :
    (st.graftOut pre post r ds gs rest).deco.reading L = st.deco.reading L :=
  Deco.reading_congr_step _ _ hL fun _ _ h => dat.entry inv h

include inv dat in
/-- The pieces of the outer region keep their readings. -/
theorem GraftData.pieceReading {P : Piece D} (hP : P ∈ st.pieces) :
    (st.graftOut pre post r ds gs rest).deco.pieceReading P = st.deco.pieceReading P := by
  cases P with
  | face L =>
      have hL : L ∈ facePieces st.pieces := mem_facePieces hP
      exact dat.reading inv (inv.records.outerCycle L hL).1
  | tree m t => rfl

include inv dat in
/-- **The outer reading is kept.** -/
theorem GraftData.outerReading :
    (st.graftOut pre post r ds gs rest).frame.outerReading = st.frame.outerReading := by
  unfold Frame.outerReading
  have hp : (st.graftOut pre post r ds gs rest).frame.pieces = st.pieces := rfl
  have hp₀ : st.frame.pieces = st.pieces := rfl
  rw [hp, hp₀]
  match h : st.pieces with
  | [] => rfl
  | [P] =>
      show afterMark ((st.graftOut pre post r ds gs rest).deco.pieceReading P) markOne =
        afterMark (st.deco.pieceReading P) markOne
      rw [dat.pieceReading inv (by rw [h]; exact List.mem_singleton_self P)]
  | [P₁, P₂] =>
      show afterMark ((st.graftOut pre post r ds gs rest).deco.pieceReading P₁) markOne ++
          afterMark ((st.graftOut pre post r ds gs rest).deco.pieceReading P₂) markTwo =
        afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
      rw [dat.pieceReading inv (by rw [h]; exact List.mem_cons_self),
        dat.pieceReading inv (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)]
  | _ :: _ :: _ :: _ => rfl

/-! #### The trees -/

include inv dat in
/-- The children of the root COPY vertex are well formed, read their letters node by node and their decoders. -/
theorem GraftData.children_ok : ∀ t ∈ gs ++ rest, t.WF (Kt.strand (st.C.shore r)) letters ∧
    t.NodesRead (Kt.strand (st.C.shore r)) st.ltr ∧ t.DecsIn (decs (st.C.shore r)) := by
  obtain ⟨hwf, hword, hdecs⟩ := inv.tree_ok _ dat.mem
  have hwf' : (CForest.ofList (gs ++ rest)).WF (Kt.strand (st.C.shore r)) letters := hwf
  have hread : (CTree.copy (CForest.ofList (gs ++ rest))).NodesRead (Kt.strand (st.C.shore r)) st.ltr :=
    (CTree.nodesRead_iff st.ltr _ hwf).mp hword.symm
  have hread' : (CForest.ofList (gs ++ rest)).NodesRead (Kt.strand (st.C.shore r)) st.ltr := hread
  have hdecs' : (CForest.ofList (gs ++ rest)).DecsIn (decs (st.C.shore r)) := hdecs
  intro t ht
  exact ⟨(CForest.WF_ofList _ _).mp hwf' t ht, (CForest.nodesRead_ofList st.ltr _).mp hread' t ht,
    (CForest.decsIn_ofList _ _).mp hdecs' t ht⟩

include inv dat in
/-- A child of the root COPY vertex reads the letters of its legs. -/
theorem GraftData.child_word {t : CTree} (ht : t ∈ gs ++ rest) :
    t.word (Kt.strand (st.C.shore r)) = st.legWord t.legs := by
  obtain ⟨hw, hr, -⟩ := dat.children_ok inv t ht
  exact ((CTree.nodesRead_iff st.ltr t hw).mpr hr).symm

include dat in
/-- The records of darts are kept. -/
theorem GraftData.verts_darts :
    (st.graftOut pre post r ds gs rest).verts.map (fun v => (v.root, v.ds)) =
      st.verts.map (fun v => (v.root, v.ds)) := by
  show (pre ++ ⟨r, ds, _⟩ :: post).map _ = _
  rw [dat.verts]
  simp

include dat in
/-- The new tree carries the marks of the old one. -/
theorem GraftData.marks (m : ℕ) : Sum.inr m ∈ (CTree.copy (CForest.ofList rest)).items ↔
    Sum.inr m ∈ (CTree.copy (CForest.ofList (gs ++ rest))).items := by
  simp only [CTree.items, CForest.items_ofList, List.flatMap_append, List.mem_append]
  constructor
  · exact Or.inr
  · rintro (h | h)
    · exfalso
      obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp h
      rw [items_of_leaves_nil (dat.leafless g hg)] at hm
      simp at hm
    · exact h

include inv dat in
/-- **The contours of the trees after the transfer** are read by their corners. -/
theorem GraftData.items : ∀ u ∈ (st.graftOut pre post r ds gs rest).verts,
    u.tree.items = (u.ds.map (st.graftOut pre post r ds gs rest).cornerItems).flatten := by
  obtain ⟨ds', hds, hw, -, hrest⟩ := dat.split inv
  have keep : ∀ x, x ≠ st.S.left⁻¹ r → (st.graftOut pre post r ds gs rest).cornerItems x = st.cornerItems x := by
    intro x hx
    show (if st.black x then [Sum.inr (st.cname x)] else Function.update st.seg (st.S.left⁻¹ r) _ x) = _
    rw [Function.update_of_ne hx]
    rfl
  have w₀ : (st.graftOut pre post r ds gs rest).cornerItems (st.S.left⁻¹ r) =
      (st.seg (st.S.left⁻¹ r)).drop (graftLegs gs).length := by
    show (if st.black (st.S.left⁻¹ r) then _ else Function.update st.seg (st.S.left⁻¹ r) _ (st.S.left⁻¹ r)) = _
    rw [hw, Function.update_self]
    rfl
  have other : ∀ u ∈ pre ++ post,
      u.tree.items = (u.ds.map (st.graftOut pre post r ds gs rest).cornerItems).flatten := by
    intro u hu
    rw [inv.items u (dat.mem_other hu)]
    congr 1
    refine List.map_congr_left fun x hx => (keep x fun e => ?_).symm
    exact dat.disjoint inv hu (List.mem_cons_of_mem _ hx) (by rw [e, hds]; simp)
  intro u hu
  change u ∈ pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post at hu
  rcases List.mem_append.mp hu with h | h
  · exact other u (List.mem_append_left _ h)
  rcases List.mem_cons.mp h with rfl | h
  · have hnd : st.S.left⁻¹ r ∉ ds' := by
      have hn : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup dat.mem)).2
      rw [hds] at hn
      exact (List.nodup_cons.mp hn).1
    have key : ∀ l : List D, l = st.S.left⁻¹ r :: ds' →
        (l.map (st.graftOut pre post r ds gs rest).cornerItems).flatten =
          (st.seg (st.S.left⁻¹ r)).drop (graftLegs gs).length ++ (ds'.map st.cornerItems).flatten := by
      rintro l rfl
      rw [List.map_cons, List.flatten_cons, w₀]
      congr 2
      exact List.map_congr_left fun x hx => keep x fun e => hnd (by rw [← e]; exact hx)
    show (CForest.ofList rest).items = (ds.map (st.graftOut pre post r ds gs rest).cornerItems).flatten
    rw [CForest.items_ofList, hrest, key ds hds]
  · exact other u (List.mem_append_right _ h)

/-- The white corners after the transfer. -/
theorem OState.graftOut_seg (x : D) : (st.graftOut pre post r ds gs rest).seg x =
    if x = st.S.left⁻¹ r then (st.seg (st.S.left⁻¹ r)).drop (graftLegs gs).length else st.seg x := by
  show Function.update st.seg (st.S.left⁻¹ r) _ x = _
  by_cases hx : x = st.S.left⁻¹ r
  · subst hx; rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne hx, ite_eq_right hx]

include inv in
/-- **The white corners after the transfer hold legs and marks only.** -/
theorem GraftData.seg_items : ∀ e, (st.graftOut pre post r ds gs rest).black e = false →
    ∀ x ∈ (st.graftOut pre post r ds gs rest).seg e,
      (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro e he x hx
  rw [OState.graftOut_seg] at hx
  by_cases h : e = st.S.left⁻¹ r
  · rw [ite_eq_left h] at hx
    subst h
    exact inv.seg_items _ he x (List.mem_of_mem_drop hx)
  · rw [ite_eq_right h] at hx
    exact inv.seg_items e he x hx

include inv dat in
/-- After grafting, the tree of every vertex is well formed, its word is the leg word of its legs,
    and its decoders are among those of its shore. -/
theorem GraftData.tree_ok : ∀ v ∈ (st.graftOut pre post r ds gs rest).verts,
    v.tree.WF (Kt.strand (st.C.shore v.root)) letters ∧
      v.tree.word (Kt.strand (st.C.shore v.root)) = st.legWord v.tree.legs ∧
      v.tree.DecsIn (decs (st.C.shore v.root)) := by
  intro v hv
  change v ∈ pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post at hv
  rcases List.mem_append.mp hv with h | h
  · exact inv.tree_ok v (dat.mem_other (List.mem_append_left _ h))
  rcases List.mem_cons.mp h with rfl | h
  · have ok : ∀ t ∈ rest, t.WF (Kt.strand (st.C.shore r)) letters ∧
        t.NodesRead (Kt.strand (st.C.shore r)) st.ltr ∧ t.DecsIn (decs (st.C.shore r)) :=
      fun t ht => dat.children_ok inv t (List.mem_append_right _ ht)
    have hwf : (CTree.copy (CForest.ofList rest)).WF (Kt.strand (st.C.shore r)) letters :=
      (CForest.WF_ofList _ rest).mpr fun t ht => (ok t ht).1
    refine ⟨hwf, ((CTree.nodesRead_iff st.ltr _ hwf).mpr ?_).symm, ?_⟩
    · exact (CForest.nodesRead_ofList st.ltr rest).mpr fun t ht => (ok t ht).2.1
    · exact (CForest.decsIn_ofList _ rest).mpr fun t ht => (ok t ht).2.2
  · exact inv.tree_ok v (dat.mem_other (List.mem_append_right _ h))

include inv dat in
/-- After grafting, the leaves of all trees are distinct. -/
theorem GraftData.leaves_nodup :
    ((st.graftOut pre post r ds gs rest).verts.flatMap fun v => v.tree.leaves).Nodup := by
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  have e : (CTree.copy (CForest.ofList rest)).leaves = (CTree.copy (CForest.ofList (gs ++ rest))).leaves := by
    simp only [CTree.leaves, CForest.leaves_ofList, List.flatMap_append]
    rw [List.flatMap_eq_nil_iff.mpr dat.leafless, List.nil_append]
  show ((pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post).flatMap fun v => v.tree.leaves).Nodup
  simp only [List.flatMap_append, List.flatMap_cons] at h ⊢
  rw [e]
  exact h

include inv dat in
/-- After grafting, every tree carrying a mark is rooted on the left shore. -/
theorem GraftData.marks_left : ∀ v ∈ (st.graftOut pre post r ds gs rest).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) → st.C.shore v.root = false := by
  intro v hv hm
  change v ∈ pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post at hv
  rcases List.mem_append.mp hv with h | h
  · exact inv.marks_left v (dat.mem_other (List.mem_append_left _ h)) hm
  rcases List.mem_cons.mp h with rfl | h
  · have hm' : Sum.inr markOne ∈ (CTree.copy (CForest.ofList rest)).items ∨
        Sum.inr markTwo ∈ (CTree.copy (CForest.ofList rest)).items := hm
    rw [dat.marks, dat.marks] at hm'
    exact inv.marks_left ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ dat.mem hm'
  · exact inv.marks_left v (dat.mem_other (List.mem_append_right _ h)) hm

include inv dat in
/-- After grafting, every fringe has no leaves, is well formed, has as word the leg word of its
    legs, and has its decoders among those of its shore. -/
theorem GraftData.fringe_ok : ∀ e, ∀ f ∈ (st.graftOut pre post r ds gs rest).fringes e,
    f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧
      f.2.DecsIn (decs f.1) := by
  intro e f hf
  change f ∈ Function.update st.fringes (st.S.right r)
    (st.fringes (st.S.right r) ++ gs.map fun g => (st.C.shore r, g)) e at hf
  by_cases he : e = st.S.right r
  · subst he
    rw [Function.update_self] at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact inv.fringe_ok _ f hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      obtain ⟨hw, -, hd⟩ := dat.children_ok inv g (List.mem_append_left _ hg)
      exact ⟨dat.leafless g hg, hw, dat.child_word inv (List.mem_append_left _ hg), hd⟩
  · rw [Function.update_of_ne he] at hf
    exact inv.fringe_ok e f hf

/-- Changing one listed entry of a flat map at a dart listed once moves its added names to the end. -/
theorem flatMap_update_perm {α : Type} [DecidableEq α] (f : α → List ℕ) (x : α) (G : List ℕ) :
    ∀ {Ls : List α}, Ls.Nodup → x ∈ Ls →
      (Ls.flatMap fun y => if y = x then f y ++ G else f y).Perm (Ls.flatMap f ++ G)
  | [], _, h => absurd h List.not_mem_nil
  | y :: Ls, hnd, hx => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      by_cases hy : y = x
      · have same : (Ls.flatMap fun z => if z = x then f z ++ G else f z) = Ls.flatMap f :=
          List.flatMap_congr fun z hz => ite_eq_right fun e => hnd'.1 (by rw [hy, ← e]; exact hz)
        rw [ite_eq_left hy, same]
        exact List.perm_iff_count.mpr fun n => by simp only [List.count_append]; omega
      · rw [ite_eq_right hy, List.append_assoc]
        exact (flatMap_update_perm f x G hnd'.2
          ((List.mem_cons.mp hx).resolve_left fun e => hy e.symm)).append_left _

include inv dat in
/-- After grafting, the object legs are a permutation of the legs. -/
theorem GraftData.legs_obj :
    (st.graftOut pre post r ds gs rest).objLegs.Perm (st.graftOut pre post r ds gs rest).legs := by
  have hcol : st.C.faceColour (st.S.right r) = true := by
    have h₁ := st.C.colourAtFace (st.S.right r)
    have h₂ : (st.S.left * st.S.right) (st.S.right r) = st.S.left r := by
      simp only [Equiv.Perm.mul_apply, st.C.pairInvolutive r]
    rw [h₂] at h₁
    rw [← h₁]
    exact inv.root_black dat.mem
  obtain ⟨L, hL, heL⟩ := inv.mem_blacks_of_colour hcol
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have hfr : (st.blacks.flatten.flatMap fun x => (st.graftOut pre post r ds gs rest).deco.fringeLegs x).Perm
      (st.blacks.flatten.flatMap (fun x => st.deco.fringeLegs x) ++ graftLegs gs) := by
    have e : (fun x => (st.graftOut pre post r ds gs rest).deco.fringeLegs x) =
        fun x => if x = st.S.right r then st.deco.fringeLegs x ++ graftLegs gs else st.deco.fringeLegs x :=
      funext fun x => OState.graftOut_fringeLegs x
    rw [e]
    exact flatMap_update_perm _ _ _ flat (List.mem_flatten.mpr ⟨L, hL, heL⟩)
  have old := inv.legs_obj
  rw [List.perm_iff_count] at old hfr ⊢
  intro n
  have h₁ := old n
  have h₂ := hfr n
  unfold OState.objLegs at h₁ ⊢
  rw [dat.verts] at h₁
  change List.count n ((pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post).flatMap (fun v => v.tree.legs) ++
    st.blacks.flatten.flatMap (fun e => (st.graftOut pre post r ds gs rest).deco.fringeLegs e) ++
    (treePieces st.pieces).flatMap CTree.legs) = List.count n st.legs
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append, CTree.legs, CForest.legs_ofList,
    graftLegs] at h₁ h₂ ⊢
  omega

include dat in
/-- Grafting keeps the marked piece. -/
theorem GraftData.markedP : (st.graftOut pre post r ds gs rest).markedP = st.markedP := by
  funext d
  apply propext
  unfold OState.markedP
  constructor
  · rintro ⟨v, hv, hd, hm⟩
    change v ∈ pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post at hv
    rcases List.mem_append.mp hv with h | h
    · exact ⟨v, dat.mem_other (List.mem_append_left _ h), hd, hm⟩
    rcases List.mem_cons.mp h with rfl | h
    · have hm' : Sum.inr markOne ∈ (CTree.copy (CForest.ofList rest)).items ∨
          Sum.inr markTwo ∈ (CTree.copy (CForest.ofList rest)).items := hm
      rw [dat.marks, dat.marks] at hm'
      exact ⟨_, dat.mem, hd, hm'⟩
    · exact ⟨v, dat.mem_other (List.mem_append_right _ h), hd, hm⟩
  · rintro ⟨v, hv, hd, hm⟩
    rw [dat.verts] at hv
    rcases List.mem_append.mp hv with h | h
    · exact ⟨v, List.mem_append_left _ h, hd, hm⟩
    rcases List.mem_cons.mp h with rfl | h
    · have hm' : Sum.inr markOne ∈ (CTree.copy (CForest.ofList (gs ++ rest))).items ∨
          Sum.inr markTwo ∈ (CTree.copy (CForest.ofList (gs ++ rest))).items := hm
      rw [← dat.marks, ← dat.marks] at hm'
      exact ⟨_, List.mem_append_right _ List.mem_cons_self, hd, hm'⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_cons_of_mem _ h), hd, hm⟩

include inv dat in
/-- **The invariant after the transfer of root grafts.** -/
theorem StateInv.graftOut : StateInv Kt letters decs PM (st.graftOut pre post r ds gs rest) where
  records := by
    have h := inv.records
    rw [← dat.verts_darts] at h
    exact h
  cname_inj := inv.cname_inj
  cname_mark := inv.cname_mark
  corners := inv.corners
  items := dat.items inv
  seg_items := GraftData.seg_items inv
  tree_ok := dat.tree_ok inv
  leaves_nodup := dat.leaves_nodup inv
  marks_left := dat.marks_left inv
  fringe_ok := dat.fringe_ok inv
  piece_ok := inv.piece_ok
  legs_nodup := inv.legs_nodup
  legs_obj := dat.legs_obj inv
  region_mem := fun w hw => by
    rw [show (st.graftOut pre post r ds gs rest).deco.reading w.ds = st.deco.reading w.ds from
      dat.reading inv (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w, hw, rfl⟩)).1]
    exact inv.region_mem w hw
  inner_marks := fun w hw => by
    rw [show (st.graftOut pre post r ds gs rest).deco.reading w.ds = st.deco.reading w.ds from
      dat.reading inv (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w, hw, rfl⟩)).1]
    exact inv.inner_marks w hw
  pieces_shape := by
    rcases inv.pieces_shape with ⟨P, hP, h₁, h₂⟩ | ⟨P₁, P₂, hP, h₁, h₂⟩
    · have e := dat.pieceReading inv (P := P) (by rw [hP]; exact List.mem_singleton_self P)
      exact .inl ⟨P, hP, by rw [e]; exact h₁, by rw [e]; exact h₂⟩
    · have e₁ := dat.pieceReading inv (P := P₁) (by rw [hP]; exact List.mem_cons_self)
      have e₂ := dat.pieceReading inv (P := P₂) (by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      exact .inr ⟨P₁, P₂, hP, by rw [e₁]; exact h₁, by rw [e₂]; exact h₂⟩
  outer_ok := by
    have h := inv.outer_ok
    unfold OState.OuterPlane at h ⊢
    rw [dat.outerReading inv]
    exact h
  sel := by
    show OpenSelectorData st.S st.C st.OuterP (st.graftOut pre post r ds gs rest).markedP
    rw [dat.markedP]
    exact inv.sel

/-! #### The step -/

include inv dat in
/-- **The transfer of root grafts is a step of the state** (`GraftStep`). -/
theorem GraftData.exists_step : Nonempty (GraftStep Kt st.frame (st.graftOut pre post r ds gs rest).frame) := by
  have hcol : st.C.faceColour (st.S.right r) = true := by
    have h₁ := st.C.colourAtFace (st.S.right r)
    have h₂ : (st.S.left * st.S.right) (st.S.right r) = st.S.left r := by
      simp only [Equiv.Perm.mul_apply, st.C.pairInvolutive r]
    rw [h₂] at h₁
    rw [← h₁]
    exact inv.root_black dat.mem
  obtain ⟨L, hL, heL⟩ := inv.mem_blacks_of_colour hcol
  obtain ⟨preB, postB, hB⟩ := List.append_of_mem hL
  obtain ⟨L₁, L₂, hL'⟩ := List.append_of_mem heL
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have flat' : (preB.flatten ++ ((L₁ ++ st.S.right r :: L₂) ++ postB.flatten)).Nodup := by
    rw [hB, hL'] at flat
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using flat
  have once : st.S.right r ∉ L₁ ∧ st.S.right r ∉ L₂ ∧ ∀ L ∈ preB ++ postB, st.S.right r ∉ L := by
    obtain ⟨-, hmid, hdisj⟩ := List.nodup_append.mp flat'
    obtain ⟨hL₁₂, -, hdisj₂⟩ := List.nodup_append.mp hmid
    obtain ⟨-, hcons, hdisj₁⟩ := List.nodup_append.mp hL₁₂
    have he : st.S.right r ∈ L₁ ++ st.S.right r :: L₂ := List.mem_append_right _ List.mem_cons_self
    refine ⟨fun h => hdisj₁ _ h _ List.mem_cons_self rfl, (List.nodup_cons.mp hcons).1, fun L hL h => ?_⟩
    rcases List.mem_append.mp hL with hL | hL
    · exact hdisj _ (List.mem_flatten.mpr ⟨L, hL, h⟩) _ (List.mem_append_left _ he) rfl
    · exact hdisj₂ _ he _ (List.mem_flatten.mpr ⟨L, hL, h⟩) rfl
  have hregion : ∀ (κ ℓ : ℕ → ℕ), (st.graftOut pre post r ds gs rest).frame.regionProd ℓ *
      (st.graftOut pre post r ds gs rest).frame.outerVal Kt κ ℓ = st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ := by
    intro κ ℓ
    have hw : (st.graftOut pre post r ds gs rest).frame.regionProd ℓ = st.frame.regionProd ℓ := by
      simp only [Frame.regionProd]
      congr 1
      refine List.map_congr_left fun w hw => ?_
      show w.R ((itemLegs ((st.graftOut pre post r ds gs rest).deco.reading w.ds)).map ℓ) =
        w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)
      rw [dat.reading inv (inv.records.whiteCycle _ (List.mem_map.mpr ⟨w, hw, rfl⟩)).1]
    have ho : (st.graftOut pre post r ds gs rest).frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ ℓ := by
      simp only [Frame.outerVal]
      rw [dat.outerReading inv]
      rfl
    rw [hw, ho]
  exact ⟨{
    pre := pre
    post := post
    r := r
    ds := ds
    gs := gs
    rest := rest
    e := st.S.right r
    preB := preB
    postB := postB
    L₁ := L₁
    L₂ := L₂
    verts := dat.verts
    verts' := rfl
    blacks := by rw [← hL']; exact hB
    blacks' := rfl
    e_once := once
    right_e := st.C.pairInvolutive r
    right' := rfl
    shore' := rfl
    cname' := rfl
    fringes' := rfl
    corners' := rfl
    legs' := rfl
    ltr_old := fun _ _ => rfl
    region := hregion }⟩

include inv dat in
/-- **The transfer of root grafts keeps the value** (Theorem 14.10). -/
theorem OState.value_graftOut (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.graftOut pre post r ds gs rest).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  obtain ⟨step⟩ := dat.exists_step inv
  exact (step.value_eq laws.hadamard laws.q_ne m₁ m₂).symm

end Facts

end SymPlGH.Decision.Even.Open
