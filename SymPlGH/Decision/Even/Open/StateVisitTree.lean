module

public import SymPlGH.Decision.Even.Open.StateVisit
public import SymPlGH.Decision.Even.Open.MarkInv

/-!
# The host visit in the state: trees, legs and the invariant

Theorem 14.10, on the open state. The trees after the host visit carry the strips of the visits on the
stems of their corner leaves (`visitStrip`) and above their roots: their contours read the white corners after the
visit (`VisitData.vis_items`, from `contour_visits`), they keep their leaves and marks, and they are well formed with
the word of the stack (`VisitData.vis_tree_ok`); the replayed fringes are well formed (`VisitData.vis_fringe_ok`).
The legs after the visit are the old legs and the new names, and the visit keeps the invariant (`StateInv.visitHost`).
It keeps the names read by the outer region up to order, so each mark is read once (`VisitData.marks_once`), and it
keeps the tree pieces (`OState.visitHost_rootsFirst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Trees with visits -/

/-- **The contour of a tree substituted at its leaves, read by the name of each leaf.** -/
def substItems (subs : List (ℕ × CTree)) : Item → List Item
  | .inl n => [.inl n]
  | .inr k => match subs.find? (fun s => s.1 == k) with
    | some s => s.2.items
    | none => [.inr k]

/-- Substituting with an empty list keeps every item. -/
theorem substItems_nil : ∀ i : Item, substItems [] i = [i]
  | .inl _ => rfl
  | .inr _ => rfl

/-- **The contour of trees in place of several leaves**, each holding no other leaf name. -/
theorem items_substMany : ∀ (subs : List (ℕ × CTree)) (t : CTree), (subs.map Prod.fst).Nodup →
    (∀ s ∈ subs, ∀ k', Sum.inr k' ∈ s.2.items → k' = s.1) →
    (t.substMany subs).items = t.items.flatMap (substItems subs)
  | [], t, _, _ => by
      simp only [CTree.substMany]
      conv_lhs => rw [← List.flatMap_singleton' t.items]
      exact List.flatMap_congr fun i _ => (substItems_nil i).symm
  | s :: rest, t, hnd, hs => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [CTree.substMany]
      rw [items_substMany rest _ hnd.2 (fun s' h' => hs s' (List.mem_cons_of_mem _ h')), CTree.items_substAt,
        List.flatMap_assoc]
      refine List.flatMap_congr fun i _ => ?_
      by_cases hi : i = Sum.inr s.1
      · subst hi
        rw [ite_eq_left rfl]
        have hown : s.2.items.flatMap (substItems rest) = s.2.items := by
          conv_rhs => rw [← List.flatMap_singleton' s.2.items]
          refine List.flatMap_congr fun j hj => ?_
          cases j with
          | inl n => rfl
          | inr k =>
              have hk : k = s.1 := hs s List.mem_cons_self k hj
              subst hk
              have : rest.find? (fun s' => s'.1 == s.1) = none := by
                rw [List.find?_eq_none]
                intro s' hs' hsk
                exact hnd.1 (by simp only [beq_iff_eq] at hsk; rw [← hsk]; exact List.mem_map_of_mem hs')
              simp [substItems, this]
        rw [hown]
        simp [substItems]
      · rw [ite_eq_right hi, List.flatMap_singleton]
        cases i with
        | inl n => rfl
        | inr k =>
            have hk : s.1 ≠ k := fun e => hi (by rw [e])
            simp [substItems, hk]

/-- The contour of the strip of a visit: the leaving side, the leaf, the entering side. -/
theorem items_visitStrip (W : Word) (x y : List ℕ) (k : ℕ) :
    (visitStrip W x y k).items = y.map Sum.inl ++ Sum.inr k :: x.map Sum.inl := by
  simp [visitStrip, CTree.items]

/-- A name read in place of an item is the name of the item, when each tree in place of a leaf holds no other name. -/
theorem eq_inr_of_mem_substItems {subs : List (ℕ × CTree)}
    (hown : ∀ s ∈ subs, ∀ k', Sum.inr k' ∈ s.2.items → k' = s.1) {i : Item} {m : ℕ}
    (h : Sum.inr m ∈ substItems subs i) : i = Sum.inr m := by
  cases i with
  | inl n => simp [substItems] at h
  | inr k =>
      cases hf : subs.find? (fun s => s.1 == k) with
      | none =>
          simp only [substItems, hf, List.mem_singleton, Sum.inr.injEq] at h
          rw [h]
      | some s =>
          simp only [substItems, hf] at h
          have hk := List.find?_some hf
          simp only [beq_iff_eq] at hk
          rw [hown s (List.mem_of_find?_eq_some hf) m h, hk]

/-- A name is read in place of itself, when each tree in place of a leaf holds the name of the leaf. -/
theorem inr_mem_substItems {subs : List (ℕ × CTree)} (hself : ∀ s ∈ subs, Sum.inr s.1 ∈ s.2.items) (m : ℕ) :
    Sum.inr m ∈ substItems subs (Sum.inr m) := by
  cases hf : subs.find? (fun s => s.1 == m) with
  | none => simp [substItems, hf]
  | some s =>
      simp only [substItems, hf]
      have hk := List.find?_some hf
      simp only [beq_iff_eq] at hk
      rw [← hk]
      exact hself s (List.mem_of_find?_eq_some hf)

/-- A name of no substituted leaf is read in place of itself. -/
theorem substItems_of_none {subs : List (ℕ × CTree)} {k : ℕ} (h : ∀ s ∈ subs, s.1 ≠ k) :
    substItems subs (Sum.inr k) = [Sum.inr k] := by
  have hn : subs.find? (fun s => s.1 == k) = none := by
    rw [List.find?_eq_none]
    intro s hs hsk
    exact h s hs (by simpa using hsk)
  simp [substItems, hn]

/-- The legs of a list of items starting with a name. -/
theorem itemLegs_cons_inr (k : ℕ) (l : List Item) : itemLegs (Sum.inr k :: l) = itemLegs l := rfl

/-- The empty item list has no legs. -/
theorem itemLegs_nil : itemLegs [] = [] := rfl

/-- **The contour of a vertex with visits**: the white corners hold the sides of the visits of their two corners. -/
theorem contour_visits {D : Type} (black : D → Bool) (nxt prv : D → D) (cn : D → ℕ) (C : D → List Item)
    (g : D → Option (List ℕ × List ℕ)) (rep : Item → List Item) (hprv : ∀ d, prv (nxt d) = d) :
    ∀ (p : D) (ds : List D), AltDarts black ds → StepChain nxt (p :: ds) →
      (∀ d ∈ ds, black d = true → rep (Sum.inr (cn d)) = (((g d).map Prod.snd).getD []).map Sum.inl ++
        Sum.inr (cn d) :: (((g d).map Prod.fst).getD []).map Sum.inl) →
      (∀ d ∈ ds, black d = false → ∀ x ∈ C d, rep x = [x]) →
      (ds.map fun d => if black d then [Sum.inr (cn d)] else
        (((g (prv d)).map Prod.fst).getD []).map Sum.inl ++ C d ++
          (((g (nxt d)).map Prod.snd).getD []).map Sum.inl).flatten =
      (((g p).map Prod.fst).getD []).map Sum.inl ++
        ((ds.map fun d => if black d then [Sum.inr (cn d)] else C d).flatten).flatMap rep ++
        (((g (nxt (ds.getLast?.getD p))).map Prod.snd).getD []).map Sum.inl
  | _, [], h, _, _, _ => absurd h id
  | p, [w], hw, hc, _, hC => by
      have hwW : black w = false := hw
      have hp : prv w = p := by rw [← hc.1, hprv]
      have hCw : (C w).flatMap rep = C w := by
        conv_rhs => rw [← List.flatMap_singleton' (C w)]
        exact List.flatMap_congr fun x hx => hC w List.mem_cons_self hwW x hx
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hwW,
        Bool.false_eq_true, ↓reduceIte, hp, hCw, List.getLast?_singleton, Option.getD_some]
  | p, w :: b :: rest, hw, hc, hB, hC => by
      obtain ⟨hwW, hbB, hrest⟩ := hw
      have hp : prv w = p := by rw [← hc.1, hprv]
      have hb : nxt w = b := hc.2.1
      have hCw : (C w).flatMap rep = C w := by
        conv_rhs => rw [← List.flatMap_singleton' (C w)]
        exact List.flatMap_congr fun x hx => hC w List.mem_cons_self hwW x hx
      have hrb := hB b (List.mem_cons_of_mem _ List.mem_cons_self) hbB
      have hne : rest ≠ [] := by rintro rfl; exact hrest
      have ih := contour_visits black nxt prv cn C g rep hprv b rest hrest hc.2.2
        (fun d hd => hB d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
        (fun d hd => hC d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
      have hlast : (w :: b :: rest).getLast?.getD p = rest.getLast?.getD b := by
        obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
        simp only [List.getLast?_cons, Option.getD_some]
      simp only [List.map_cons, List.flatten_cons, hwW, hbB, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [ih, hlast]
      simp only [List.flatMap_append, List.flatMap_cons, List.nil_append, hCw, hrb, hp, hb, List.append_assoc,
        List.cons_append]

/-! ### Properties of a tree read off a tree substituted at a leaf -/

section SubstParts

variable {K : StrandKit} {letters : List ℕ}

mutual
/-- A tree with a tree in place of a leaf is well formed only if the tree is. -/
theorem CTree.WF_of_substAt (k : ℕ) (s : CTree) : ∀ t : CTree, (t.substAt k s).WF K letters → t.WF K letters
  | .copy cs, h => CForest.WF_of_substAt k s cs h
  | .strip W a b c, h => by
      obtain ⟨ha, hb, hW, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
        (c.substAt k s).WF K letters := h
      exact ⟨ha, hb, hW, CTree.WF_of_substAt k s c hc⟩
  | .decoder d a, h => h
  | .leaf j, _ => trivial

/-- A forest whose substitution at a leaf is well formed is well formed. -/
theorem CForest.WF_of_substAt (k : ℕ) (s : CTree) : ∀ cs : CForest, (cs.substAt k s).WF K letters →
    cs.WF K letters
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.WF_of_substAt k s t h.1, CForest.WF_of_substAt k s rest h.2⟩
end

mutual
/-- The tree in place of a leaf of a well-formed tree is well formed. -/
theorem CTree.WF_part_substAt (k : ℕ) (s : CTree) : ∀ t : CTree, k ∈ t.leaves → (t.substAt k s).WF K letters →
    s.WF K letters
  | .copy cs, hk, h => CForest.WF_part_substAt k s cs hk h
  | .strip _ _ _ c, hk, h => CTree.WF_part_substAt k s c hk h.2.2.2
  | .decoder _ _, hk, _ => by simp [CTree.leaves] at hk
  | .leaf j, hk, h => by
      have hj : k = j := by simpa [CTree.leaves] using hk
      subst hj
      simpa [CTree.substAt] using h

/-- The tree substituted at a leaf of a well formed forest is well formed. -/
theorem CForest.WF_part_substAt (k : ℕ) (s : CTree) : ∀ cs : CForest, k ∈ cs.leaves →
    (cs.substAt k s).WF K letters → s.WF K letters
  | .nil, hk, _ => by simp [CForest.leaves] at hk
  | .cons t rest, hk, h => by
      rcases List.mem_append.mp hk with hk | hk
      · exact CTree.WF_part_substAt k s t hk h.1
      · exact CForest.WF_part_substAt k s rest hk h.2
end

variable (ltr : ℕ → Letter)

mutual
/-- Substituting a tree with read nodes keeps the nodes read. -/
theorem CTree.nodesRead_substAt (k : ℕ) {s : CTree} (hs : s.NodesRead K ltr) : ∀ t : CTree, t.NodesRead K ltr →
    (t.substAt k s).NodesRead K ltr
  | .copy cs, h => CForest.nodesRead_substAt k hs cs h
  | .strip W a b c, h => ⟨h.1, h.2.1, CTree.nodesRead_substAt k hs c h.2.2⟩
  | .decoder d a, h => h
  | .leaf j, _ => by
      unfold CTree.substAt
      split_ifs
      · exact hs
      · trivial

/-- Substituting a tree with read nodes into a forest keeps its nodes read. -/
theorem CForest.nodesRead_substAt (k : ℕ) {s : CTree} (hs : s.NodesRead K ltr) : ∀ cs : CForest,
    cs.NodesRead K ltr → (cs.substAt k s).NodesRead K ltr
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.nodesRead_substAt k hs t h.1, CForest.nodesRead_substAt k hs rest h.2⟩
end

mutual
/-- A tree whose substitution has read nodes has read nodes. -/
theorem CTree.nodesRead_of_substAt (k : ℕ) (s : CTree) : ∀ t : CTree, (t.substAt k s).NodesRead K ltr →
    t.NodesRead K ltr
  | .copy cs, h => CForest.nodesRead_of_substAt k s cs h
  | .strip _ _ _ c, h => ⟨h.1, h.2.1, CTree.nodesRead_of_substAt k s c h.2.2⟩
  | .decoder _ _, h => h
  | .leaf _, _ => trivial

/-- A forest whose substitution has read nodes has read nodes. -/
theorem CForest.nodesRead_of_substAt (k : ℕ) (s : CTree) : ∀ cs : CForest, (cs.substAt k s).NodesRead K ltr →
    cs.NodesRead K ltr
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.nodesRead_of_substAt k s t h.1, CForest.nodesRead_of_substAt k s rest h.2⟩
end

mutual
/-- If substituting `s` at a leaf `k` gives a tree reading its nodes, then `s` reads its nodes. -/
theorem CTree.nodesRead_part_substAt (k : ℕ) (s : CTree) : ∀ t : CTree, k ∈ t.leaves →
    (t.substAt k s).NodesRead K ltr → s.NodesRead K ltr
  | .copy cs, hk, h => CForest.nodesRead_part_substAt k s cs hk h
  | .strip _ _ _ c, hk, h => CTree.nodesRead_part_substAt k s c hk h.2.2
  | .decoder _ _, hk, _ => by simp [CTree.leaves] at hk
  | .leaf j, hk, h => by
      have hj : k = j := by simpa [CTree.leaves] using hk
      subst hj
      simpa [CTree.substAt] using h

/-- If substituting `s` at a leaf `k` gives a forest reading its nodes, then `s` reads its nodes. -/
theorem CForest.nodesRead_part_substAt (k : ℕ) (s : CTree) : ∀ cs : CForest, k ∈ cs.leaves →
    (cs.substAt k s).NodesRead K ltr → s.NodesRead K ltr
  | .nil, hk, _ => by simp [CForest.leaves] at hk
  | .cons t rest, hk, h => by
      rcases List.mem_append.mp hk with hk | hk
      · exact CTree.nodesRead_part_substAt k s t hk h.1
      · exact CForest.nodesRead_part_substAt k s rest hk h.2
end

end SubstParts

mutual
/-- A tree whose substitution has its decoders in a list has its decoders in the list. -/
theorem CTree.decsIn_of_substAt (dl : List ℕ) (k : ℕ) (s : CTree) : ∀ t : CTree, (t.substAt k s).DecsIn dl →
    t.DecsIn dl
  | .copy cs, h => CForest.decsIn_of_substAt dl k s cs h
  | .strip _ _ _ c, h => CTree.decsIn_of_substAt dl k s c h
  | .decoder _ _, h => h
  | .leaf _, _ => trivial

/-- A forest whose substitution has its decoders in a list has its decoders in the list. -/
theorem CForest.decsIn_of_substAt (dl : List ℕ) (k : ℕ) (s : CTree) : ∀ cs : CForest,
    (cs.substAt k s).DecsIn dl → cs.DecsIn dl
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.decsIn_of_substAt dl k s t h.1, CForest.decsIn_of_substAt dl k s rest h.2⟩
end

/-! ### The trees after the visit -/

/-- The records with the stack on the stem of `q` removed. -/
def VisitPlan.bare (pl : VisitPlan D) : List (VRec D) := pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post

namespace OState

variable (st : OState D)

/-- The corner contents without any visit. -/
def bareItems (q : D) (ps : StripStack) (d : D) : List Item :=
  if st.black d then [Sum.inr (st.cname d)] else st.visCore q ps d

end OState

/-- A flat map sending every entry to its singleton is the identity. -/
theorem flatMap_eq_self {α : Type} : ∀ (l : List α) (f : α → List α), (∀ x ∈ l, f x = [x]) → l.flatMap f = l
  | [], _, _ => rfl
  | x :: l, f, h => by
      rw [List.flatMap_cons, h x List.mem_cons_self, flatMap_eq_self l f fun y hy => h y (List.mem_cons_of_mem _ hy)]
      rfl

section Trees

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include dat in
/-- The records with the stack removed list the darts of the records of the state. -/
theorem VisitData.bare_darts : pl.bare.map (fun v => (v.root, v.ds)) = st.verts.map (fun v => (v.root, v.ds)) := by
  rw [dat.verts]; simp [VisitPlan.bare]

include dat in
/-- Each record with the stack removed has a record of the state with its darts. -/
theorem VisitData.bare_rec {v : VRec D} (hv : v ∈ pl.bare) : ∃ u ∈ st.verts, u.root = v.root ∧ u.ds = v.ds := by
  have : (v.root, v.ds) ∈ st.verts.map (fun v => (v.root, v.ds)) := by
    rw [← dat.bare_darts]; exact List.mem_map_of_mem hv
  obtain ⟨u, hu, e⟩ := List.mem_map.mp this
  exact ⟨u, hu, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

include inv dat in
/-- The middle of a white corner away from `q` is the whole corner. -/
theorem VisitData.core_eq {u : D} (h₁ : st.S.left u ≠ pl.q) (h₂ : st.S.left⁻¹ u ≠ pl.q) :
    st.visCore pl.q pl.ps u = st.seg u := by
  have h := dat.seg_old inv u
  simp only [OState.visX, OState.visY, stackVisit_of_ne _ h₁, stackVisit_of_ne _ h₂, Option.map_none,
    Option.getD_none, List.map_nil, List.nil_append, List.append_nil] at h
  exact h.symm

include inv dat in
/-- The other records hold none of the darts of the vertex of `q`. -/
theorem VisitData.disjoint {u : VRec D} (hu : u ∈ pl.pre ++ pl.post) {x : D} (hx : x ∈ u.root :: u.ds) :
    x ∉ pl.vQ :: pl.dsQ := by
  intro hxd
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have ne : u ≠ ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))⟩ := by
    intro e
    rw [e] at hu
    rw [List.nodup_append] at nd
    rcases List.mem_append.mp hu with h | h
    · exact nd.2.2 _ h _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp nd.2.1).1 h
  exact ne (inv.record_unique _ (dat.mem_other hu) _ dat.mem_rec (decide_eq_true hx) (decide_eq_true hxd))

include inv dat in
/-- The middles of the two white corners next to `q`. -/
theorem VisitData.core_next : ∃ A B P Q, pl.dsQ = P ++ st.S.left pl.q :: pl.q :: st.S.left⁻¹ pl.q :: Q ∧
    st.visCore pl.q pl.ps (st.S.left pl.q) = A ∧ st.visCore pl.q pl.ps (st.S.left⁻¹ pl.q) = B ∧
    pl.T₀.items = (P.map st.cornerItems).flatten ++ A ++
      Sum.inr (st.cname pl.q) :: (B ++ (Q.map st.cornerItems).flatten) := by
  obtain ⟨A, B, P, Q, hds, hA, hB, hT⟩ := dat.stack_segs inv
  refine ⟨A, B, P, Q, hds, ?_, ?_, hT⟩
  · have h := dat.seg_old inv (st.S.left pl.q)
    simp only [OState.visX, OState.visY, stackVisit_of_ne _ (dat.left_left_ne inv),
      show st.S.left⁻¹ (st.S.left pl.q) = pl.q by simp, stackVisit_self, Option.map_none, Option.getD_none,
      Option.map_some, Option.getD_some, List.map_nil, List.nil_append] at h
    rw [hA] at h
    exact (List.append_cancel_right h).symm
  · have h := dat.seg_old inv (st.S.left⁻¹ pl.q)
    simp only [OState.visX, OState.visY, stackVisit_of_ne _ (dat.inv_inv_ne inv),
      show st.S.left (st.S.left⁻¹ pl.q) = pl.q by simp, stackVisit_self, Option.map_none, Option.getD_none,
      Option.map_some, Option.getD_some, List.map_nil, List.append_nil] at h
    rw [hB] at h
    exact (List.append_cancel_left h).symm

include inv dat in
/-- **The trees without the stack read the middles of their white corners.** -/
theorem VisitData.bare_items : ∀ v ∈ pl.bare, v.tree.items = (v.ds.map (st.bareItems pl.q pl.ps)).flatten := by
  obtain ⟨A, B, P, Q, hds, hA, hB, hT⟩ := dat.core_next inv
  have nd : (pl.vQ :: pl.dsQ).Nodup := inv.vert_nodup dat.mem_rec
  have away : ∀ d, d ≠ st.S.left pl.q → d ≠ st.S.left⁻¹ pl.q → st.bareItems pl.q pl.ps d = st.cornerItems d := by
    intro d h₁ h₂
    unfold OState.bareItems OState.cornerItems
    split_ifs with hb
    · rfl
    · exact dat.core_eq inv (fun e => h₂ (by rw [← e]; simp)) (fun e => h₁ (by rw [← e]; simp))
  have bQ := dat.blackQ
  have wL : st.black (st.S.left pl.q) = false := by
    have h := OState.black_leftInv st (st.S.left pl.q)
    rw [show st.S.left⁻¹ (st.S.left pl.q) = pl.q by simp, bQ] at h
    cases hc : st.black (st.S.left pl.q)
    · rfl
    · rw [hc] at h; exact absurd h (by decide)
  have wR : st.black (st.S.left⁻¹ pl.q) = false := by rw [OState.black_leftInv, bQ]; rfl
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · have hu := dat.mem_other (List.mem_append_left _ h)
    rw [inv.items v hu]
    congr 1
    refine List.map_congr_left fun d hd => (away d (fun e => ?_) (fun e => ?_)).symm
    · exact dat.disjoint inv (List.mem_append_left _ h) (List.mem_cons_of_mem _ hd)
        (by rw [e, hds]; simp)
    · exact dat.disjoint inv (List.mem_append_left _ h) (List.mem_cons_of_mem _ hd)
        (by rw [e, hds]; simp)
  · rcases List.mem_cons.mp h with rfl | h
    · show pl.T₀.items = (pl.dsQ.map (st.bareItems pl.q pl.ps)).flatten
      have ndds : pl.dsQ.Nodup := (List.nodup_cons.mp nd).2
      rw [hds] at ndds
      have hP : ∀ d ∈ P, d ≠ st.S.left pl.q ∧ d ≠ st.S.left⁻¹ pl.q := by
        intro d hd
        have hdis := (List.nodup_append.mp ndds).2.2 d hd
        exact ⟨fun e => hdis _ List.mem_cons_self e,
          fun e => hdis _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) e⟩
      have hQ : ∀ d ∈ Q, d ≠ st.S.left pl.q ∧ d ≠ st.S.left⁻¹ pl.q := by
        intro d hd
        have h₁ := (List.nodup_append.mp ndds).2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at h₁
        exact ⟨fun e => h₁.1.2.2 (e ▸ hd), fun e => h₁.2.2.1 (e ▸ hd)⟩
      rw [hT, hds]
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
      rw [List.map_congr_left fun d hd => away d (hP d hd).1 (hP d hd).2,
        List.map_congr_left fun d hd => away d (hQ d hd).1 (hQ d hd).2]
      simp only [OState.bareItems, wL, wR, bQ, Bool.false_eq_true, ↓reduceIte, hA, hB, List.append_assoc,
        List.cons_append, List.nil_append]
    · have hu := dat.mem_other (List.mem_append_right _ h)
      rw [inv.items v hu]
      congr 1
      refine List.map_congr_left fun d hd => (away d (fun e => ?_) (fun e => ?_)).symm
      · exact dat.disjoint inv (List.mem_append_right _ h) (List.mem_cons_of_mem _ hd)
          (by rw [e, hds]; simp)
      · exact dat.disjoint inv (List.mem_append_right _ h) (List.mem_cons_of_mem _ hd)
          (by rw [e, hds]; simp)

include inv dat in
/-- A visited corner is black. -/
theorem VisitData.csd_black {d : D} {xy : List ℕ × List ℕ} (h : pl.csd d = some xy) : st.black d = true :=
  (inv.records.blackCycle pl.L dat.host).2 _ (dat.csd_on h).1

/-- An entry of the visit strips of the corner leaves of a list of darts. -/
theorem mem_leafVisits (st : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ)) {ds : List D}
    {s : ℕ × CTree} (hs : s ∈ st.leafVisits W csd ds) :
    ∃ d ∈ ds, ∃ xy, csd d = some xy ∧ s = (st.cname d, visitStrip W xy.1 xy.2 (st.cname d)) := by
  unfold OState.leafVisits at hs
  obtain ⟨d, hd, hs'⟩ := List.mem_filterMap.mp hs
  cases hc : csd d with
  | none => rw [hc] at hs'; cases hs'
  | some xy =>
      rw [hc] at hs'
      exact ⟨d, hd, xy, hc, (Option.some.inj hs').symm⟩

/-- **The visit strips of the corner leaves of a vertex, found by the names of the leaves.** -/
theorem find_leafVisits (st : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ))
    (hcsd : ∀ d xy, csd d = some xy → st.black d = true)
    (hinj : ∀ d d', st.black d = true → st.black d' = true → st.cname d = st.cname d' → d = d') :
    ∀ (ds : List D) (d : D), ds.Nodup → d ∈ ds → st.black d = true →
      (st.leafVisits W csd ds).find? (fun s => s.1 == st.cname d) =
        (csd d).map fun xy => (st.cname d, visitStrip W xy.1 xy.2 (st.cname d))
  | [], d, _, h, _ => absurd h List.not_mem_nil
  | d' :: ds, d, hnd, hd, hb => by
      have hnd' := List.nodup_cons.mp hnd
      have hcons : st.leafVisits W csd (d' :: ds) = ((csd d').map fun xy =>
          (st.cname d', visitStrip W xy.1 xy.2 (st.cname d'))).toList ++ st.leafVisits W csd ds := by
        unfold OState.leafVisits
        rw [List.filterMap_cons]
        cases csd d' <;> rfl
      rw [hcons]
      by_cases e : d' = d
      · subst e
        have hnone : (st.leafVisits W csd ds).find? (fun s => s.1 == st.cname d') = none := by
          rw [List.find?_eq_none]
          intro s hs hsk
          obtain ⟨d'', hd'', xy, hc, rfl⟩ := mem_leafVisits st W csd hs
          have hk : st.cname d'' = st.cname d' := by simpa using hsk
          exact hnd'.1 (hinj _ _ (hcsd _ _ hc) hb hk ▸ hd'')
        cases hc : csd d' with
        | none => simpa [hc] using hnone
        | some xy => simp
      · have hd' : d ∈ ds := (List.mem_cons.mp hd).resolve_left (fun h => e h.symm)
        have ih := find_leafVisits st W csd hcsd hinj ds d hnd'.2 hd' hb
        cases hc : csd d' with
        | none => simpa [hc] using ih
        | some xy =>
            have hne : st.cname d' ≠ st.cname d := fun h => e (hinj _ _ (hcsd _ _ hc) hb h)
            simp [hne, ih]

/-- The visit strips of a vertex carry their own leaves only. -/
theorem leafVisits_own (st : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ)) (ds : List D) :
    ∀ s ∈ st.leafVisits W csd ds, ∀ k', Sum.inr k' ∈ s.2.items → k' = s.1 := by
  intro s hs k' hk
  obtain ⟨d, -, xy, -, rfl⟩ := mem_leafVisits st W csd hs
  rw [items_visitStrip] at hk
  simp at hk
  exact hk

/-- The leaf names of the visit strips of a vertex are distinct. -/
theorem leafVisits_nodup (st : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ))
    (hcsd : ∀ d xy, csd d = some xy → st.black d = true)
    (hinj : ∀ d d', st.black d = true → st.black d' = true → st.cname d = st.cname d' → d = d') :
    ∀ ds : List D, ds.Nodup → ((st.leafVisits W csd ds).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | d :: ds, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := leafVisits_nodup st W csd hcsd hinj ds hnd'.2
      unfold OState.leafVisits at ih ⊢
      rw [List.filterMap_cons]
      cases hc : csd d with
      | none => simpa using ih
      | some xy =>
          simp only [Option.map_some, List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih⟩
          obtain ⟨s, hs, hsd⟩ := List.mem_map.mp hm
          obtain ⟨d'', hd'', xy', hc', rfl⟩ := mem_leafVisits st W csd (by unfold OState.leafVisits; exact hs)
          exact hnd'.1 (hinj _ _ (hcsd _ _ hc') (hcsd _ _ hc) hsd ▸ hd'')

/-- The visit strips of a vertex hold their own leaves. -/
theorem leafVisits_self (st : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ)) (ds : List D) :
    ∀ s ∈ st.leafVisits W csd ds, Sum.inr s.1 ∈ s.2.items := by
  intro s hs
  obtain ⟨d, -, xy, -, rfl⟩ := mem_leafVisits st W csd hs
  simp [items_visitStrip]

/-- **The trees after the visit keep their leaves.** -/
theorem OState.visTree_leaves (st : OState D) (W : Word) (csd : D → Option (List ℕ × List ℕ)) (v : VRec D) :
    (st.visTree W csd v).leaves = v.tree.leaves := by
  unfold OState.visTree
  have h : (v.tree.substMany (st.leafVisits W csd v.ds)).leaves = v.tree.leaves :=
    CTree.leaves_substMany _ _ fun s hs => by
      obtain ⟨d, -, xy, -, rfl⟩ := mem_leafVisits st _ csd hs
      simp [visitStrip, CTree.leaves]
  cases csd v.root with
  | none => exact h
  | some xy => exact h

include inv in
/-- The names of the visit strips of the corner leaves are not marks. -/
theorem leafVisits_marks {W : Word} {csd : D → Option (List ℕ × List ℕ)}
    (hcsd : ∀ d xy, csd d = some xy → st.black d = true) {ds : List D} {s : ℕ × CTree}
    (hs : s ∈ st.leafVisits W csd ds) : s.1 ≠ markOne ∧ s.1 ≠ markTwo := by
  obtain ⟨d, -, xy, hc, rfl⟩ := mem_leafVisits st W csd hs
  exact inv.cname_mark d (hcsd _ _ hc)

include inv in
/-- The middle of a white corner holds legs and marks only. -/
theorem StateInv.core_items (q : D) (ps : StripStack) {d : D} (hw : st.black d = false) :
    ∀ x ∈ st.visCore q ps d, (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro x hx
  unfold OState.visCore at hx
  exact inv.seg_items d hw x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

include inv dat in
/-- **The trees after the visit read the white corners after the visit.** -/
theorem VisitData.vis_items : ∀ v ∈ pl.bare,
    (st.visTree (stackWord pl.ps) pl.csd v).items = (v.ds.map (st.visit₁ pl).cornerItems).flatten := by
  intro v hv
  obtain ⟨u, hu, hroot, hds⟩ := dat.bare_rec hv
  have alt : AltDarts st.black v.ds := by rw [← hds]; exact inv.alt_darts hu
  have chain : StepChain (⇑(st.S.left⁻¹)) (v.root :: v.ds) := by rw [← hroot, ← hds]; exact inv.step_chain hu
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) := by
    have := inv.records.vertCycle (u.root, u.ds) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [hroot, hds] at this; exact this
  have hnd : v.ds.Nodup := (List.nodup_cons.mp cyc.nodup).2
  have hcsd : ∀ d xy, pl.csd d = some xy → st.black d = true := fun d xy h => dat.csd_black inv h
  have hlast : st.S.left⁻¹ (v.ds.getLast?.getD v.root) = v.root := by
    have h := cyc.apply_getLast
    have e : (v.root :: v.ds).getLast (List.cons_ne_nil _ _) = v.ds.getLast?.getD v.root := by
      have h' := List.getLast?_eq_some_getLast (List.cons_ne_nil v.root v.ds)
      rw [List.getLast?_cons] at h'
      exact (Option.some.inj h').symm
    rw [e] at h
    exact h
  have key := contour_visits st.black (⇑(st.S.left⁻¹)) (⇑st.S.left) st.cname (st.visCore pl.q pl.ps) pl.csd
    (substItems (st.leafVisits (stackWord pl.ps) pl.csd v.ds)) (fun d => by simp) v.root v.ds alt chain
    (fun d hd hb => by
      have hf := find_leafVisits st (stackWord pl.ps) pl.csd hcsd inv.cname_inj v.ds d hnd hd hb
      simp only [substItems, hf]
      cases pl.csd d <;> simp [items_visitStrip])
    (fun d _ hw x hx => by
      rcases inv.core_items pl.q pl.ps hw x hx with ⟨n, rfl⟩ | rfl | rfl
      · rfl
      · exact substItems_of_none fun s hs => (leafVisits_marks inv hcsd hs).1
      · exact substItems_of_none fun s hs => (leafVisits_marks inv hcsd hs).2)
  rw [hlast] at key
  have hleft : (v.ds.map (st.visit₁ pl).cornerItems).flatten = (v.ds.map fun d =>
      if st.black d then [Sum.inr (st.cname d)] else
        (((pl.csd (st.S.left d)).map Prod.fst).getD []).map Sum.inl ++ st.visCore pl.q pl.ps d ++
          (((pl.csd (st.S.left⁻¹ d)).map Prod.snd).getD []).map Sum.inl).flatten := rfl
  have hbare : (v.ds.map fun d => if st.black d then [Sum.inr (st.cname d)] else st.visCore pl.q pl.ps d).flatten =
      v.tree.items := (dat.bare_items inv v hv).symm
  rw [hleft, key, hbare]
  unfold OState.visTree
  rw [← items_substMany _ _ (leafVisits_nodup st _ pl.csd hcsd inv.cname_inj v.ds hnd)
    (leafVisits_own st _ pl.csd v.ds)]
  cases pl.csd v.root with
  | none => simp [rootVisit]
  | some xy => simp [rootVisit, CTree.items, List.append_assoc]

include inv dat in
/-- The trees after the visit keep their leaves and marks. -/
theorem VisitData.vis_marks (v : VRec D) (hv : v ∈ pl.bare) (m : ℕ) :
    Sum.inr m ∈ (st.visTree (stackWord pl.ps) pl.csd v).items ↔ Sum.inr m ∈ v.tree.items := by
  obtain ⟨u, hu, hroot, hds⟩ := dat.bare_rec hv
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) := by
    have := inv.records.vertCycle (u.root, u.ds) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [hroot, hds] at this; exact this
  have hnd : v.ds.Nodup := (List.nodup_cons.mp cyc.nodup).2
  have hcsd : ∀ d xy, pl.csd d = some xy → st.black d = true := fun d xy h => dat.csd_black inv h
  have hsub : (v.tree.substMany (st.leafVisits (stackWord pl.ps) pl.csd v.ds)).items =
      v.tree.items.flatMap (substItems (st.leafVisits (stackWord pl.ps) pl.csd v.ds)) :=
    items_substMany _ _ (leafVisits_nodup st _ pl.csd hcsd inv.cname_inj v.ds hnd) (leafVisits_own st _ pl.csd v.ds)
  have hinner : Sum.inr m ∈ (v.tree.substMany (st.leafVisits (stackWord pl.ps) pl.csd v.ds)).items ↔
      Sum.inr m ∈ v.tree.items := by
    rw [hsub, List.mem_flatMap]
    constructor
    · rintro ⟨i, hi, hmi⟩
      rw [eq_inr_of_mem_substItems (leafVisits_own st _ pl.csd v.ds) hmi] at hi
      exact hi
    · intro hm
      exact ⟨Sum.inr m, hm, inr_mem_substItems (leafVisits_self st _ pl.csd v.ds) m⟩
  unfold OState.visTree
  cases pl.csd v.root with
  | none => exact hinner
  | some xy =>
      simp only [rootVisit, CTree.items, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
        false_or, or_false]
      exact hinner

end Trees

/-! ### The trees and fringes after the visit are well formed -/

/-- The word of a stack is on the listed letters when its strips are. -/
theorem onWord_stackWord {letters : List ℕ} {ps : StripStack} (h : StackWF letters ps) :
    MagicBlocks.OnWord letters (stackWord ps) := by
  intro a ha
  simp only [stackWord, List.mem_flatten, List.mem_reverse, List.mem_map] at ha
  obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := ha
  exact (h x hx).2.2 a hax

section SubstMany

variable {K : StrandKit} {letters : List ℕ}

/-- Substituting well formed trees into a well formed tree keeps it well formed. -/
theorem CTree.WF_substMany : ∀ (subs : List (ℕ × CTree)) (t : CTree), (∀ s ∈ subs, s.2.WF K letters) →
    t.WF K letters → (t.substMany subs).WF K letters
  | [], _, _, h => h
  | s :: rest, t, hs, h => CTree.WF_substMany rest _ (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
      (CTree.WF_substAt s.1 (hs s List.mem_cons_self) t h)

/-- Substituting trees with read nodes keeps the nodes read. -/
theorem CTree.nodesRead_substMany (ltr : ℕ → Letter) : ∀ (subs : List (ℕ × CTree)) (t : CTree),
    (∀ s ∈ subs, s.2.NodesRead K ltr) → t.NodesRead K ltr → (t.substMany subs).NodesRead K ltr
  | [], _, _, h => h
  | s :: rest, t, hs, h => CTree.nodesRead_substMany ltr rest _ (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
      (CTree.nodesRead_substAt ltr s.1 (hs s List.mem_cons_self) t h)

/-- Substituting trees with decoders in a list keeps the decoders in the list. -/
theorem CTree.DecsIn_substMany (dl : List ℕ) : ∀ (subs : List (ℕ × CTree)) (t : CTree),
    (∀ s ∈ subs, s.2.DecsIn dl) → t.DecsIn dl → (t.substMany subs).DecsIn dl
  | [], _, _, h => h
  | s :: rest, t, hs, h => CTree.DecsIn_substMany dl rest _ (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
      (CTree.DecsIn_substAt dl s.1 (hs s List.mem_cons_self) t h)

end SubstMany

/-- An entry of a replayed fringe interval is an old fringe or an old fringe replayed with the sides of its visit. -/
theorem mem_replayFringes (W : Word) : ∀ {fs : List (Bool × CTree)} {xys : List (List ℕ × List ℕ)}
    {f' : Bool × CTree}, f' ∈ replayFringes W fs xys →
      f' ∈ fs ∨ ∃ p ∈ fs.zip xys, f' = (p.1.1, .strip W p.2.1 p.2.2 p.1.2)
  | [], _, _, h => by simp [replayFringes] at h
  | f :: fs, [], _, h => .inl h
  | f :: fs, xy :: xys, f', h => by
      simp only [replayFringes, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨(f, xy), by simp, rfl⟩
      · rcases mem_replayFringes W h with h' | ⟨p, hp, rfl⟩
        · exact .inl (List.mem_cons_of_mem _ h')
        · exact .inr ⟨p, by simp [hp], rfl⟩

section WellFormed

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- The visit of a visited corner is a visit of the host. -/
theorem VisitData.corner_visit {d : D} {xy : List ℕ × List ℕ} (h : pl.csd d = some xy) :
    (HLeaf.corner (st.cname d) (st.C.shore d), xy) ∈ st.visitList pl.L pl.fsd pl.csd := by
  have hL := (dat.csd_on h).1
  have he : st.S.right d ∈ pl.L := by
    have := (dat.cycle inv).inv_apply_mem hL
    have e : (facePerm st.S)⁻¹ (st.S.left d) = st.S.right d := by
      rw [Equiv.Perm.inv_eq_iff_eq]; show st.S.left d = st.S.left (st.S.right (st.S.right d))
      rw [st.C.pairInvolutive]
    rwa [e] at this
  unfold OState.visitList
  refine List.mem_flatMap.mpr ⟨st.S.right d, he, ?_⟩
  unfold OState.visitGroup
  rw [st.C.pairInvolutive, h]
  simp

/-- The visit of a fringe of the host is a visit of the host. -/
theorem OState.fringe_visit (st : OState D) {L : List D} {fsd : D → List (List ℕ × List ℕ)}
    {csd : D → Option (List ℕ × List ℕ)} {e : D} (he : e ∈ L) {p : (Bool × CTree) × (List ℕ × List ℕ)}
    (hp : p ∈ (st.fringes e).zip (fsd e)) : (HLeaf.fringe p.1.1 p.1.2, p.2) ∈ st.visitList L fsd csd := by
  unfold OState.visitList
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  unfold OState.visitGroup
  refine List.mem_append_left _ ?_
  unfold fringeLeaves
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

include inv dat in
/-- **The stack of `q` is well formed and reads its letters.** -/
theorem VisitData.stack_ok : StackWF letters pl.ps ∧ StackRead st.ltr pl.ps ∧
    pl.T₀.WF (Kt.strand (st.C.shore pl.vQ)) letters ∧
    pl.T₀.NodesRead (Kt.strand (st.C.shore pl.vQ)) st.ltr ∧ pl.T₀.DecsIn (decs (st.C.shore pl.vQ)) := by
  obtain ⟨hwf, hword, hdecs⟩ := inv.tree_ok _ dat.mem_rec
  change (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).WF
    (Kt.strand (st.C.shore pl.vQ)) letters at hwf
  change (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).word
    (Kt.strand (st.C.shore pl.vQ)) = st.legWord (pl.T₀.substAt (st.cname pl.q)
      (stackOn pl.ps (.leaf (st.cname pl.q)))).legs at hword
  change (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).DecsIn
    (decs (st.C.shore pl.vQ)) at hdecs
  have hread := (CTree.nodesRead_iff _ _ hwf).mp hword.symm
  have hk : st.cname pl.q ∈ pl.T₀.leaves := by
    obtain ⟨A, B, P, Q, -, -, -, hT⟩ := dat.core_next inv
    rw [CTree.leaves_eq_items, hT]
    simp
  have hsw := CTree.WF_part_substAt _ _ pl.T₀ hk hwf
  have hsr := CTree.nodesRead_part_substAt _ _ _ pl.T₀ hk hread
  rw [wf_stackOn] at hsw
  rw [nodesRead_stackOn] at hsr
  exact ⟨hsw.1, hsr.1, CTree.WF_of_substAt _ _ _ hwf, CTree.nodesRead_of_substAt _ _ _ _ hread,
    CTree.decsIn_of_substAt _ _ _ _ hdecs⟩

include dat in
/-- The sides of a visit of the host are as long as the word of the stack. -/
theorem VisitData.side_lengths {h : HLeaf × (List ℕ × List ℕ)} (hh : h ∈ st.visitList pl.L pl.fsd pl.csd) :
    h.2.1.length = (stackWord pl.ps).length ∧ h.2.2.length = (stackWord pl.ps).length := by
  obtain ⟨h₁, h₂⟩ := dat.sides h hh
  have a := congrArg List.length h₁
  have b := congrArg List.length h₂
  simp only [List.length_map, dualWord_length] at a b
  exact ⟨a, b⟩

include inv dat in
/-- **The trees after the visit are well formed, read their letters and use listed decoders.** -/
theorem VisitData.vis_tree_ok : ∀ v ∈ pl.bare,
    (st.visTree (stackWord pl.ps) pl.csd v).WF (Kt.strand (st.C.shore v.root)) letters ∧
      (st.visTree (stackWord pl.ps) pl.csd v).word (Kt.strand (st.C.shore v.root)) =
        st.legWord (st.visTree (stackWord pl.ps) pl.csd v).legs ∧
      (st.visTree (stackWord pl.ps) pl.csd v).DecsIn (decs (st.C.shore v.root)) := by
  intro v hv
  obtain ⟨hsw, hsr, hT₀w, hT₀r, hT₀d⟩ := dat.stack_ok inv
  have hW := onWord_stackWord hsw
  set K := Kt.strand (st.C.shore v.root)
  -- the tree without the stack
  have base : v.tree.WF K letters ∧ v.tree.NodesRead K st.ltr ∧ v.tree.DecsIn (decs (st.C.shore v.root)) := by
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨w, r, d⟩ := inv.tree_ok v (dat.mem_other (List.mem_append_left _ h))
      exact ⟨w, (CTree.nodesRead_iff _ _ w).mp r.symm, d⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hT₀w, hT₀r, hT₀d⟩
      · obtain ⟨w, r, d⟩ := inv.tree_ok v (dat.mem_other (List.mem_append_right _ h))
        exact ⟨w, (CTree.nodesRead_iff _ _ w).mp r.symm, d⟩
  -- the strips of the visits
  have strips : ∀ s ∈ st.leafVisits (stackWord pl.ps) pl.csd v.ds,
      s.2.WF K letters ∧ s.2.NodesRead K st.ltr ∧ s.2.DecsIn (decs (st.C.shore v.root)) := by
    intro s hs
    obtain ⟨d, -, xy, hc, rfl⟩ := mem_leafVisits st _ pl.csd hs
    have hvis := dat.corner_visit inv hc
    obtain ⟨hx, hy⟩ := dat.sides _ hvis
    obtain ⟨lx, ly⟩ := dat.side_lengths hvis
    refine ⟨⟨by rw [ly, dualWord_length], by rw [lx, dualWord_length], onWord_dualWord hW, trivial⟩,
      ⟨by rw [hy, dualWord_dualWord], hx, trivial⟩, trivial⟩
  have inner : (v.tree.substMany (st.leafVisits (stackWord pl.ps) pl.csd v.ds)).WF K letters ∧
      (v.tree.substMany (st.leafVisits (stackWord pl.ps) pl.csd v.ds)).NodesRead K st.ltr ∧
      (v.tree.substMany (st.leafVisits (stackWord pl.ps) pl.csd v.ds)).DecsIn (decs (st.C.shore v.root)) :=
    ⟨CTree.WF_substMany _ _ (fun s hs => (strips s hs).1) base.1,
      CTree.nodesRead_substMany _ _ _ (fun s hs => (strips s hs).2.1) base.2.1,
      CTree.DecsIn_substMany _ _ _ (fun s hs => (strips s hs).2.2) base.2.2⟩
  have whole : (st.visTree (stackWord pl.ps) pl.csd v).WF K letters ∧
      (st.visTree (stackWord pl.ps) pl.csd v).NodesRead K st.ltr ∧
      (st.visTree (stackWord pl.ps) pl.csd v).DecsIn (decs (st.C.shore v.root)) := by
    unfold OState.visTree
    cases hc : pl.csd v.root with
    | none => exact inner
    | some xy =>
        have hvis := dat.corner_visit inv hc
        obtain ⟨hx, hy⟩ := dat.sides _ hvis
        obtain ⟨lx, ly⟩ := dat.side_lengths hvis
        exact ⟨⟨lx, ly, hW, inner.1⟩, ⟨hx, hy, inner.2.1⟩, inner.2.2⟩
  exact ⟨whole.1, ((CTree.nodesRead_iff _ _ whole.1).mpr whole.2.1).symm, whole.2.2⟩

include inv dat in
/-- **The fringes after the visit are well formed, leafless, read their letters and use listed decoders.** -/
theorem VisitData.vis_fringe_ok : ∀ e, ∀ f ∈ replayFringes (stackWord pl.ps) (st.fringes e) (pl.fsd e),
    f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧
      f.2.DecsIn (decs f.1) := by
  intro e f hf
  obtain ⟨hsw, -, -, -, -⟩ := dat.stack_ok inv
  have hW := onWord_stackWord hsw
  rcases mem_replayFringes _ hf with h | ⟨p, hp, rfl⟩
  · exact inv.fringe_ok e f h
  · have he : e ∈ pl.L := by
      by_contra hn
      rw [dat.fsd_off e hn] at hp
      simp at hp
    obtain ⟨l₀, w₀, r₀, d₀⟩ := inv.fringe_ok e p.1 (List.of_mem_zip hp).1
    have hvis := st.fringe_visit (csd := pl.csd) he hp
    obtain ⟨hx, hy⟩ := dat.sides _ hvis
    obtain ⟨lx, ly⟩ := dat.side_lengths hvis
    have hread : (CTree.strip (stackWord pl.ps) p.2.1 p.2.2 p.1.2).NodesRead (Kt.strand p.1.1) st.ltr :=
      ⟨hx, hy, (CTree.nodesRead_iff _ _ w₀).mp r₀.symm⟩
    have hwf : (CTree.strip (stackWord pl.ps) p.2.1 p.2.2 p.1.2).WF (Kt.strand p.1.1) letters := ⟨lx, ly, hW, w₀⟩
    exact ⟨by simpa [CTree.leaves] using l₀, hwf, ((CTree.nodesRead_iff _ _ hwf).mpr hread).symm, d₀⟩

end WellFormed

/-! ### The legs after the visit -/

/-- The sides of a visit. -/
def sidesOf (o : Option (List ℕ × List ℕ)) : List ℕ := (o.map fun xy => xy.1 ++ xy.2).getD []

/-- **The sides of a run of visits**: the entering side of the first, the leaving side of the last, and the names of
the gaps. -/
theorem visits_sides_perm : ∀ (h : HLeaf × (List ℕ × List ℕ)) (hs : List (HLeaf × (List ℕ × List ℕ))),
    ((h :: hs).flatMap fun h => h.2.1 ++ h.2.2).Perm
      (h.2.1 ++ ((h :: hs).getLast (List.cons_ne_nil _ _)).2.2 ++ visitLegs (visitNames (h :: hs)))
  | h, [] => by simp [visitNames, visitLegs]
  | h, h' :: hs => by
      have ih := visits_sides_perm h' hs
      rw [List.perm_iff_count] at ih ⊢
      intro n
      have e := ih n
      have hr := (List.reverse_perm h'.2.1).count_eq n
      rw [List.getLast_cons_cons]
      simp only [List.flatMap_cons, visitNames, List.map_cons, visitLegs, List.count_append] at e hr ⊢
      omega

/-- **The legs of a replayed fringe interval**: the old legs and the sides of the visits. -/
theorem replay_legs_count (W : Word) (n : ℕ) : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    xys.length = fs.length →
      ((replayFringes W fs xys).flatMap fun f => f.2.legs).count n =
        (fs.flatMap fun f => f.2.legs).count n + (xys.flatMap fun xy => xy.1 ++ xy.2).count n
  | [], [], _ => rfl
  | f :: fs, xy :: xys, h => by
      have ih := replay_legs_count W n fs xys (by simpa using h)
      simp only [replayFringes, List.flatMap_cons, CTree.legs, List.count_append] at ih ⊢
      omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A list with empty images off a predicate maps like its part on the predicate. -/
theorem flatMap_filter_eq {α β : Type} (P : α → Bool) (g : α → List β) (hg : ∀ a, P a = false → g a = []) :
    ∀ l : List α, l.flatMap g = (l.filter P).flatMap g
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_filter_eq P g hg l]
      cases hP : P a
      · simp [hg a hP]
      · simp

/-- The legs of items read in place of the items of a list of lists, counted. -/
theorem count_legs_flatMap {α : Type} (n : ℕ) (A : α → List Item) (rep : Item → List Item) (S : α → List ℕ) :
    ∀ ds : List α, (∀ d ∈ ds, (itemLegs ((A d).flatMap rep)).count n = (itemLegs (A d)).count n + (S d).count n) →
      (itemLegs ((ds.map A).flatten.flatMap rep)).count n =
        (itemLegs (ds.map A).flatten).count n + (ds.flatMap S).count n
  | [], _ => by simp [itemLegs]
  | d :: ds, h => by
      have ih := count_legs_flatMap n A rep S ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
      have hd := h d List.mem_cons_self
      simp only [List.map_cons, List.flatten_cons, List.flatMap_append, itemLegs_append, List.count_append,
        List.flatMap_cons]
      omega

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- **The legs of a tree after the visit**: the old legs and the sides of the visits of its corners. -/
theorem VisitData.vis_legs_count (v : VRec D) (hv : v ∈ pl.bare) (n : ℕ) :
    (st.visTree (stackWord pl.ps) pl.csd v).legs.count n =
      v.tree.legs.count n + ((v.root :: v.ds).flatMap fun d => sidesOf (pl.csd d)).count n := by
  obtain ⟨u, hu, hroot, hds⟩ := dat.bare_rec hv
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) := by
    have := inv.records.vertCycle (u.root, u.ds) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [hroot, hds] at this; exact this
  have hnd : v.ds.Nodup := (List.nodup_cons.mp cyc.nodup).2
  have hcsd : ∀ d xy, pl.csd d = some xy → st.black d = true := fun d xy h => dat.csd_black inv h
  have hsub : (v.tree.substMany (st.leafVisits (stackWord pl.ps) pl.csd v.ds)).items =
      v.tree.items.flatMap (substItems (st.leafVisits (stackWord pl.ps) pl.csd v.ds)) :=
    items_substMany _ _ (leafVisits_nodup st _ pl.csd hcsd inv.cname_inj v.ds hnd) (leafVisits_own st _ pl.csd v.ds)
  have hbare := dat.bare_items inv v hv
  -- the legs of each corner of the vertex, with and without its visit
  have percorner : ∀ d ∈ v.ds, (itemLegs ((st.bareItems pl.q pl.ps d).flatMap
      (substItems (st.leafVisits (stackWord pl.ps) pl.csd v.ds)))).count n =
      (itemLegs (st.bareItems pl.q pl.ps d)).count n + (sidesOf (pl.csd d)).count n := by
    intro d hd
    unfold OState.bareItems
    by_cases hb : st.black d = true
    · have hf := find_leafVisits st (stackWord pl.ps) pl.csd hcsd inv.cname_inj v.ds d hnd hd hb
      simp only [hb, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, substItems, hf]
      cases pl.csd d with
      | none => simp [sidesOf, itemLegs]
      | some xy =>
          simp only [Option.map_some, items_visitStrip, sidesOf, Option.getD_some, itemLegs_append,
            itemLegs_map_inl, itemLegs_cons_inr, itemLegs_nil, List.count_append, List.count_nil]
          omega
    · have hw : st.black d = false := by simpa using hb
      have hnone : pl.csd d = none := by
        cases hc : pl.csd d with
        | none => rfl
        | some xy => exact absurd (hcsd _ _ hc) hb
      have hC : (st.visCore pl.q pl.ps d).flatMap (substItems (st.leafVisits (stackWord pl.ps) pl.csd v.ds)) =
          st.visCore pl.q pl.ps d := by
        refine flatMap_eq_self _ _ fun x hx => ?_
        rcases inv.core_items pl.q pl.ps hw x hx with ⟨k, rfl⟩ | rfl | rfl
        · rfl
        · exact substItems_of_none fun s hs => (leafVisits_marks inv hcsd hs).1
        · exact substItems_of_none fun s hs => (leafVisits_marks inv hcsd hs).2
      simp only [hw, Bool.false_eq_true, ↓reduceIte, hC, hnone, sidesOf, Option.map_none, Option.getD_none,
        List.count_nil, Nat.add_zero]
  have hsum : (itemLegs (v.tree.items.flatMap (substItems (st.leafVisits (stackWord pl.ps) pl.csd v.ds)))).count n =
      (itemLegs v.tree.items).count n + (v.ds.flatMap fun d => sidesOf (pl.csd d)).count n := by
    rw [hbare]
    exact count_legs_flatMap n _ _ (fun d => sidesOf (pl.csd d)) v.ds percorner
  have hleg : ∀ t : CTree, t.legs = itemLegs t.items := fun t => CTree.legs_eq_items t
  unfold OState.visTree
  cases hc : pl.csd v.root with
  | none =>
      simp only [rootVisit]
      rw [hleg, hsub, hsum, hleg, List.flatMap_cons, List.count_append]
      simp [sidesOf, hc]
  | some xy =>
      simp only [rootVisit]
      rw [hleg]
      simp only [CTree.items, itemLegs_append, itemLegs_map_inl, List.count_append]
      rw [hsub, hsum, hleg, List.flatMap_cons, List.count_append]
      simp only [sidesOf, hc, Option.map_some, Option.getD_some, List.count_append]
      omega

end Legs

/-- The sides of the visits of a fringe interval. -/
theorem flatMap_zip_fringeLeaves (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ))
    (hl : xys.length ≤ fs.length) :
    ((fringeLeaves fs).zip xys).flatMap (fun h => h.2.1 ++ h.2.2) = xys.flatMap fun xy => xy.1 ++ xy.2 := by
  have e1 : ((fringeLeaves fs).zip xys).flatMap (fun h => h.2.1 ++ h.2.2) =
      (((fringeLeaves fs).zip xys).map Prod.snd).flatMap (fun xy => xy.1 ++ xy.2) := by
    rw [List.flatMap_map]
  rw [e1, List.map_snd_zip (by rw [fringeLeaves, List.length_map]; exact hl)]

/-- The records after the visit. -/
theorem OState.visitHost_verts (st : OState D) (pl : VisitPlan D) :
    (st.visitHost pl).verts = pl.bare.map fun v => ⟨v.root, v.ds, st.visTree (stackWord pl.ps) pl.csd v⟩ := rfl

/-- The legs after the visit: the old legs and the names of the gaps between the visits. -/
theorem OState.visitHost_legs (st : OState D) (pl : VisitPlan D) :
    (st.visitHost pl).legs = st.legs ++ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) := rfl

/-- A host visit keeps the black faces. -/
theorem OState.visitHost_blacks (st : OState D) (pl : VisitPlan D) : (st.visitHost pl).blacks = st.blacks := rfl

/-- A host visit keeps the pieces. -/
theorem OState.visitHost_pieces (st : OState D) (pl : VisitPlan D) : (st.visitHost pl).pieces = st.pieces := rfl

section LegsObj

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- The tree of `q` holds the sides of the stack besides the legs of the tree without it. -/
theorem VisitData.stack_legs_count (n : ℕ) :
    (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).legs.count n =
      pl.T₀.legs.count n + (stackFirst pl.ps).count n + (stackSecond pl.ps).count n := by
  obtain ⟨A, B, P, Q, hds, hA, hB, hT⟩ := dat.stack_segs inv
  have hitems := inv.items _ dat.mem_rec
  change (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).items =
    (pl.dsQ.map st.cornerItems).flatten at hitems
  have bQ := dat.blackQ
  have wL : st.black (st.S.left pl.q) = false := by
    have h := OState.black_leftInv st (st.S.left pl.q)
    rw [show st.S.left⁻¹ (st.S.left pl.q) = pl.q by simp, bQ] at h
    cases hc : st.black (st.S.left pl.q)
    · rfl
    · rw [hc] at h; exact absurd h (by decide)
  have wR : st.black (st.S.left⁻¹ pl.q) = false := by rw [OState.black_leftInv, bQ]; rfl
  rw [CTree.legs_eq_items, hitems, CTree.legs_eq_items, hT, hds]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, OState.cornerItems, wL, wR, bQ,
    Bool.false_eq_true, ↓reduceIte, hA, hB, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inr,
    List.filterMap_nil, List.count_append, List.count_nil]
  rw [show (List.map Sum.inl (stackFirst pl.ps)).filterMap Sum.getLeft? = stackFirst pl.ps from
      filterMap_getLeft_map_inl _,
    show (List.map Sum.inl (stackSecond pl.ps)).filterMap Sum.getLeft? = stackSecond pl.ps from
      filterMap_getLeft_map_inl _]
  eta_reduce
  omega

include inv dat in
/-- A visited corner is the end of an edge of the host. -/
theorem VisitData.visited_right {d : D} {xy : List ℕ × List ℕ} (h : pl.csd d = some xy) : st.S.right d ∈ pl.L := by
  have hL := (dat.csd_on h).1
  have := (dat.cycle inv).inv_apply_mem hL
  have e : (facePerm st.S)⁻¹ (st.S.left d) = st.S.right d := by
    rw [Equiv.Perm.inv_eq_iff_eq]; show st.S.left d = st.S.left (st.S.right (st.S.right d))
    rw [st.C.pairInvolutive]
  rwa [e] at this

include inv dat in
/-- **The sides of the corners of all the vertices are the sides of the corner visits of the host.** -/
theorem VisitData.corner_sides_count (n : ℕ) :
    ((st.verts.flatMap fun v => v.root :: v.ds).flatMap fun d => sidesOf (pl.csd d)).count n =
      (pl.L.flatMap fun e => sidesOf (pl.csd (st.S.right e))).count n := by
  set P : D → Bool := fun d => (pl.csd d).isSome
  have hg : ∀ d, P d = false → sidesOf (pl.csd d) = [] := by
    intro d hd
    simp only [P, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hd
    simp [sidesOf, hd]
  set A := st.verts.flatMap fun v => v.root :: v.ds
  have hA : A.Nodup := by
    have h := inv.records.vertNodup
    rw [List.flatMap_map] at h
    exact h
  have hR : (pl.L.map st.S.right).Nodup := (dat.nodup_l inv).map st.S.right.injective
  have hperm : (A.filter P).Perm ((pl.L.map st.S.right).filter P) := by
    refine (List.perm_ext_iff_of_nodup (hA.filter _) (hR.filter _)).mpr fun d => ?_
    simp only [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨-, hp⟩
      obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp hp
      exact ⟨⟨st.S.right d, dat.visited_right inv hxy, st.C.pairInvolutive d⟩, hp⟩
    · rintro ⟨-, hp⟩
      refine ⟨?_, hp⟩
      have hc := inv.records.vertCover d
      rw [List.flatMap_map] at hc
      exact hc
  rw [flatMap_filter_eq P _ hg A, (hperm.flatMap_right _).count_eq, ← flatMap_filter_eq P _ hg, List.flatMap_map]

include inv dat in
/-- The sides of the fringe visits along the black faces are those along the host. -/
theorem VisitData.fringe_sides_count (n : ℕ) :
    (st.blacks.flatten.flatMap fun e => (pl.fsd e).flatMap fun xy => xy.1 ++ xy.2).count n =
      (pl.L.flatMap fun e => (pl.fsd e).flatMap fun xy => xy.1 ++ xy.2).count n := by
  set P : D → Bool := fun e => decide (e ∈ pl.L)
  have hg : ∀ e, P e = false → ((pl.fsd e).flatMap fun xy => xy.1 ++ xy.2) = [] := by
    intro e he
    simp only [P, decide_eq_false_iff_not] at he
    simp [dat.fsd_off e he]
  have hB : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have hperm : (st.blacks.flatten.filter P).Perm pl.L := by
    refine (List.perm_ext_iff_of_nodup (hB.filter _) (dat.nodup_l inv)).mpr fun e => ?_
    simp only [List.mem_filter, P, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_flatten.mpr ⟨pl.L, dat.host, h⟩, h⟩⟩
  rw [flatMap_filter_eq P _ hg, (hperm.flatMap_right _).count_eq]

include dat in
/-- **The sides of all the visits**: the entering side of the first, the leaving side of the last, the new names. -/
theorem VisitData.all_sides_count (n : ℕ) :
    (pl.L.flatMap fun e => (pl.fsd e).flatMap fun xy => xy.1 ++ xy.2).count n +
      (pl.L.flatMap fun e => sidesOf (pl.csd (st.S.right e))).count n =
      (stackFirst pl.ps).count n + (stackSecond pl.ps).count n +
        (visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd))).count n := by
  obtain ⟨h, hs, hhs⟩ := List.exists_cons_of_ne_nil dat.ne
  have hfirst := dat.first
  have hfinal := dat.final
  rw [hhs] at hfirst hfinal
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hfirst
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.map_some, Option.some.injEq] at hfinal
  have key := (visits_sides_perm h hs).count_eq n
  rw [hfirst, hfinal] at key
  -- the sides of the visits, edge by edge
  have hgroups : ((st.visitList pl.L pl.fsd pl.csd).flatMap fun h => h.2.1 ++ h.2.2).count n =
      (pl.L.flatMap fun e => (pl.fsd e).flatMap fun xy => xy.1 ++ xy.2).count n +
        (pl.L.flatMap fun e => sidesOf (pl.csd (st.S.right e))).count n := by
    unfold OState.visitList
    rw [List.flatMap_assoc]
    simp only [List.count_flatMap]
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply]
    unfold OState.visitGroup
    rw [List.flatMap_append, List.count_append,
      flatMap_zip_fringeLeaves (st.fringes e) (pl.fsd e) (dat.fsd_len e he).le]
    congr 1
    cases pl.csd (st.S.right e) <;> simp [sidesOf]
  rw [← hgroups, hhs, key]
  simp only [List.count_append]

include inv dat in
/-- **The legs of the trees after the visit**: the legs of the trees without the stack and the sides of the corner
visits. -/
theorem VisitData.verts_legs_count (n : ℕ) :
    ((st.visitHost pl).verts.flatMap fun v => v.tree.legs).count n =
      (pl.bare.flatMap fun v => v.tree.legs).count n +
        ((st.verts.flatMap fun v => v.root :: v.ds).flatMap fun d => sidesOf (pl.csd d)).count n := by
  have e : ∀ l : List (VRec D), (l.flatMap fun v => v.root :: v.ds) =
      (l.map fun v => (v.root, v.ds)).flatMap fun p => p.1 :: p.2 := fun l => by rw [List.flatMap_map]
  rw [e st.verts, ← dat.bare_darts, ← e, List.flatMap_assoc, OState.visitHost_verts, List.flatMap_map]
  simp only [List.count_flatMap]
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  simp only [Function.comp_apply]
  exact dat.vis_legs_count inv v hv n

include inv dat in
/-- The legs of the trees of the state: those without the stack and the sides of the stack. -/
theorem VisitData.old_legs_count (n : ℕ) :
    (st.verts.flatMap fun v => v.tree.legs).count n =
      (pl.bare.flatMap fun v => v.tree.legs).count n + (stackFirst pl.ps).count n + (stackSecond pl.ps).count n := by
  have h := dat.stack_legs_count inv n
  rw [dat.verts]
  simp only [VisitPlan.bare, List.flatMap_append, List.flatMap_cons, List.count_append]
  omega

include dat in
/-- **The legs of the fringes after the visit**: the old legs and the sides of the fringe visits. -/
theorem VisitData.fringe_legs_count (n : ℕ) :
    (st.blacks.flatten.flatMap fun e => (st.visitHost pl).deco.fringeLegs e).count n =
      (st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e).count n +
        (st.blacks.flatten.flatMap fun e => (pl.fsd e).flatMap fun xy => xy.1 ++ xy.2).count n := by
  simp only [List.count_flatMap]
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  show ((replayFringes (stackWord pl.ps) (st.fringes e) (pl.fsd e)).flatMap fun f => f.2.legs).count n =
    ((st.fringes e).flatMap fun f => f.2.legs).count n + ((pl.fsd e).flatMap fun xy => xy.1 ++ xy.2).count n
  by_cases he : e ∈ pl.L
  · exact replay_legs_count _ n _ _ (dat.fsd_len e he)
  · rw [dat.fsd_off e he, replayFringes_nil]
    simp

end LegsObj

/-! ### The invariant after the visit -/

section Invariant

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include dat in
/-- Each record of the state has a record without the stack with its darts. -/
theorem VisitData.rec_bare {u : VRec D} (hu : u ∈ st.verts) : ∃ v ∈ pl.bare, v.root = u.root ∧ v.ds = u.ds := by
  have : (u.root, u.ds) ∈ pl.bare.map (fun v => (v.root, v.ds)) := by
    rw [dat.bare_darts]; exact List.mem_map_of_mem hu
  obtain ⟨v, hv, e⟩ := List.mem_map.mp this
  exact ⟨v, hv, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

include inv dat in
/-- A record without the stack reads the names of the record of the state with its darts. -/
theorem VisitData.bare_mark_iff {v : VRec D} (hv : v ∈ pl.bare) {u : VRec D} (hu : u ∈ st.verts)
    (hds : u.ds = v.ds) (m : ℕ) : Sum.inr m ∈ v.tree.items ↔ Sum.inr m ∈ u.tree.items := by
  have per : ∀ d, Sum.inr m ∈ st.bareItems pl.q pl.ps d ↔ Sum.inr m ∈ st.cornerItems d := by
    intro d
    unfold OState.bareItems OState.cornerItems
    split_ifs with hb
    · exact Iff.rfl
    · rw [dat.seg_old inv d]
      simp only [List.mem_append, OState.visX, OState.visY, List.mem_map, reduceCtorEq, and_false, exists_false,
        false_or, or_false]
  rw [dat.bare_items inv v hv, inv.items u hu, hds]
  simp only [← List.flatMap_def, List.mem_flatMap, per]

include inv dat in
/-- **The visit keeps the darts at the marked vertices.** -/
theorem VisitData.markedP_eq : (st.visitHost pl).markedP = st.markedP := by
  funext d
  apply propext
  unfold OState.markedP
  constructor
  · rintro ⟨v', hv', hd, hm⟩
    rw [OState.visitHost_verts] at hv'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨u, hu, hroot, hds⟩ := dat.bare_rec hv
    refine ⟨u, hu, by rw [hroot, hds]; exact hd, hm.imp (fun h => ?_) (fun h => ?_)⟩
    · exact (dat.bare_mark_iff inv hv hu hds _).mp ((dat.vis_marks inv v hv _).mp h)
    · exact (dat.bare_mark_iff inv hv hu hds _).mp ((dat.vis_marks inv v hv _).mp h)
  · rintro ⟨u, hu, hd, hm⟩
    obtain ⟨v, hv, hroot, hds⟩ := dat.rec_bare hu
    refine ⟨⟨v.root, v.ds, st.visTree (stackWord pl.ps) pl.csd v⟩, ?_, by rw [hroot, hds]; exact hd,
      hm.imp (fun h => ?_) (fun h => ?_)⟩
    · rw [OState.visitHost_verts]; exact List.mem_map_of_mem hv
    · exact (dat.vis_marks inv v hv _).mpr ((dat.bare_mark_iff inv hv hu hds.symm _).mpr h)
    · exact (dat.vis_marks inv v hv _).mpr ((dat.bare_mark_iff inv hv hu hds.symm _).mpr h)

include inv dat in
/-- **The marks read by a white face are kept by the visit.** -/
theorem VisitData.reading_marks {L : List D} (hcyc : IsCycleList (facePerm st.S) L) (m : ℕ) :
    Sum.inr m ∈ (st.visit₁ pl).deco.reading L ↔ Sum.inr m ∈ st.deco.reading L := by
  obtain ⟨g, Po, So, Pn, Sn, -, eo, en, -, -, -, hc⟩ := dat.face_runs inv hcyc
  rw [eo, en]
  constructor
  · intro h
    have h' : Sum.inr m ∈ Sn ++ Pn := List.mem_append.mpr (List.mem_append.mp h).symm
    rcases hc.mem_or_leg _ h' with h'' | ⟨k, hk⟩
    · exact List.mem_append.mpr (List.mem_append.mp h'').symm
    · cases hk
  · intro h
    have h' : Sum.inr m ∈ So ++ Po := List.mem_append.mpr (List.mem_append.mp h).symm
    exact List.mem_append.mpr (List.mem_append.mp (hc.subset _ h')).symm

include inv dat in
/-- **The invariant after the host visit** (for Theorem 14.10). -/
theorem StateInv.visitHost : StateInv Kt letters decs PM (st.visitHost pl) where
  records := by
    have h := inv.records
    have hv : (st.visitHost pl).verts.map (fun v => (v.root, v.ds)) = st.verts.map (fun v => (v.root, v.ds)) := by
      rw [OState.visitHost_verts, List.map_map, ← dat.bare_darts]
      rfl
    have hw : (st.visitHost pl).whites.map (·.ds) = st.whites.map (·.ds) := by
      show (st.whites.map _).map _ = _
      rw [List.map_map]
      rfl
    rw [← hv, ← hw] at h
    exact h
  cname_inj := inv.cname_inj
  cname_mark := inv.cname_mark
  corners := inv.corners
  items := by
    intro u hu
    rw [OState.visitHost_verts] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact dat.vis_items inv v hv
  seg_items := by
    intro e he x hx
    change x ∈ st.visSeg pl.q pl.ps pl.csd e at hx
    unfold OState.visSeg OState.visX OState.visY at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact .inl ⟨n, rfl⟩
      · exact inv.core_items pl.q pl.ps he x hx
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact .inl ⟨n, rfl⟩
  tree_ok := by
    intro u hu
    rw [OState.visitHost_verts] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact dat.vis_tree_ok inv v hv
  leaves_nodup := by
    have h := inv.leaves_nodup
    rw [dat.verts] at h
    rw [OState.visitHost_verts]
    have hlv : (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).leaves = pl.T₀.leaves :=
      CTree.leaves_substAt_self _ _ (by rw [leaves_stackOn]; rfl) _
    simp only [List.flatMap_map, VisitPlan.bare, List.flatMap_append, List.flatMap_cons, OState.visTree_leaves]
      at h ⊢
    rw [hlv] at h
    exact h
  marks_left := by
    intro u hu hm
    rw [OState.visitHost_verts] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨w, hw, hroot, hds⟩ := dat.bare_rec hv
    have hm' : Sum.inr markOne ∈ w.tree.items ∨ Sum.inr markTwo ∈ w.tree.items :=
      hm.imp (fun h => (dat.bare_mark_iff inv hv hw hds _).mp ((dat.vis_marks inv v hv _).mp h))
        (fun h => (dat.bare_mark_iff inv hv hw hds _).mp ((dat.vis_marks inv v hv _).mp h))
    have h := inv.marks_left w hw hm'
    rw [hroot] at h
    exact h
  fringe_ok := dat.vis_fringe_ok inv
  piece_ok := inv.piece_ok
  legs_nodup := by
    refine List.nodup_append.mpr ⟨inv.legs_nodup, dat.nodup, fun n hn m hm e => ?_⟩
    subst e
    exact dat.fresh n hm hn
  legs_obj := by
    refine List.perm_iff_count.mpr fun n => ?_
    have h0 := inv.legs_obj.count_eq n
    have e1 := dat.verts_legs_count inv n
    have e2 := dat.old_legs_count inv n
    have e3 := dat.fringe_legs_count n
    have e4 := dat.corner_sides_count inv n
    have e5 := dat.fringe_sides_count inv n
    have e6 := dat.all_sides_count n
    unfold OState.objLegs at h0 ⊢
    rw [OState.visitHost_legs, OState.visitHost_blacks, OState.visitHost_pieces]
    simp only [List.count_append] at h0 ⊢
    omega
  region_mem := by
    intro w' hw'
    change w' ∈ st.whites.map (fun w => (⟨w.ds, st.visInner pl w.ds w.R⟩ : WRec D)) at hw'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
    exact dat.inner_mem inv hw
  inner_marks := by
    intro w' hw'
    change w' ∈ st.whites.map (fun w => (⟨w.ds, st.visInner pl w.ds w.R⟩ : WRec D)) at hw'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
    have hcyc := (inv.records.whiteCycle w.ds (List.mem_map.mpr ⟨w, hw, rfl⟩)).1
    obtain ⟨n1, n2⟩ := inv.inner_marks w hw
    exact ⟨fun h => n1 ((dat.reading_marks inv hcyc _).mp h), fun h => n2 ((dat.reading_marks inv hcyc _).mp h)⟩
  pieces_shape := by
    have keep : ∀ (P : Piece D), P ∈ st.pieces → ∀ {k : ℕ}, Sum.inr k ∈ st.deco.pieceReading P →
        Sum.inr k ∈ (st.visitHost pl).deco.pieceReading P := by
      intro P hP k hk
      cases P with
      | face L =>
          have hcyc := (inv.records.outerCycle L (mem_facePieces hP)).1
          exact (dat.reading_marks inv hcyc k).mpr hk
      | tree m t => exact hk
    rcases inv.pieces_shape with ⟨P, hP, h1, h2⟩ | ⟨P₁, P₂, hP, h1, h2⟩
    · have mem : P ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
      exact .inl ⟨P, hP, keep P mem h1, keep P mem h2⟩
    · have mem₁ : P₁ ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
      have mem₂ : P₂ ∈ st.pieces := by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self
      exact .inr ⟨P₁, P₂, hP, keep P₁ mem₁ h1, keep P₂ mem₂ h2⟩
  outer_ok := dat.outer_ok inv
  sel := by
    have h := inv.sel
    rw [← dat.markedP_eq inv] at h
    exact h

include inv dat in
/-- **The names read by a white face are kept by the visit**, in another order. -/
theorem VisitData.reading_rights {L : List D} (hcyc : IsCycleList (facePerm st.S) L) :
    (itemRights ((st.visit₁ pl).deco.reading L)).Perm (itemRights (st.deco.reading L)) := by
  obtain ⟨g, Po, So, Pn, Sn, -, eo, en, -, -, -, hc⟩ := dat.face_runs inv hcyc
  have h : itemRights (Sn ++ Pn) = itemRights (So ++ Po) := hc.getRight
  rw [eo, en]
  rw [itemRights_append, itemRights_append] at h ⊢
  refine List.perm_append_comm.trans ?_
  rw [h]
  exact List.perm_append_comm

include inv dat in
/-- **The outer reading after the visit reads the same names**, in another order. -/
theorem VisitData.outer_rights :
    (itemRights (st.visitHost pl).frame.outerReading).Perm (itemRights st.frame.outerReading) := by
  have hpiece : ∀ P ∈ st.pieces,
      (itemRights ((st.visitHost pl).deco.pieceReading P)).Perm (itemRights (st.deco.pieceReading P)) := by
    intro P hP
    cases P with
    | face L => exact dat.reading_rights inv (inv.records.outerCycle L (mem_facePieces hP)).1
    | tree m t => exact List.Perm.refl _
  have hmark : ∀ (rd : List Item) (m : ℕ), (itemRights (afterMark rd m)).Perm (itemRights rd) := by
    intro rd m
    unfold itemRights afterMark
    exact (List.rotate_perm rd _).filterMap _
  have hboth : ∀ P ∈ st.pieces, ∀ m : ℕ, (itemRights (afterMark ((st.visitHost pl).deco.pieceReading P) m)).Perm
      (itemRights (afterMark (st.deco.pieceReading P) m)) := fun P hP m =>
    (hmark _ m).trans ((hpiece P hP).trans (hmark _ m).symm)
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · have e : st.frame.outerReading = afterMark (st.deco.pieceReading P) markOne := by
      simp only [Frame.outerReading, OState.frame, hP]
    have e' : (st.visitHost pl).frame.outerReading = afterMark ((st.visitHost pl).deco.pieceReading P) markOne := by
      simp only [Frame.outerReading, OState.frame, OState.visitHost_pieces, hP]
    rw [e, e']
    exact hboth P (by rw [hP]; exact List.mem_singleton_self _) markOne
  · have e : st.frame.outerReading =
        afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo := by
      simp only [Frame.outerReading, OState.frame, hP]
    have e' : (st.visitHost pl).frame.outerReading = afterMark ((st.visitHost pl).deco.pieceReading P₁) markOne ++
        afterMark ((st.visitHost pl).deco.pieceReading P₂) markTwo := by
      simp only [Frame.outerReading, OState.frame, OState.visitHost_pieces, hP]
    rw [e, e', itemRights_append, itemRights_append]
    exact (hboth P₁ (by rw [hP]; exact List.mem_cons_self) markOne).append
      (hboth P₂ (by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self) markTwo)

include inv dat in
/-- **The host visit keeps each mark read once by the outer region.** -/
theorem VisitData.marks_once (hm : st.MarksOnce) : (st.visitHost pl).MarksOnce := by
  unfold OState.MarksOnce at hm ⊢
  exact (dat.outer_rights inv).trans hm

/-- **The host visit keeps the tree pieces**, so a tree rooted at the second mark stays bare. -/
theorem OState.visitHost_rootsFirst {st : OState D} (pl : VisitPlan D) (h : st.RootsFirst) :
    (st.visitHost pl).RootsFirst :=
  h.of_subset fun _ ht => ht

end Invariant

end SymPlGH.Decision.Even.Open
