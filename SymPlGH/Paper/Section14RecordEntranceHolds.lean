module

public import SymPlGH.Paper.Section14RecordSeedDenotesVerts
public import SymPlGH.Paper.Section14RecordSeedEntranceValue
public import SymPlGH.Paper.Section14RecordEntranceUInvInstance
public import SymPlGH.Paper.Section14RecordEntranceRunInvSectors

/-!
# The record of the entrance holds (Lemma 14.21)

A record with the drawing, the trees, the stretches, the program and the exponent of the record of `D₀` holds
(`entrance_holds_of`) once its syntactic invariants, its base-vector forms and its faces are known: its open state is
`entranceState`, its legs named by `entNaming`; the trees, the letters, the readouts, the legs and the corners are
those of the state (`entrance_verts`, …), the state keeps the invariant of the unmarked open state, and the value is
`n^{|E|/2}` times the value of the state (`value_entranceState`). The counts of the trees and of the darts are those of
the entrance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The invariant of a state with a scaled outer map -/

/-- **A state with its outer map scaled keeps the invariant**, when the plane maps are closed under scalars. -/
theorem uinv_scaleOuter {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt}
    (h : UInv Kt letters decs PM st) (c : ℂ) (hsc : ∀ w t, PM.mem w t → PM.mem w fun l => c * t l) :
    UInv Kt letters decs PM (st.scaleOuter c) where
  records := h.records
  cname_inj := h.cname_inj
  cname_mark := h.cname_mark
  corners := h.corners
  items := h.items
  seg_legs := h.seg_legs
  tree_ok := h.tree_ok
  leaves_nodup := h.leaves_nodup
  fringe_ok := h.fringe_ok
  legs_nodup := h.legs_nodup
  legs_obj := h.legs_obj
  region_mem := h.region_mem
  pieces_face := h.pieces_face
  outer_plane hp := hsc _ _ (h.outer_plane hp)
  sel := h.sel
  supply := h.supply

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}

attribute [local irreducible] halfDegree siteBlacks

/-! ## The counts of the trees -/

theorem RForest.leaves_ofList : ∀ L : List RTree, (RForest.ofList L).leaves = (L.map RTree.leaves).sum
  | [] => rfl
  | t :: L => by simp [RForest.ofList, RForest.leaves, RForest.leaves_ofList L]

theorem RForest.corners_ofList : ∀ L : List RTree, (RForest.ofList L).corners = (L.map RTree.corners).sum
  | [] => rfl
  | t :: L => by simp [RForest.ofList, RForest.corners, RForest.corners_ofList L]

theorem siteTree_leaves (o k : ℕ) (bs : List ℕ) (hb : bs ≠ []) : (siteTree o k bs).leaves = bs.length := by
  match bs with
  | [] => exact absurd rfl hb
  | [_] => rfl
  | b :: c :: cs =>
    simp only [siteTree, RTree.leaves, RForest.leaves_ofList, List.map_append, List.map_map, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : ∀ l : List (ℕ × ℕ), (l.map ((RTree.leaves) ∘ fun p => RTree.crossing (o + p.2) (o + p.2) true
        (.corner (p.1 + 2)))).sum = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Function.comp,
          RTree.leaves]; ring
    rw [this]
    simp [List.length_zipIdx]

theorem siteTree_corners (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).corners + 1 = max bs.length 1 := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | b :: c :: cs =>
    simp only [siteTree, RTree.corners, RForest.corners_ofList, List.map_append, List.map_map, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : ∀ l : List (ℕ × ℕ), (l.map ((RTree.corners) ∘ fun p => RTree.crossing (o + p.2) (o + p.2) true
        (.corner (p.1 + 2)))).sum = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Function.comp,
          RTree.corners]; ring
    rw [this]
    simp [List.length_zipIdx, RTree.corners]

theorem siteDarts_ne_nil (v : PublicExteriorSite (seedGraph x)) : siteDarts x v ≠ [] := by
  intro h
  have := length_siteDarts x v
  rw [h] at this
  have := halfDegree_pos x v
  simp at *
  omega

theorem sum_sites (f : PublicExteriorSite (seedGraph x) → ℕ) (hf : ∀ v, f v = halfDegree x v) :
    ((seedSites x).map f).sum = edges D x := by
  rw [show (seedSites x).map f = (seedSites x).map (halfDegree x) from List.map_congr_left fun v _ => hf v]
  exact sum_halfDegree x

theorem entrance_treeLeaves : (entranceAt C x wt).treeLeaves = edges D x := by
  unfold Record.treeLeaves Record.trees
  rw [entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil, List.map_map, List.map_map]
  refine sum_sites _ fun v => ?_
  simp only [Function.comp]
  rw [siteTree_leaves _ _ _ (siteDarts_ne_nil v), length_siteDarts]

theorem entrance_corner_count :
    2 * ((entranceAt C x wt).treeCorners + (entranceAt C x wt).vertexTrees.length) = (entranceAt C x wt).graph.count := by
  have hc : (entranceAt C x wt).treeCorners + (entranceAt C x wt).vertexTrees.length = edges D x := by
    unfold Record.treeCorners Record.trees
    rw [entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil, List.map_map, List.map_map,
      List.length_map]
    have e : ∀ l : List (PublicExteriorSite (seedGraph x)),
        (l.map ((RTree.corners ∘ Prod.snd) ∘ fun v => (siteRoot x v, siteTree (siteOffset x v) (C.readout (wt v))
          (siteDarts x v)))).sum + l.length = (l.map (halfDegree x)).sum := by
      intro l; induction l with
      | nil => rfl
      | cons v l ih =>
        have h1 := siteTree_corners (siteOffset x v) (C.readout (wt v)) (siteDarts x v)
        have h2 := length_siteDarts x v
        have h3 := halfDegree_pos x v
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp] at ih ⊢
        rw [h2, Nat.max_eq_left h3] at h1
        omega
    rw [e, sum_halfDegree]
  rw [hc, entrance_graph, count_dartCode]

/-! ## The record holds -/

/-- **The readout leaves of the entrance have depth `0`.** -/
theorem entrance_readoutDepth_zero : ∀ t ∈ (entranceAt C x wt).trees, ∀ y ∈ t.readoutLeaves, y.2.2.2 = 0 := by
  intro t ht y hy
  simp only [Record.trees, entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil,
    List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨v, _, rfl⟩ := ht
  rw [siteTree_readoutLeaves, List.mem_singleton] at hy
  subst hy
  rfl

variable {Kt : OpenKit} {EK : EntKit Kt} {vcp : PublicExteriorSite (seedGraph x) → VCoupon} {K : RecordKit}

/-- **The open state of the entrance is clean**: its vertex trees are equality tensors over strips on corner leaves
and a decoder, with no ghost and no strip over a ghost, and it has no fringes. -/
theorem entranceState_clean : (entranceState C x wt EK vcp K).Clean := by
  have hL : ∀ L : List CTree, (∀ t ∈ L, (∃ W a b k, t = .strip W a b (.leaf k)) ∨ ∃ d l, t = .decoder d l) →
      (CForest.ofList L).hasGhost = false ∧ CForest.NoGhostStripF (CForest.ofList L) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨rfl, trivial⟩
    | cons t L ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
      rcases h t List.mem_cons_self with ⟨W, a, b, k, rfl⟩ | ⟨d, l, rfl⟩
      · refine ⟨?_, ⟨⟨rfl, ?_, trivial⟩, i2⟩⟩
        · simp [CForest.ofList, CForest.hasGhost, CTree.isGhost, CTree.hasGhost, i1]
        · rfl
      · exact ⟨by simp [CForest.ofList, CForest.hasGhost, CTree.isGhost, CTree.hasGhost, i1], ⟨trivial, i2⟩⟩
  have hv : ∀ v ∈ (entranceState C x wt EK vcp K).verts, v.tree.hasGhost = false ∧ v.tree.NoGhostStrip := by
    intro v hv
    simp only [entranceState, OState.scaleOuter, SeedMap.ustate, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    refine hL _ fun t ht => ?_
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      exact Or.inl ⟨_, _, _, _, rfl⟩
    · rw [List.mem_singleton.mp ht]
      exact Or.inr ⟨_, _, rfl⟩
  refine ⟨⟨fun v h => (hv v h).1, fun e _ => ?_⟩, fun v h => (hv v h).2⟩
  simp [entranceState, OState.scaleOuter, SeedMap.ustate]

/-- **The faces of a record are the faces of an open state** (the last clause of `Denotes.darts`): the first face of
the record is the outer face, the only piece of the outer region, and the other faces are, in some order, the inner
white faces, each with `FaceMatch`. -/
def FacesMatch (K : RecordKit) (r : Record) (nm : Naming) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt)
    (e : Dt ≃ Fin r.graph.count) : Prop :=
  ∃ outer inner, r.faces = outer :: inner ∧
    (∃ ds₀, st.pieces = [.face ds₀] ∧
      FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∧
    ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
      List.Forall₂ (fun f (w : WRec Dt) =>
        FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws

/-- **The record of the entrance holds** (Lemma 14.21): a record with the drawing, the trees, the stretches, the
program and the exponent of the record of `D₀`, whose syntactic invariants, strings, base-vector forms and faces hold
at the open state `entranceState` with the naming `entNaming`, holds. -/
theorem entrance_holds_of {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (vertexTrees : List (ℕ × RTree)) (faces : List (List ℕ × List (List RItem) × ℕ)) (exprs : List ENode)
    (forms : List BVForm) (hvt : vertexTrees = (entranceAt C x wt).vertexTrees)
    (hT : EntranceTreeKit C x wt EK vcp) (hV : EntranceValueKit C x wt EK vcp K letters) (hdim : K.A.dim = Kt.dim)
    (hU : UInv Kt letters decs PM ((instSeedMap x).ustate EK vcp (instCn x)))
    (hsc : ∀ w t, PM.mem w t → PM.mem w fun l => entranceScale C x wt K * t l)
    (hrun : RunInv K ⟨dartCode x, vertexTrees, [], faces, (entranceAt C x wt).program, exprs, forms, edges D x / 2⟩)
    (hword : ∀ p < (entranceAt C x wt).program.length,
      MagicBlocks.OnWord letters ((entranceAt C x wt).program.word p))
    (hforms : Record.FormsSound K Kt ⟨dartCode x, vertexTrees, [], faces, (entranceAt C x wt).program, exprs, forms,
      edges D x / 2⟩)
    (hfaces : FacesMatch K ⟨dartCode x, vertexTrees, [], faces, (entranceAt C x wt).program, exprs, forms,
      edges D x / 2⟩ (entNaming x EK vcp) (entranceState C x wt EK vcp K) (sdart x)) :
    Holds D K Kt letters decs PM x
      ⟨dartCode x, vertexTrees, [], faces, (entranceAt C x wt).program, exprs, forms, edges D x / 2⟩ := by
  subst hvt
  have hE := even_edges x
  obtain ⟨k, hk⟩ := hE
  have hcount := count_dartCode x
  refine ⟨hrun, ?_, ?_, ?_, ?_, hV.q_eq, hV.n_pos, entrance_corner_count, ?_, entNaming x EK vcp, _, inferInstance,
    inferInstance, entranceState C x wt EK vcp K, ?_, uinv_scaleOuter hU _ hsc, entranceState_clean, hword, hforms,
    value_entranceState C x wt EK vcp K hV⟩
  · intro t ht y hy
    have ht' : t ∈ (entranceAt C x wt).trees := by
      unfold Record.trees at ht ⊢
      rw [entrance_stretches]
      exact ht
    rw [entrance_readoutDepth_zero t ht' y hy]
    exact Nat.zero_le _
  · have := entrance_treeLeaves (C := C) (x := x) (wt := wt)
    show (entranceAt C x wt).treeLeaves ≤ _
    unfold gsize
    omega
  · show (dartCode x).count ≤ _
    omega
  · show (dartCode x).count ≤ 4 * (edges D x / 2)
    omega
  · exact entrance_readouts_count x C wt
  · refine ⟨hdim, ⟨sdart x, sdart_left_code x, sdart_right_code x, shore_code x, colour_code x,
      fun d _ => cname_code x d, entrance_verts K hT, fun d => .nil, Denotes.faces_of_piece hfaces⟩, entrance_letters K hT,
      entrance_readoutWords K hT, entrance_legs K hT, entrance_corners K hT⟩

end Instance

end SymPlGH.Paper.Section14Record
