module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCore
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCyc
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeVerts
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvTrees
public import SymPlGH.Paper.Section14RecordNormReroot

/-!
# The unshaded bigon on records: the vertex trees after the visit match (Theorem 14.10, `The diagram`)

In the context of the visit (`VisitCtx`), every vertex tree of the record after the visit matches the state tree
after the visit of its root (`VisitCtx.verts_after'`): the crossing `κQ` is dropped from the tree of the vertex of
`φ d`, the crossings on the legs of the visited corner leaves stand for the strips of their visits, and the crossing
above a visited root reads the sides of its visit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The context of the visit on a record** (proof of Theorem 14.10, `The diagram`): the record `r` describes the
state `t` with the enumeration `e`, the state `t'` is the host visit of `t` read by names with the plan `pl`, both
with the unmarked invariant; the keys `V` of the visit are at the dart `i = e d`, the crossing `κQ` by the node `PQ`
whose string is that of the stack is just above the corner leaf of `q` in the tree of the vertex of `φ d`, its near
and far sides named by the first and second sides of the stack, the base `b` lies above every key, the tree of `φ d` in the plan is the leaf of `q` beside the
other children, the ghost roots of the record are those of the state, and the corner `d` is visited. -/
structure VisitCtx (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ)
    (r : Record) (nm : Naming) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (e : Dt ≃ Fin r.graph.count)
    (t t' : OState Dt) (pl : VisitPlan Dt) (V : WBVisitKeys) (d : Dt) : Prop where
  den : DenotesE Kt K r nm e t
  vf : VisitFacts Kt.dim t t' pl
  hu : UInv Kt letters decs PM t
  hu' : UInv Kt letters decs PM t'
  si : StageInv K letters r
  hi : V.i = (e d).val
  hq : pl.q = t.S.left⁻¹ (t.S.right d)
  hW : r.program.word V.PQ = SymPlGH.Decision.Even.Open.stackWord pl.ps
  hP : V.PQ < r.program.length
  hb : ∀ κ ∈ r.rtrees.flatMap RTree.keys, κ < V.b
  T₀ : ∃ R : CForest, pl.T₀ = .copy (.cons (.leaf (t.cname pl.q)) R) ∧ t.cname pl.q ∉ R.leaves
  treeQ : ∃ w ∈ r.vertexTrees, ∃ rest : RForest, w.1 = (e pl.vQ).val ∧
    (w.2 = .equality (.cons (.crossing V.kQ V.PQ false (.corner (t.cname pl.q))) rest) ∨
      (w.2 = .crossing V.kQ V.PQ false (.corner (t.cname pl.q)) ∧ rest = .nil))
  namesQ : names nm V.kQ nearSide 0 (r.program.word V.PQ).length = stackFirst pl.ps ∧
    names nm V.kQ farSide 0 (r.program.word V.PQ).length = stackSecond pl.ps
  ghost : ∀ x, WBVisitKeys.ghostRoot r (e x).val = true ↔ ∃ v ∈ t.verts, v.root = x ∧ v.tree = .copy .nil
  dvis : (pl.csd d).isSome = true

/-! ## Lists -/

theorem roots_nodup_of {D : Type} : ∀ l : List (VRec D),
    ((l.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2).Nodup → (l.map VRec.root).Nodup
  | [], _ => List.nodup_nil
  | v :: l, h => by
    simp only [List.map_cons, List.flatMap_cons] at h
    have hd := List.disjoint_of_nodup_append h
    have h2 := (List.nodup_append.mp h).2.1
    refine List.nodup_cons.mpr ⟨fun hm => ?_, roots_nodup_of l h2⟩
    obtain ⟨w, hw, hwr⟩ := List.mem_map.mp hm
    refine hd (List.mem_cons_self (a := v.root)) (List.mem_flatMap.mpr ⟨(w.root, w.ds), List.mem_map_of_mem hw, ?_⟩)
    rw [hwr]; exact List.mem_cons_self

/-- A further dart of a vertex record is the root of no vertex record. -/
theorem not_root_of_mem_ds {D : Type} {l : List (VRec D)}
    (h : ((l.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2).Nodup) {v w : VRec D} (hv : v ∈ l)
    (hw : w ∈ l) {x : D} (hx : x ∈ v.ds) : w.root ≠ x := by
  intro hwx
  have heq := eq_of_nodup_flatMap h (List.mem_map_of_mem (f := fun v : VRec D => (v.root, v.ds)) hv)
    (List.mem_map_of_mem (f := fun v : VRec D => (v.root, v.ds)) hw)
    (x := x) (List.mem_cons_of_mem _ hx) (by rw [← hwx]; exact List.mem_cons_self)
  have hb := (List.nodup_flatMap.mp h).1 _ (List.mem_map_of_mem (f := fun v : VRec D => (v.root, v.ds)) hv)
  simp only [Prod.mk.injEq] at heq
  have : v.root ∈ v.ds := by rw [heq.1, hwx]; exact hx
  exact (List.nodup_cons.mp hb).1 this

/-- **The stretch of an edge after the visit**: on an edge of `F₁` each hanging tree with a crossing at its root. -/
theorem lookup_stretchAfter_map (r : Record) (V : WBVisitKeys) (k : ℕ) :
    ((r.stretches.map (V.stretchAfter r)).lookup k).getD [] =
      if k ∈ V.host r then ((r.stretches.lookup k).getD []).mapIdx
        (fun j t => (t.1, RTree.crossing (V.fringeKey r k j) V.PQ false t.2))
      else (r.stretches.lookup k).getD [] := by
  have key : ∀ l : List (ℕ × List (Bool × RTree)), (l.map (V.stretchAfter r)).lookup k =
      (l.lookup k).map fun x => (V.stretchAfter r (k, x)).2 := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih =>
      obtain ⟨k', x⟩ := s
      have hfst : (V.stretchAfter r (k', x)).1 = k' := by
        unfold WBVisitKeys.stretchAfter; split <;> rfl
      simp only [List.map_cons, List.lookup]
      rw [show V.stretchAfter r (k', x) = ((V.stretchAfter r (k', x)).1, (V.stretchAfter r (k', x)).2) from rfl,
        hfst]
      by_cases hk : k = k'
      · subst hk; simp
      · have : (k == k') = false := by simpa using hk
        simp only [this]; exact ih
  rw [key]
  cases hl : r.stretches.lookup k with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    unfold WBVisitKeys.stretchAfter
    split <;> simp_all

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

/-- The names of the visited corner leaves among the darts `ds` are distinct. -/
theorem nodup_fst_leafVisits (st : OState Dt) (W : Word) (csd : Dt → Option (List ℕ × List ℕ)) :
    ∀ ds : List Dt, ds.Nodup → (∀ a ∈ ds, ∀ a' ∈ ds, (csd a).isSome = true → (csd a').isSome = true →
      st.cname a = st.cname a' → a = a') → ((st.leafVisits W csd ds).map Prod.fst).Nodup
  | [], _, _ => by simp [OState.leafVisits]
  | a :: ds, hnd, hinj => by
    have ih := nodup_fst_leafVisits st W csd ds (List.nodup_cons.mp hnd).2
      (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    unfold OState.leafVisits at ih ⊢
    rw [List.filterMap_cons]
    cases hc : csd a with
    | none => simpa using ih
    | some xy =>
      simp only [Option.map_some, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      obtain ⟨b, hb, xy', hb', rfl⟩ := mem_leafVisits st W csd (ds := ds) (by unfold OState.leafVisits; exact hp)
      have := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (by rw [hc]; rfl) (by rw [hb']; rfl) hpe.symm
      subst this
      exact (List.nodup_cons.mp hnd).1 hb

/-- The strip of a visit has its key as its only leaf. -/
theorem leaves_leafVisits (st : OState Dt) (W : Word) (csd : Dt → Option (List ℕ × List ℕ)) (ds : List Dt) :
    ∀ p ∈ st.leafVisits W csd ds, p.2.leaves = [p.1] := by
  intro p hp
  obtain ⟨b, -, xy, -, rfl⟩ := mem_leafVisits st W csd hp
  rfl

/-- **The leaves of a vertex tree of a state with the unmarked invariant are the names of black further darts.** -/
theorem leaves_of_uinv {st : OState Dt} (hu : UInv Kt letters decs PM st) {v : VRec Dt} (hv : v ∈ st.verts) :
    ∀ c ∈ v.tree.leaves, ∃ x ∈ v.ds, st.black x = true ∧ st.cname x = c := by
  intro c hc
  rw [CTree.leaves_eq_items, hu.items v hv] at hc
  obtain ⟨it, hit, hget⟩ := List.mem_filterMap.mp hc
  obtain ⟨l, hl, hitl⟩ := List.mem_flatten.mp hit
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  refine ⟨x, hx, ?_⟩
  unfold OState.cornerItems at hitl
  cases hb : st.black x
  · rw [hb] at hitl
    simp only [Bool.false_eq_true, ↓reduceIte] at hitl
    obtain ⟨n, rfl⟩ := hu.seg_legs x hb it hitl
    simp at hget
  · rw [hb] at hitl
    simp only [↓reduceIte, List.mem_singleton] at hitl
    subst hitl
    simp at hget
    exact ⟨rfl, hget⟩

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem roots_nodup : (t.verts.map VRec.root).Nodup := roots_nodup_of _ c.hu.records.vertNodup

/-! ### The conjuncts of the denotation before the visit -/

theorem den_L : ∀ x, (e (t.S.left x)).val = r.graph.left.getD (e x) 0 := c.den.2.1.1
theorem den_R : ∀ x, (e (t.S.right x)).val = r.graph.right.getD (e x) 0 := c.den.2.1.2.1
theorem den_shore : ∀ x, t.C.shore x = r.graph.shore.getD (e x) false := c.den.2.1.2.2.1
theorem den_colour : ∀ x, t.C.faceColour x = r.graph.shaded.getD (e x) false := c.den.2.1.2.2.2.1
theorem den_cname : ∀ x, t.black x = true → t.cname x = r.graph.cornerNames.getD (e x) 0 := c.den.2.1.2.2.2.2.1
theorem den_verts : ∃ vs : List (VRec Dt), vs.Perm t.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
    (e v.root).val = w.1 ∧ CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees :=
  c.den.2.1.2.2.2.2.2.1
theorem den_fringes : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (t.fringes x) ((r.stretches.lookup (e x).val).getD []) :=
  c.den.2.1.2.2.2.2.2.2.1

/-- **The roots of the vertex trees of the record are distinct.** -/
theorem rec_roots_nodup : (r.vertexTrees.map Prod.fst).Nodup := by
  obtain ⟨vs, hp, hf⟩ := c.den_verts
  have key : ∀ (l : List (VRec Dt)) (m : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) l m →
      m.map Prod.fst = l.map fun v => (e v.root).val := by
    intro l m h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, h.1]
  have hmap := key vs r.vertexTrees hf
  rw [hmap]
  have h1 : (vs.map VRec.root).Nodup := (hp.map VRec.root).nodup_iff.mpr c.roots_nodup
  have : (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val := by simp
  rw [this]
  exact h1.map fun a b h => e.injective (Fin.ext h)

/-- A vertex tree of the record with the root of a state record. -/
theorem partner {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : ∃ v ∈ t.verts, (e v.root).val = w.1 := by
  obtain ⟨vs, hp, hf⟩ := c.den_verts
  obtain ⟨v, hv, h, -⟩ := forall₂_partner_left hf hw
  exact ⟨v, hp.subset hv, h⟩

/-- **No further dart of a vertex record is a root of the record.** -/
theorem not_isRoot {v : VRec Dt} (hv : v ∈ t.verts) {x : Dt} (hx : x ∈ v.ds) :
    WBVisitKeys.isRoot r (e x).val = false := by
  cases h : WBVisitKeys.isRoot r (e x).val with
  | false => rfl
  | true =>
    exfalso
    unfold WBVisitKeys.isRoot at h
    obtain ⟨w, hw, hwx⟩ := List.any_eq_true.mp h
    obtain ⟨v', hv', hv'w⟩ := c.partner hw
    have : v'.root = x := by
      apply e.injective; apply Fin.ext; rw [hv'w]; exact (beq_iff_eq.mp hwx)
    exact not_root_of_mem_ds c.hu.records.vertNodup hv hv' hx this

theorem isRoot_of_mem {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : WBVisitKeys.isRoot r w.1 = true :=
  List.any_eq_true.mpr ⟨w, hw, beq_self_eq_true _⟩

/-- A visited corner is black. -/
theorem black_of_csd {x : Dt} (hx : (pl.csd x).isSome = true) : t.black x = true := by
  have hL := ((c.vf.csd_some x).mp hx).1
  exact c.vf.hostBlack _ hL

theorem visited_iff' (x : Dt) : V.visited r (e x).val = true ↔ (pl.csd x).isSome = true :=
  visited_iff c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi c.vf.csd_some c.ghost x

theorem word_ne : r.program.word V.PQ ≠ [] := c.si.wordsNonempty V.PQ c.hP

/-- The names of the new crossings on the legs of the visited corner leaves. -/
theorem names_leaf (x : Dt) (xy : List ℕ × List ℕ) (hx : pl.csd x = some xy)
    (hr : WBVisitKeys.isRoot r (e x).val = false) :
    names (visitNm r e nm pl V) (V.cornerKey (e x).val) farSide 0 (r.program.word V.PQ).length = xy.1 ∧
      names (visitNm r e nm pl V) (V.cornerKey (e x).val) nearSide 0 (r.program.word V.PQ).length = xy.2 := by
  obtain ⟨h₁, h₂⟩ := csd_len c.vf hx
  obtain ⟨n₁, n₂⟩ := visitNm_leaf nm pl V hx hr
  rw [c.hW, ← h₁]
  refine ⟨n₂, ?_⟩
  rw [h₁, ← h₂]; exact n₁

/-- The names of the new crossing above a visited root. -/
theorem names_root (x : Dt) (xy : List ℕ × List ℕ) (hx : pl.csd x = some xy)
    (hr : WBVisitKeys.isRoot r (e x).val = true) :
    xy.1 = names (visitNm r e nm pl V) (V.cornerKey (e x).val) nearSide 0 (r.program.word V.PQ).length ∧
      xy.2 = names (visitNm r e nm pl V) (V.cornerKey (e x).val) farSide 0 (r.program.word V.PQ).length := by
  obtain ⟨h₁, h₂⟩ := csd_len c.vf hx
  obtain ⟨n₁, n₂⟩ := visitNm_root nm pl V hx hr
  rw [c.hW]
  refine ⟨?_, ?_⟩
  · rw [← h₁]; exact n₁.symm
  · rw [← h₂]; exact n₂.symm

/-- The keys of a vertex tree of the record lie below the base. -/
theorem keys_lt {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : ∀ κ ∈ w.2.keys, κ < V.b := fun κ hκ =>
  c.hb κ (List.mem_flatMap.mpr ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), hκ⟩)

theorem nm_old {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : ∀ κ ∈ w.2.keys, visitNm r e nm pl V κ = nm κ :=
  fun κ hκ => visitNm_old nm pl V (c.keys_lt hw κ hκ)

/-- **The strips put in the place of the leaves of a state tree** are those of the crossings on the legs. -/
theorem hleaf {v : VRec Dt} (hv : v ∈ t.verts) {T : CTree}
    (hT : ∀ c ∈ T.leaves, ∃ x ∈ v.ds, t.black x = true ∧ t.cname x = c) :
    ∀ c ∈ T.leaves, lookupFn (t.leafVisits (r.program.word V.PQ) pl.csd v.ds) c =
      (V.leafKey r c).map fun κ => visitAt r.program (visitNm r e nm pl V) V.PQ κ c :=
  leaves_visited r V c.visited_iff' (fun x hx => c.black_of_csd hx) c.den_cname c.hu.cname_inj hT
    (fun x hx => c.not_isRoot hv hx) (fun x xy hx hr => c.names_leaf x xy hx hr)

theorem hnd {v : VRec Dt} (hv : v ∈ t.verts) :
    ((t.leafVisits (r.program.word V.PQ) pl.csd v.ds).map Prod.fst).Nodup := by
  have hb := (List.nodup_flatMap.mp c.hu.records.vertNodup).1 _
    (List.mem_map_of_mem (f := fun v : VRec Dt => (v.root, v.ds)) hv)
  exact nodup_fst_leafVisits t _ pl.csd v.ds (List.nodup_cons.mp hb).2
    (fun a _ a' _ ha ha' hn => c.hu.cname_inj a a' (c.black_of_csd ha) (c.black_of_csd ha') hn)

/-- **A vertex tree other than that of `φ d` after the visit matches.** -/
theorem match_other {v : VRec Dt} (hv : v ∈ t.verts) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees)
    (hvw : (e v.root).val = w.1) (hm : CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm))
    (hκ : V.kQ ∉ w.2.keys) :
    CTree.Matches Kt (t.C.shore v.root) (t.visTree (r.program.word V.PQ) pl.csd v)
      ((V.vertexTree r w).2.toCTree r.program (visitNm r e nm pl V)) := by
  refine CTree.matches_of_merged Kt _ ?_
  have := vertexTree_merged r V hm.2 hκ (c.nm_old hw) c.word_ne _ (c.hnd hv)
    (leaves_leafVisits t _ pl.csd v.ds) (c.hleaf hv (leaves_of_uinv c.hu hv)) (pl.csd v.root)
    (by rw [← hvw]; exact c.visited_iff' v.root)
    (fun xy hxy => by
      rw [← hvw]
      exact c.names_root v.root xy hxy (by rw [hvw]; exact c.isRoot_of_mem hw))
  exact this

/-- The keys of the tree of a vertex of the record are distinct. -/
theorem keys_nodup_of {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2.keys.Nodup := by
  have h := c.si.keysNodup
  exact (List.nodup_flatMap.mp h).1 w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))

/-- **The tree of the vertex of `φ d` after the visit matches**: `κQ` dropped, the leaf of `q` bare. -/
theorem match_Q {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {rest : RForest}
    (ht : w.2 = .equality (.cons (.crossing V.kQ V.PQ false (.corner (t.cname pl.q))) rest) ∨
      (w.2 = .crossing V.kQ V.PQ false (.corner (t.cname pl.q)) ∧ rest = .nil))
    (hvw : (e pl.vQ).val = w.1)
    (hX : (⟨pl.vQ, pl.dsQ, pl.T₀.substAt (t.cname pl.q)
      (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf (t.cname pl.q)))⟩ : VRec Dt) ∈ t.verts)
    (hm : CTree.Matches Kt (t.C.shore pl.vQ) (pl.T₀.substAt (t.cname pl.q)
      (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf (t.cname pl.q)))) (w.2.toCTree r.program nm)) :
    CTree.Matches Kt (t.C.shore pl.vQ) (t.visTree (r.program.word V.PQ) pl.csd ⟨pl.vQ, pl.dsQ, pl.T₀⟩)
      ((V.vertexTree r w).2.toCTree r.program (visitNm r e nm pl V)) := by
  obtain ⟨R, hT₀, hkR⟩ := c.T₀
  set k := t.cname pl.q with hk
  have hsub : pl.T₀.substAt k (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf k)) =
      CTree.copy (.cons (stackOn pl.ps (.leaf k)) R) := by
    rw [hT₀, stackOn_open]
    simp only [CTree.substAt, CForest.substAt, if_true, CForest.substAt_of_not_mem _ _ _ hkR]
  rw [hsub] at hm hX
  -- the leaves of the old tree are distinct
  have hleavesX : (CTree.copy (.cons (stackOn pl.ps (.leaf k)) R)).leaves = k :: R.leaves := by
    rw [← stackOn_open]
    simp only [CTree.leaves, CForest.leaves, SymPlGH.Decision.Even.Open.leaves_stackOn, List.append_nil]
    rfl
  have hnodupX : (k :: R.leaves).Nodup := by
    rw [← hleavesX]
    have h := c.hu.leaves_nodup
    exact (List.nodup_flatMap.mp h).1 _ hX
  -- `k` is not a leaf of the other children of the record tree
  have hlw := (CTree.Merged.leaves_eq hm.2).trans (CTree.leaves_clean _)
  rw [hleavesX] at hlw
  have hkrest : k ∉ (rest.toCForest r.program nm).leaves := by
    rcases ht with h | ⟨h, rfl⟩
    · rw [h] at hlw
      simp [RTree.toCTree, RForest.toCForest, CTree.leaves, CForest.leaves, crossWord] at hlw
      rw [hlw]; exact (List.nodup_cons.mp hnodupX).1
    · simp [RForest.toCForest, CForest.leaves]
  have hκ : V.kQ ∉ rest.keys := by
    have hnd := c.keys_nodup_of hw
    rcases ht with h | ⟨h, rfl⟩
    · rw [h] at hnd
      simp only [RTree.keys, RForest.keys, List.nil_append, List.cons_append, List.nodup_cons, List.mem_append]
        at hnd
      exact fun hm' => hnd.1 (by simp [hm'])
    · simp [RForest.keys]
  have hdrop := dropKey_merged hkrest hκ hkR w.2 ht hm.2
  -- the leaves of the new tree are those of black further darts
  have hT : ∀ c' ∈ (CTree.copy (.cons (.leaf k) R)).leaves, ∃ x ∈ pl.dsQ, t.black x = true ∧ t.cname x = c' := by
    intro c' hc'
    have : c' ∈ (CTree.copy (.cons (stackOn pl.ps (.leaf k)) R)).leaves := by
      rw [hleavesX]; simpa [CTree.leaves, CForest.leaves] using hc'
    exact leaves_of_uinv c.hu hX c' this
  refine CTree.matches_of_merged Kt _ ?_
  have := vertexTree_merged_drop r V hdrop
    (fun κ hκ' => c.nm_old hw κ ((RTree.dropKey_keys_sublist V.kQ w.2).subset hκ')) c.word_ne _ (c.hnd hX)
    (leaves_leafVisits t _ pl.csd pl.dsQ) (c.hleaf hX hT) (pl.csd pl.vQ)
    (by rw [← hvw]; exact c.visited_iff' pl.vQ)
    (fun xy hxy => by
      rw [← hvw]
      exact c.names_root pl.vQ xy hxy (by rw [hvw]; exact c.isRoot_of_mem hw))
  rw [hT₀]
  exact this

/-- **The vertex trees of the record after the visit match the state trees after the visit** (on the old program,
with the naming after the visit). -/
theorem verts_match : ∃ vs : List (VRec Dt), vs.Perm t'.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
    (e v.root).val = w.1 ∧ CTree.Matches Kt (t'.C.shore v.root) v.tree
      (w.2.toCTree r.program (visitNm r e nm pl V))) vs (r.vertexTrees.map (V.vertexTree r)) := by
  rw [OState.shore_of_base c.vf.base]
  set X : VRec Dt := ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (t.cname pl.q)
    (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf (t.cname pl.q)))⟩ with hXdef
  have hX : X ∈ t.verts := by rw [c.vf.verts_old]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨wQ, hwQ, rest, hwQr, hwQt⟩ := c.treeQ
  have hW : r.program.word V.PQ = SymPlGH.Decision.Even.Open.stackWord pl.ps := c.hW
  refine verts_after r V (Kt := Kt) (nm := nm) (shore := t.C.shore)
    (fun v => (⟨v.root, v.ds, t.visTree (r.program.word V.PQ) pl.csd v⟩ : VRec Dt)) (fun _ => rfl)
    (X := X) (X₀ := ⟨pl.vQ, pl.dsQ, pl.T₀⟩) rfl c.vf.verts_old (by rw [hW]; exact c.vf.verts) c.roots_nodup
    c.den_verts ?_
  intro v hv w hw hvw hm
  by_cases hr : v.root = X.root
  · rw [if_pos hr]
    have hvX : v = X := List.inj_on_of_nodup_map c.roots_nodup hv hX hr
    subst hvX
    have hwQ' : w = wQ := List.inj_on_of_nodup_map c.rec_roots_nodup hw hwQ (by rw [← hvw, hwQr])
    subst hwQ'
    exact c.match_Q hw hwQt hvw hX hm
  · rw [if_neg hr]
    refine c.match_other hv hw hvw hm ?_
    intro hκ
    have hne : w ≠ wQ := by
      intro h; subst h
      exact hr (e.injective (Fin.ext (by rw [hvw, hwQr])))
    have hmemQ : V.kQ ∈ wQ.2.keys := by
      rcases hwQt with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]
    have hnd : (r.vertexTrees.flatMap fun w => w.2.keys).Nodup := by
      have h := c.si.keysNodup
      unfold Record.rtrees at h
      rw [List.flatMap_append, List.flatMap_map] at h
      exact (List.nodup_append.mp h).1
    exact hne (eq_of_nodup_flatMap hnd hw hwQ hκ hmemQ)

/-- **The hanging trees after the visit match the replayed fringes** (on the old program, with the naming after
the visit). -/
theorem fringes_match : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program (visitNm r e nm pl V))) (t'.fringes x)
      (((r.stretches.map (V.stretchAfter r)).lookup (e x).val).getD []) := by
  intro x
  rw [lookup_stretchAfter_map, c.vf.fringes x]
  have hold := c.den_fringes x
  have hkeys : ∀ g ∈ (r.stretches.lookup (e x).val).getD [], ∀ κ ∈ g.2.keys, visitNm r e nm pl V κ = nm κ := by
    intro g hg κ hκ
    refine visitNm_old nm pl V (c.hb κ (List.mem_flatMap.mpr ⟨g.2, List.mem_append_right _ ?_, hκ⟩))
    cases hl : r.stretches.lookup (e x).val with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      rw [hl, Option.getD_some] at hg
      obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.mp hl
      exact List.mem_flatMap.mpr ⟨((e x).val, l), by rw [he]; exact List.mem_append_right _ List.mem_cons_self,
        List.mem_map_of_mem hg⟩
  by_cases hx : x ∈ pl.L
  · have hh : (e x).val ∈ V.host r := by
      rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi]
      exact List.mem_map_of_mem hx
    rw [if_pos hh]
    have hlen : (pl.fsd x).length = (t.fringes x).length := c.vf.fsd_len x hx
    rw [← c.hW]
    refine fringes_after c.word_ne (V.fringeKey r (e x).val) (t.fringes x) _ (pl.fsd x) hold hlen hkeys ?_
    intro j hj
    obtain ⟨h₁, h₂⟩ := fsd_len' c.vf hx (List.getElem_mem hj)
    obtain ⟨n₁, n₂⟩ := visitNm_fringe (r := r) (e := e) nm pl V x hj
    rw [c.hW, ← h₁]
    refine ⟨n₁, ?_⟩
    rw [h₁, ← h₂]; exact n₂
  · have hh : (e x).val ∉ V.host r := by
      rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi]
      intro hm
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
      exact hx (by rw [← e.injective (Fin.ext hye)]; exact hy)
    rw [if_neg hh, c.vf.fsd_off x hx, replayFringes_nil]
    refine forall₂_imp_mem_both hold fun f _ g hg ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
    rw [RTree.toCTree_congr r.program nm _ g.2 (hkeys g hg)]
    exact h₂

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
