module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDenotes
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOut
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsValue

/-!
# The unshaded bigon on records: the trees the merge reads after the visit (Theorem 14.10, `The diagram`)

After the visit, the tree of the vertex of `i` is the root crossing of the visit of `i` above its old tree, whose first
child is still the chain of the deleted `P` (`VisitCtx.visit_treeX`), and the tree of the vertex of `F i` has the bare
corner of the deleted `Q` as its first child (`VisitCtx.visit_treeY`): neither the corner of the deleted `P` nor the
root corner of `F i` is visited.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem Record.mgTreeX_eq {r : Record} (hnd : (r.vertexTrees.map Prod.fst).Nodup) {w : ℕ × RTree}
    (hw : w ∈ r.vertexTrees) : r.mgTreeX w.1 = w.2 := by
  unfold Record.mgTreeX
  cases hc : r.vertexTrees.find? (fun w' => decide (w'.1 = w.1)) with
  | none =>
      rw [List.find?_eq_none] at hc
      exact absurd (by simp) (hc w hw)
  | some w' =>
      have hm := List.mem_of_find?_eq_some hc
      have he : w'.1 = w.1 := by simpa using List.find?_some hc
      have := List.inj_on_of_nodup_map hnd hm hw he
      subst this
      rfl

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **No crossing on the leg of a corner whose name no visited corner has.** -/
theorem leafKey_none {k : ℕ} (hk : ∀ y, (pl.csd y).isSome = true → t.cname y ≠ k) : V.leafKey r k = none := by
  unfold WBVisitKeys.leafKey
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx hc
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hc
  obtain ⟨⟨hv, -⟩, hn⟩ := hc
  have hxl : x < r.graph.count := List.mem_range.mp hx
  set y := e.symm ⟨x, hxl⟩ with hy
  have hey : (e y).val = x := by rw [hy, Equiv.apply_symm_apply]
  rw [← hey] at hv hn
  have hcs := (c.visited_iff' y).mp hv
  apply hk y hcs
  rw [c.den_cname y (c.black_of_csd hcs)]
  exact hn

/-- The corner of `q` is not visited, nor any corner of its name. -/
theorem leafKey_q : V.leafKey r (t.cname pl.q) = none := by
  refine c.leafKey_none fun y hy he => ?_
  have hyq := c.hu.cname_inj y pl.q (c.black_of_csd hy) c.vf.blackQ he
  subst hyq
  exact ((c.vf.csd_some _).mp hy).2.1 rfl

/-- **The tree of the vertex of `F i` after the visit** has the bare corner of `q` as its first child, when its root
corner is not visited. -/
theorem visit_treeY {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hφ : pl.csd pl.vQ = none) :
    ∀ w ∈ (V.visitRecord r ops).vertexTrees, w.1 = (e pl.vQ).val → ∃ (body : RTree) (rest : RForest), w.2 = body ∧
      (body = .equality (.cons (.corner (t.cname pl.q)) rest) ∨ body = .corner (t.cname pl.q)) := by
  intro w hw hw1
  rw [V.visitRecord_vertexTrees r ops] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  have h01 : w₀.1 = (e pl.vQ).val := hw1
  obtain ⟨w₁, hw₁, rest, hw₁1, hw₁2⟩ := c.treeQ
  have heq : w₀ = w₁ := List.inj_on_of_nodup_map c.rec_roots_nodup hw₀ hw₁ (h01.trans hw₁1.symm)
  subst heq
  have hnv : V.visited r w₀.1 = false := by
    rw [h01]
    cases hv : V.visited r (e pl.vQ).val
    · rfl
    · have := (c.visited_iff' pl.vQ).mp hv; rw [hφ] at this; cases this
  rw [WBVisitKeys.vertexTree_snd, hnv]
  simp only [Bool.false_eq_true, ↓reduceIte, WBVisitKeys.innerTree]
  have hlq := c.leafKey_q
  rcases hw₁2 with h | ⟨h, -⟩ <;> rw [h]
  · refine ⟨_, RForest.visitLeaves (V.leafKey r) V.PQ (RForest.dropKey V.kQ rest), rfl, Or.inl ?_⟩
    simp [RTree.dropKey, RForest.dropKey, RTree.visitLeaves, RForest.visitLeaves, hlq]
  · refine ⟨_, .nil, rfl, Or.inr ?_⟩
    simp [RTree.dropKey, RTree.visitLeaves, hlq]

/-- **The tree of the vertex of `i` after the visit** is the root crossing of the visit of `i` above its old tree,
whose first child is still the chain of the corner `z`, when that corner is not visited. -/
theorem visit_treeX {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    {z : Dt} (hz : pl.csd z = none) (hzb : t.black z = true) {A : RTree}
    (hA : A = .corner (t.cname z) ∨ ∃ κ p b, A = .crossing κ p b (.corner (t.cname z)))
    (hR : RootShape r (e d).val A) :
    ∀ w ∈ (V.visitRecord r ops).vertexTrees, w.1 = (e d).val → ∃ (body Ar : RTree) (rest : RForest),
      w.2 = wrapRoot (some (V.cornerKey (e d).val, V.PQ, false)) body ∧
        (body = .equality (.cons Ar rest) ∨ body = Ar) ∧ Ar.chainTo (t.cname z) = true := by
  intro w hw hw1
  rw [V.visitRecord_vertexTrees r ops] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
  have h01 : w₀.1 = (e d).val := hw1
  have hv : V.visited r w₀.1 = true := by rw [h01]; exact (c.visited_iff' d).mpr c.dvis
  have hlz : V.leafKey r (t.cname z) = none := by
    refine c.leafKey_none fun y hy he => ?_
    have hyz := c.hu.cname_inj y z (c.black_of_csd hy) hzb he
    subst hyz
    rw [hz] at hy; cases hy
  have htw : r.wbTreeAt (e d).val = w₀.2 := by rw [← h01]; exact Record.wbTreeAt_eq c.rec_roots_nodup hw₀
  rw [WBVisitKeys.vertexTree_snd, hv, h01]
  simp only [↓reduceIte, WBVisitKeys.innerTree]
  -- the chain of `z` after the visit
  have hchain : ∃ Ar, RTree.visitLeaves (V.leafKey r) V.PQ (RTree.dropKey V.kQ A) = Ar ∧
      Ar.chainTo (t.cname z) = true := by
    rcases hA with rfl | ⟨κ, p, b, rfl⟩
    · exact ⟨_, rfl, by simp [RTree.dropKey, RTree.visitLeaves, hlz, RTree.chainTo]⟩
    · by_cases hκ : κ = V.kQ
      · exact ⟨_, rfl, by simp [RTree.dropKey, hκ, RTree.visitLeaves, hlz, RTree.chainTo]⟩
      · exact ⟨_, rfl, by simp [RTree.dropKey, hκ, RTree.visitLeaves, hlz, RTree.chainTo]⟩
  obtain ⟨Ar, hAr, hch⟩ := hchain
  rcases hR with h | ⟨rest, h⟩ <;> rw [htw] at h <;> rw [h]
  · exact ⟨_, Ar, .nil, rfl, Or.inr hAr, hch⟩
  · refine ⟨_, Ar, RForest.visitLeaves (V.leafKey r) V.PQ (RForest.dropKey V.kQ rest), rfl, Or.inl ?_, hch⟩
    simp only [RTree.dropKey, RTree.visitLeaves, RForest.dropKey, RForest.visitLeaves]
    rw [hAr]

/-- **The root crossing of the visit** read by the merge, at the vertex of `i`. -/
theorem visit_mgRoot {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hdv : ∃ v ∈ t.verts, v.root = d) :
    (V.visitRecord r ops).mgRoot (e d).val true = some (V.cornerKey (e d).val, V.PQ, false) := by
  unfold Record.mgRoot
  simp only [↓reduceIte]
  obtain ⟨w₀, hw₀, hw₀1⟩ : ∃ w₀ ∈ r.vertexTrees, w₀.1 = (e d).val := by
    obtain ⟨vs, hvs, hF⟩ := c.den_verts
    obtain ⟨v, hv, hvr⟩ := hdv
    obtain ⟨w, hw, hvw⟩ := SymPlGH.Decision.Even.Open.forall₂_mem_left_exists hF (hvs.mem_iff.mpr hv)
    exact ⟨w, hw, by rw [← hvw.1, hvr]⟩
  have hnd : ((V.visitRecord r ops).vertexTrees.map Prod.fst).Nodup := by
    rw [V.visitRecord_vertexTrees r ops, List.map_map]
    have : (Prod.fst ∘ V.vertexTree r) = Prod.fst := by funext v; rfl
    rw [this]; exact c.rec_roots_nodup
  have hmem : V.vertexTree r w₀ ∈ (V.visitRecord r ops).vertexTrees := by
    rw [V.visitRecord_vertexTrees r ops]; exact List.mem_map_of_mem hw₀
  have h1 : (V.vertexTree r w₀).1 = (e d).val := hw₀1
  rw [← h1, Record.mgTreeX_eq hnd hmem, WBVisitKeys.vertexTree_snd]
  have hv : V.visited r w₀.1 = true := by rw [hw₀1]; exact (c.visited_iff' d).mpr c.dvis
  rw [hv]
  simp only [↓reduceIte, RTree.rootCross?]
  rfl

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
