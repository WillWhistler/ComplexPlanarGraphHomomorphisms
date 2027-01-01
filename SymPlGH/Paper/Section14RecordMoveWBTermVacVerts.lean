module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacOp

/-!
# The unshaded bigon on records: the vertex trees after the vacuum step (Theorem 14.10, `The content`)

When the state puts the strip `x = ([M], [a₁], [a₂])` in place of the corner leaf `k` of the deleted `Q` in the tree
of the vertex of `φ d`, the record joins it to the crossing just above `k` (`Record.vacTrees`). The vertex trees of
the state, in some order, still match those of the record, at the same roots (`vac_verts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- A relation between two lists, related member by member, implies one that holds of the related members. -/
theorem forall₂_imp_mem_both {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b ∈ m, R a b → S a b) → List.Forall₂ S l m
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h₁ h₂, h => .cons (h _ List.mem_cons_self _ List.mem_cons_self h₁)
      (forall₂_imp_mem_both h₂ fun a ha b hb hab => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)

/-- The first entries of two lists related member by member through a map of the first. -/
theorem wb_forall₂_map_fst {α β γ : Type} {R : α → β × γ → Prop} (g : α → β) (hg : ∀ a b, R a b → g a = b.1) :
    ∀ {l : List α} {m : List (β × γ)}, List.Forall₂ R l m → m.map Prod.fst = l.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h₁ h₂ => by
      simp only [List.map_cons, hg _ _ h₁, wb_forall₂_map_fst g hg h₂]

/-- The vertex tree of a root, in a list with distinct roots. -/
theorem Record.wbTreeAt_eq {r : Record} (hnd : (r.vertexTrees.map Prod.fst).Nodup) {w : ℕ × RTree}
    (hw : w ∈ r.vertexTrees) : r.wbTreeAt w.1 = w.2 := by
  unfold Record.wbTreeAt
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

mutual
theorem RTree.crossAt_lt {b k : ℕ} : ∀ {t : RTree}, t.NodesBelow b → ∀ {x : ℕ × ℕ × Bool}, t.crossAt k = some x →
    x.2.1 < b
  | .equality cs, h, x, hx => RForest.crossAt_lt (t := cs) h hx
  | .crossing key p inv c, h, x, hx => by
      simp only [RTree.crossAt] at hx
      split at hx
      · simp only [Option.some.injEq] at hx
        subst hx
        exact h.1
      · exact RTree.crossAt_lt h.2 hx
  | .readout _ _ _ _, _, _, hx => by simp [RTree.crossAt] at hx
  | .corner _, _, _, hx => by simp [RTree.crossAt] at hx

theorem RForest.crossAt_lt {b k : ℕ} : ∀ {t : RForest}, t.NodesBelow b → ∀ {x : ℕ × ℕ × Bool}, t.crossAt k = some x →
    x.2.1 < b
  | .nil, _, _, hx => by simp [RForest.crossAt] at hx
  | .cons t rest, h, x, hx => by
      simp only [RForest.crossAt] at hx
      split at hx
      · next y hy =>
        simp only [Option.some.injEq] at hx
        subst hx
        exact RTree.crossAt_lt h.1 hy
      · exact RForest.crossAt_lt h.2 hx
end

/-- The vertex records of a state after the strip `x` is put in place of the leaf `k` in the tree of the root `v₀`. -/
def vacVerts {Dt : Type} [DecidableEq Dt] (v₀ : Dt) (k : ℕ) (x : Word × List ℕ × List ℕ) (vs : List (VRec Dt)) :
    List (VRec Dt) :=
  vs.map fun v => if v.root = v₀ then ⟨v.root, v.ds, v.tree.substAt k (stripOn x k)⟩ else v

/-- **The vertex trees after the vacuum step** (proof of Theorem 14.10, `The content`): when the vertex records of
the state match the vertex trees of the record, those with the strip `([M], [a₁], [a₂])` in place of the leaf of the
deleted `Q` match the vertex trees of `Record.vacTrees`, with the naming `vacNaming`. -/
theorem vac_verts {Kt : OpenKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ} {v₀ : Dt}
    (hV : ∃ vs : List (VRec Dt), vs.Perm s.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (s.C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees)
    (hroots : (s.verts.map VRec.root).Nodup) (hφ : (e v₀).val = r.graph.vacPhi i)
    (hB : Backward r.program) (hbelow : ∀ w ∈ r.vertexTrees, w.2.NodesBelow r.program.length)
    (hcn : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup) (hk : r.vacCorner i ∈ (r.wbTreeAt (r.graph.vacPhi i)).cornerNames)
    (hT : ∀ v ∈ s.verts, v.root = v₀ → r.vacCorner i ∈ v.tree.leaves ∧ v.tree.leaves.Nodup) :
    ∃ vs : List (VRec Dt), vs.Perm (vacVerts v₀ (r.vacCorner i) ([M], [a₁], [a₂]) s.verts) ∧
      List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
        (e v.root).val = w.1 ∧ CTree.Matches Kt (s.C.shore v.root) v.tree
          (w.2.toCTree (r.vacTrees i M).program
            (vacNaming nm r.vacFreshKey (vacKey (r.vacCross i)) (vacLen r.program (r.vacCross i)) a₁ a₂)))
        vs (r.vacTrees i M).vertexTrees := by
  obtain ⟨vs, hperm, hall⟩ := hV
  set k := r.vacCorner i with hkdef
  set x : Word × List ℕ × List ℕ := ([M], [a₁], [a₂]) with hxdef
  set nm' := vacNaming nm r.vacFreshKey (vacKey (r.vacCross i)) (vacLen r.program (r.vacCross i)) a₁ a₂ with hnm'
  -- the roots of the record are distinct
  have hvsnd : (vs.map VRec.root).Nodup := (hperm.map VRec.root).nodup_iff.mpr hroots
  have hrnd : (r.vertexTrees.map Prod.fst).Nodup := by
    rw [wb_forall₂_map_fst (fun v : VRec Dt => (e v.root).val) (fun a b h => h.1) hall]
    have := hvsnd.map (f := fun d : Dt => (e d).val) (fun a b h => e.injective (Fin.ext h))
    rw [List.map_map] at this
    exact this
  have hfresh : ∀ w ∈ r.vertexTrees, ∀ κ ∈ w.2.keys, κ ≠ r.vacFreshKey := fun w hw κ hκ =>
    Nat.ne_of_lt (Record.key_lt_vacFreshKey (List.mem_flatMap.mpr
      ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), hκ⟩))
  refine ⟨vacVerts v₀ k x vs, hperm.map _, ?_⟩
  unfold vacVerts Record.vacTrees
  simp only
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine forall₂_imp_mem_both hall fun v hv w hw ⟨hroot, hmatch⟩ => ?_
  have hvs : v ∈ s.verts := hperm.subset hv
  by_cases hv₀ : v.root = v₀
  · -- the vertex of `φ d`
    have hw₁ : w.1 = r.graph.vacPhi i := by rw [← hroot, hv₀, hφ]
    have htw : r.wbTreeAt (r.graph.vacPhi i) = w.2 := by rw [← hw₁]; exact Record.wbTreeAt_eq hrnd hw
    obtain ⟨hkT, hndT⟩ := hT v hvs hv₀
    simp only [hv₀, ↓reduceIte, hw₁]
    refine ⟨by rw [← hw₁, ← hroot, hv₀], ?_⟩
    have hcr : ∀ y ∈ r.vacCross i, y.2.1 < r.program.length := fun y hy =>
      RTree.crossAt_lt (hbelow w hw) (by rw [← htw]; exact hy)
    have hj := vacJoin_spec r.program nm r.vacFreshKey M a₁ a₂ (r.vacCross i) hcr
    rw [htw] at hcn hk
    have hcross : r.vacCross i = w.2.crossAt k := by
      unfold Record.vacCross; rw [htw]
    rw [hcross] at hj
    rw [RTree.toCTree_vacAt r.program _ hB nm nm' k r.vacFreshKey _ [M] [a₁] [a₂] w.2 (hbelow w hw)
      (fun κ hκ s' i' => vacNaming_of_ne nm _ _ _ a₁ a₂ (hfresh w hw κ hκ) s' i') hk hcn
      (by rw [← hcross]; rw [← hcross] at hj; exact hj)]
    rw [hv₀] at hmatch
    exact hmatch.growAt' k (x := x) (fun y hy => by
        rw [List.mem_singleton] at hy; subst hy; exact ⟨rfl, rfl⟩) (List.cons_ne_nil _ _) hkT hndT
  · -- the other vertices
    have hw₁ : w.1 ≠ r.graph.vacPhi i := by
      rw [← hroot, ← hφ]
      intro h
      exact hv₀ (e.injective (Fin.ext h))
    simp only [hv₀, ↓reduceIte, hw₁]
    refine ⟨hroot, ?_⟩
    rw [RTree.toCTree_append r.program _ hB nm nm' w.2 (hbelow w hw)
      (fun κ hκ s' i' => vacNaming_of_ne nm _ _ _ a₁ a₂ (hfresh w hw κ hκ) s' i')]
    exact hmatch

end SymPlGH.Paper.Section14Record
