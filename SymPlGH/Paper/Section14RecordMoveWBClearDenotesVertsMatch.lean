module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesVerts

/-!
# The vertex trees after the pass match (proof of Theorem 14.10, `Clearing`)

* `PassAt.toCTree_main`: the record tree with the corner leaf of `k` stands, after the pass, for its old tree of the
  diagram with the strip of the pass joined above the leaf;
* `PassAt.toCTree_other`: every other vertex tree stands for its old tree;
* `PassAt.next_verts`: the vertex records of the state after the pass match the vertex trees of the record after
  the pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

theorem hV : ∃ vs : List (VRec Dt), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
    (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
      vs r.vertexTrees := P.den.2.1.2.2.2.2.2.1

/-- **The corner leaves of the vertex trees are distinct.** -/
theorem corners_nodup : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).Nodup := by
  obtain ⟨vs, hp, hf⟩ := P.hV
  have h₁ : (vs.flatMap fun v => v.tree.leaves) = (r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames := by
    rw [List.flatMap_map]
    clear hp
    generalize r.vertexTrees = W at hf ⊢
    induction hf with
    | nil => rfl
    | @cons v w vs ws hvw _ ih =>
      simp only [List.flatMap_cons, ih]
      rw [hvw.2.1.leaves, RTree.leaves_toCTree]
  rw [← h₁]
  exact (hp.flatMap_right _).nodup_iff.mpr P.leaves_nodup

/-- The keys of the trees of the record are distinct. -/
theorem keys_nodup : (r.rtrees.flatMap RTree.keys).Nodup := P.stage.keysNodup

theorem vt_mem_rtrees {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2 ∈ r.rtrees :=
  List.mem_append_left _ (List.mem_map_of_mem hw)

theorem vt_mem_trees {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2 ∈ r.trees :=
  List.mem_append_left _ (List.mem_map_of_mem hw)

/-- The keys of a vertex tree are no keys of the moved stretch. -/
theorem vt_not_IK {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {κ : ℕ} (hκ : κ ∈ w.2.keys) :
    κ ∉ intervalKeys (r.passFz (e k).val) := by
  intro h
  obtain ⟨g, hg, hgκ⟩ := List.mem_flatMap.mp h
  have hg' : g.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
    have := stretchOf_trees _ g hg
    rcases List.mem_append.mp this with h' | h'
    · -- a stretch tree is listed among the stretches
      unfold Record.passFz Record.stretchOf at hg
      cases hl : r.stretches.lookup (r.graph.L (e k).val) with
      | none => rw [hl] at hg; simp at hg
      | some l =>
        rw [hl, Option.getD_some] at hg
        exact List.mem_flatMap.mpr ⟨_, mem_of_lookup hl, List.mem_map_of_mem hg⟩
    · exact h'
  exact not_mem_flatMap_append_nodup P.keys_nodup (List.mem_map_of_mem hw) hg' hκ hgκ

theorem keys_nodup_of_vt {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2.keys.Nodup :=
  (List.nodup_flatMap.mp P.keys_nodup).1 _ (P.vt_mem_rtrees hw)

theorem cornerNames_nodup_of_vt {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2.cornerNames.Nodup :=
  (List.nodup_flatMap.mp P.corners_nodup).1 _ (List.mem_map_of_mem hw)

/-- The crossing found above the corner leaf lies in the vertex tree holding the corner leaf. -/
theorem found_in {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) (hcn : r.passCn (e k).val ∈ w.2.cornerNames)
    {x : ℕ × ℕ × Bool} (hx : r.passFound (e k).val = some x) :
    w.2.cornerCrossing (r.passCn (e k).val) = some x := by
  obtain ⟨κ, p, inv⟩ := x
  obtain ⟨v, hv, hvc, -, -⟩ := passFound_spec P.stage hx
  have hvn := RTree.mem_cornerNames_of_cornerCrossing _ v.2 hvc
  have := SymPlGH.Decision.Even.Open.eq_of_mem_flatMap_nodup RTree.cornerNames P.corners_nodup (List.mem_map_of_mem hv)
    (List.mem_map_of_mem hw) hvn hcn
  rw [← this]
  exact hvc

/-- **The record tree with the corner leaf of `k`, after the pass**, stands for its old tree of the diagram with the
strip of the pass joined above the leaf. -/
theorem toCTree_main {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) (hcn : r.passCn (e k).val ∈ w.2.cornerNames) :
    (r.passTree (e k).val w.2).toCTree (r.passWs (e k).val) P.nm' =
      (w.2.toCTree r.program nm).growAt (r.passCn (e k).val) P.passStrip := by
  obtain ⟨more, hmore, hj⟩ := P.join
  obtain ⟨-, -, -, -, -, -, -, hfr, hks, hkn⟩ := passWs_facts P.stage P.spot
  have hb := P.stage.treesBelow _ (P.vt_mem_trees hw)
  rw [hmore]
  unfold Record.passTree
  cases hf : r.passFound (e k).val with
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    have hfresh : r.passFresh (e k).val = false := by rw [hfr, hf]; rfl
    have hκ : r.passKey (e k).val = κ := hks κ p inv hf
    rw [hf] at hj
    simp only [hfresh, Bool.false_eq_true, ↓reduceIte]
    rw [hκ] at hj ⊢
    exact RTree.toCTree_setNode r.program more P.stage.backward nm P.nm' _ κ p _ inv _ _ _ hj w.2 hb
      (fun κ' hκ' hne s i => by
        refine passNaming_of_ne _ _ _ _ _ _ _ _ ?_ (P.vt_not_IK hw hκ') s i
        rw [hκ]; exact hne)
      (P.keys_nodup_of_vt hw) (P.cornerNames_nodup_of_vt hw) (P.found_in hw hcn hf)
  | none =>
    have hfresh : r.passFresh (e k).val = true := by rw [hfr, hf]; rfl
    rw [hf] at hj
    simp only [hfresh, ↓reduceIte]
    exact RTree.toCTree_substCorner r.program more P.stage.backward nm P.nm' _ _ _ _ _ _ hj w.2 hb
      (fun κ' hκ' s i => by
        refine passNaming_of_ne _ _ _ _ _ _ _ _ ?_ (P.vt_not_IK hw hκ') s i
        rw [hkn hf]
        exact Nat.ne_of_lt (lt_keyBound_of_tree r (P.vt_mem_trees hw) hκ'))
      hcn (P.cornerNames_nodup_of_vt hw) (passFound_none hf w hw)

/-- **Every other vertex tree stands, after the pass, for its old tree of the diagram.** -/
theorem toCTree_other {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) (hcn : r.passCn (e k).val ∉ w.2.cornerNames) :
    (r.passTree (e k).val w.2).toCTree (r.passWs (e k).val) P.nm' = w.2.toCTree r.program nm := by
  obtain ⟨more, hmore, -⟩ := P.join
  obtain ⟨-, -, -, -, -, -, -, hfr, hks, hkn⟩ := passWs_facts P.stage P.spot
  have hb := P.stage.treesBelow _ (P.vt_mem_trees hw)
  rw [hmore]
  unfold Record.passTree
  cases hf : r.passFound (e k).val with
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    have hfresh : r.passFresh (e k).val = false := by rw [hfr, hf]; rfl
    have hκ : r.passKey (e k).val = κ := hks κ p inv hf
    obtain ⟨v, hv, hvc, hvk, -⟩ := passFound_spec P.stage hf
    have hκw : κ ∉ w.2.keys := by
      intro h
      have := SymPlGH.Decision.Even.Open.eq_of_mem_flatMap_nodup RTree.keys P.keys_nodup (P.vt_mem_rtrees hw) (P.vt_mem_rtrees hv) h
        (RTree.crossingKeys_sub_keys _ κ hvk)
      exact hcn (this ▸ RTree.mem_cornerNames_of_cornerCrossing _ v.2 hvc)
    simp only [hfresh, Bool.false_eq_true, ↓reduceIte, hκ]
    rw [RTree.setNode_of_not_mem κ _ w.2 hκw]
    exact RTree.toCTree_append r.program more P.stage.backward nm P.nm' w.2 hb fun κ' hκ' s i => by
      refine passNaming_of_ne _ _ _ _ _ _ _ _ ?_ (P.vt_not_IK hw hκ') s i
      rw [hκ]; exact fun e => hκw (e ▸ hκ')
  | none =>
    have hfresh : r.passFresh (e k).val = true := by rw [hfr, hf]; rfl
    simp only [hfresh, ↓reduceIte]
    rw [RTree.substCorner_of_not_mem _ _ w.2 hcn]
    exact RTree.toCTree_append r.program more P.stage.backward nm P.nm' w.2 hb fun κ' hκ' s i => by
      refine passNaming_of_ne _ _ _ _ _ _ _ _ ?_ (P.vt_not_IK hw hκ') s i
      rw [hkn hf]
      exact Nat.ne_of_lt (lt_keyBound_of_tree r (P.vt_mem_trees hw) hκ')

omit [Fintype Dt] [DecidableEq Dt] P in
/-- A relation between two lists, related member by member, implies one that holds of the related members. -/
theorem forall₂_imp_mem_pass {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b ∈ m, R a b → S a b) → List.Forall₂ S l m
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h₁ h₂, h => .cons (h _ List.mem_cons_self _ List.mem_cons_self h₁)
      (forall₂_imp_mem_pass h₂ fun a ha b hb hab => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)

/-- The tree of the vertex of `k` after the pass. -/
theorem passTree_eq : (st.passNorm k).passTree Kt T k ys = T.substAt (st.cname k) (stripOn P.passStrip (st.cname k)) := rfl

/-- The leaves of the tree of the vertex of `k` are distinct. -/
theorem leaves_nodup_T : T.leaves.Nodup :=
  (List.nodup_flatMap.mp P.leaves_nodup).1 _ P.vert

/-- **The vertex records after the pass match the vertex trees of the record after the pass.** -/
theorem next_verts {st' : OState Dt} {pre post : List (VRec Dt)}
    (hsplit : st.verts.Perm (pre ++ ⟨r₀, ds, T⟩ :: post))
    (hv' : st'.verts.Perm (pre ++ ⟨r₀, ds, T.substAt (st.cname k) (stripOn P.passStrip (st.cname k))⟩ :: post)) :
    ∃ vs : List (VRec Dt), vs.Perm st'.verts ∧
    List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) => (e v.root).val = w.1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree (r.passWs (e k).val) P.nm'))
      vs (r.vertexTrees.map fun v => (v.1, r.passTree (e k).val v.2)) := by
  classical
  obtain ⟨vs, hp, hf⟩ := P.hV
  set x : VRec Dt := ⟨r₀, ds, T⟩
  set x' : VRec Dt := ⟨r₀, ds, T.substAt (st.cname k) (stripOn P.passStrip (st.cname k))⟩
  have hx : x ∉ pre ++ post := by
    intro h
    have hnd := hsplit.nodup_iff.mp P.verts_nodup
    exact (List.nodup_middle.mp hnd |> List.nodup_cons.mp).1 h
  refine ⟨vs.map fun v => if v = x then x' else v, ?_, ?_⟩
  · refine ((hp.trans hsplit).map _).trans ?_
    rw [map_replace_split hx]
    exact hv'.symm
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_imp_mem_pass hf ?_
    intro v hv w hw hvw
    have hvm : v ∈ st.verts := hp.subset hv
    by_cases hvx : v = x
    · subst hvx
      simp only [↓reduceIte]
      have hcn : r.passCn (e k).val ∈ w.2.cornerNames := by
        rw [← RTree.leaves_toCTree r.program nm, ← hvw.2.1.leaves, ← P.cname_eq]
        exact P.leaf_mem
      refine ⟨hvw.1, ?_⟩
      rw [P.toCTree_main hw hcn, ← P.cname_eq]
      exact CTree.Matches.growAt' hvw.2 (st.cname k) P.strip_sides P.strip_ne P.leaf_mem P.leaves_nodup_T
    · simp only [hvx, ↓reduceIte]
      have hcn : r.passCn (e k).val ∉ w.2.cornerNames := by
        rw [← RTree.leaves_toCTree r.program nm, ← hvw.2.1.leaves, ← P.cname_eq]
        intro h
        exact hvx (SymPlGH.Decision.Even.Open.eq_of_mem_flatMap_nodup (fun v : VRec Dt => v.tree.leaves) P.leaves_nodup hvm P.vert h
          P.leaf_mem)
      exact ⟨hvw.1, by rw [P.toCTree_other hw hcn]; exact hvw.2⟩

end PassAt

end SymPlGH.Paper.Section14Record
