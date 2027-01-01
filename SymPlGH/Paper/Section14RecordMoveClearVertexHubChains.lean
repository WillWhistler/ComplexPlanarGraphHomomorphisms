module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubDrop

/-!
# The chains of the cleared tree, its marks in its tree (proof of Theorem 14.10, `Clearing`)

The record reads the canonical state before the re-rooting: the tree of the vertex of `x` without its marks. The
state drops the marks of its tree and renames the legs `Ax` to `Bx` (`HubClear.HubDropAt`). The record chains of the
cleared tree spell the state chains not over the marks, with a naming that reads the renamed legs at the keys of the
tree of the vertex and the old names everywhere else (`HubClear.chain_data_hub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

mutual
/-- **A renaming of the legs keeps a tree good.** -/
theorem CTree.Good.mapLegs_cv (σ : ℕ → ℕ) : ∀ {t : CTree}, t.Good → (t.mapLegs σ).Good
  | .copy .nil, h => absurd rfl h.1
  | .copy (.cons u rest), h => ⟨fun h' => (by cases h'), CForest.Good.mapLegs_cv σ (cs := .cons u rest) h.2⟩
  | .strip W a b c, h => ⟨by simpa using h.1, by simpa using h.2.1, CTree.Good.mapLegs_cv σ h.2.2⟩
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

/-- A renaming of the legs keeps a forest good. -/
theorem CForest.Good.mapLegs_cv (σ : ℕ → ℕ) : ∀ {cs : CForest}, cs.Good → (cs.mapLegs σ).Good
  | .nil, _ => trivial
  | .cons _ _, h => ⟨CTree.Good.mapLegs_cv σ h.1, CForest.Good.mapLegs_cv σ h.2⟩
end

/-- Two vertex trees at different places of a record have no common key. -/
theorem keys_vert_disjoint {r : Record} (hk : (r.rtrees.flatMap RTree.keys).Nodup) {i j : ℕ}
    (hi : i < r.vertexTrees.length) (hj : j < r.vertexTrees.length) (hij : i ≠ j) {κ : ℕ}
    (h₁ : κ ∈ r.vertexTrees[i].2.keys) (h₂ : κ ∈ r.vertexTrees[j].2.keys) : False := by
  have hp := (List.nodup_flatMap.mp hk).2
  unfold Record.rtrees at hp
  have hv := List.pairwise_map.mp (List.pairwise_append.mp hp).1
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp hv i j hi hj h) h₁ h₂
  · exact List.disjoint_left.mp (List.pairwise_iff_getElem.mp hv j i hj hi h) h₂ h₁

/-- A vertex tree and a stretch tree of a record have no common key. -/
theorem keys_vert_str_disjoint {r : Record} (hk : (r.rtrees.flatMap RTree.keys).Nodup) {i : ℕ}
    (hi : i < r.vertexTrees.length) {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) {f : Bool × RTree}
    (hf : f ∈ s.2) {κ : ℕ} (h₁ : κ ∈ r.vertexTrees[i].2.keys) (h₂ : κ ∈ f.2.keys) : False := by
  have hp := (List.nodup_flatMap.mp hk).2
  unfold Record.rtrees at hp
  have hx := (List.pairwise_append.mp hp).2.2 _ (List.mem_map_of_mem (List.getElem_mem hi)) f.2
    (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hf⟩)
  exact List.disjoint_left.mp hx h₁ h₂

/-- The naming that reads the legs renamed by `σ` at the keys of `t`, and the old names elsewhere. -/
def Naming.compOn (t : RTree) (σ : ℕ → ℕ) (nm : Naming) : Naming :=
  fun κ => if κ ∈ t.keys then Naming.comp σ nm κ else nm κ

theorem toCTree_compOn (ws : WordProgram) (t : RTree) (σ : ℕ → ℕ) (nm : Naming) :
    t.toCTree ws (Naming.compOn t σ nm) = (t.toCTree ws nm).mapLegs σ := by
  rw [RTree.toCTree_congr ws (Naming.comp σ nm) (Naming.compOn t σ nm) t fun κ hκ => by
    simp only [Naming.compOn, ite_eq_left hκ], RTree.toCTree_comp]

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree}

/-- **The data of the chains of the cleared tree, its marks in its tree**: read by the record of the canonical state
before the re-rooting, the record chains spell the state chains not over the marks with one naming (the legs `Ax`
renamed to `Bx` at the keys of the tree of the vertex, the old names elsewhere), the gaps carry the strings of the
cups `cu₁ ++ M' ++ cu₂`, and the chains cut at their cups spell the contour of the tree with its marks dropped,
renamed. -/
theorem chain_data_hub {X₀ : OState Dt} (P : HubClear Kt letters decs PM (X₀.reroot (rootAt x)) x ds T blk gs rest)
    (hinv : StateInv Kt letters decs PM X₀) {ds₀ : List Dt} (hp : X₀.pieces = [.face ds₀]) (hsup : Supply X₀.ltr)
    {cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)} {Ax Bx Bn : List ℕ} (hH : HubDropAt P cu₁ M M' cu₂ Ax Bx Bn)
    {K : RecordKit} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (X₀.canon Kt)) (hI : StageInv K letters r)
    {u : VRec Dt} (hu : u ∈ (X₀.canon Kt).verts) (hxu : x ∈ u.root :: u.ds) :
    ∃ (g : Naming) (chR : List RTree) (gpR : List (Option ℕ)) (ws : WordProgram)
      (ms : List (List Decision.Even.Open.Item)),
      r.clearData (e x).val = some ((e u.root).val, chR, gpR, ws) ∧
      (∀ κ, κ < r.freshKey → g κ = nm κ ∨ ∀ s i, g κ s i = renameLegs Ax Bx (nm κ s i)) ∧
      (∀ (j : ℕ) (hj : j < r.vertexTrees.length), j ≠ r.hubIndex (e x).val →
        ∀ κ ∈ r.vertexTrees[j].2.keys, g κ = nm κ) ∧
      (∀ s ∈ r.stretches, ∀ f ∈ s.2, ∀ κ ∈ f.2.keys, g κ = nm κ) ∧
      List.Forall₂ (fun (rc : RTree) (c : CTree) => rc.NodesBelow ws.length ∧ rc.ReadoutsFit ws ∧
        CTree.Agrees Kt ((X₀.canon Kt).C.shore x) c (rc.toCTree ws g) ∧ CTree.Merged (rc.toCTree ws g) c.clean)
        chR ((gs ++ rest).filter fun c => !c.isMarkChain) ∧
      List.Forall₂ (fun (o : Option ℕ) (y : Word × List ℕ × List ℕ) => gapWord ws o = y.1 ∧
        y.2.1.length = y.1.length ∧ y.2.2.length = y.1.length) gpR (cu₁ ++ M' ++ cu₂) ∧
      ChainSplit [] [] ((gs ++ rest).filter fun c => !c.isMarkChain) (cu₁ ++ M' ++ cu₂) ms ∧
      ms.flatten = T.dropMarks.items.map (Sum.map (renameLegs Ax Bx) id) := by
  set σ := renameLegs Ax Bx with hσ
  obtain ⟨A, B, v₀, hA, -, hv, hx₀⟩ := reroot_hub hinv P.mem
  have hv₀m : v₀ ∈ X₀.verts := by rw [hA]; exact List.mem_append_right _ List.mem_cons_self
  have huS : UInv Kt letters decs PM (X₀.canon Kt) := uinv_canon_of_stateInv hinv hsup hp
  have hSv : (X₀.canon Kt).verts = X₀.verts.map VRec.canonTree := by
    show (X₀.verts.map _).map _ = _
    rw [List.map_map]
    rfl
  have hum : VRec.canonTree v₀ ∈ (X₀.canon Kt).verts := by
    rw [hSv]; exact List.mem_map_of_mem hv₀m
  have huv : u = VRec.canonTree v₀ := vert_unique huS hu hum hxu hx₀
  subst huv
  set U := v₀.tree.stripMarks.gclean with hU
  have hxb : X₀.black x = true := P.black_x
  have hrb : X₀.black v₀.root = true := hinv.root_black hv₀m
  -- the record tree of the vertex
  obtain ⟨-, ⟨hL, -, -, -, hN, ⟨vs, hvp, hvF⟩, -, -⟩, -⟩ := hD
  obtain ⟨i, hi', hvi⟩ := List.getElem_of_mem (hvp.mem_iff.mpr hu)
  have hidx := hub_index hL huS (fun v w hvw => hvw.1) hvp hvF hu hxu hi' hvi
  have hi : r.hubIndex (e x).val < r.vertexTrees.length := by rw [hidx, ← hvF.length_eq]; exact hi'
  have hF := (List.forall₂_iff_get.mp hvF).2 _ hi' (hidx ▸ hi)
  simp only [List.get_eq_getElem, hvi] at hF
  obtain ⟨hρ, hM⟩ := hF
  have hρ' : (e v₀.root).val = (r.vertexTrees[r.hubIndex (e x).val]'hi).1 := by
    have : (r.vertexTrees[i]'(hidx ▸ hi)) = r.vertexTrees[r.hubIndex (e x).val]'hi := by simp only [hidx]
    rw [← this]; exact hρ
  have hM' : CTree.Merged ((r.vertexTrees[r.hubIndex (e x).val]'hi).2.toCTree r.program nm) U.clean := by
    have : (r.vertexTrees[i]'(hidx ▸ hi)) = r.vertexTrees[r.hubIndex (e x).val]'hi := by simp only [hidx]
    rw [← this]; exact hM.2
  clear hM hρ hvi
  set t := (r.vertexTrees[r.hubIndex (e x).val]'hi).2 with ht
  have htm : t ∈ r.trees := List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
  have hkb : ∀ κ ∈ t.keys, κ < r.freshKey := fun κ hκ => keys_lt_freshKey htm hκ
  have hMσ : CTree.Merged (t.toCTree r.program (Naming.compOn t σ nm)) (U.mapLegs σ).clean := by
    rw [toCTree_compOn, CTree.clean_mapLegs]; exact CTree.Merged.mapLegs σ hM'
  have hkN : r.graph.cname (e x).val = X₀.cname x := (hN x hxb).symm
  have hρN : r.graph.cname (e v₀.root).val = X₀.cname v₀.root := (hN v₀.root hrb).symm
  have hkn : (r.rtrees.flatMap RTree.keys).Nodup := hI.keysNodup
  -- the naming facts, from any naming that is `compOn` below the bound
  have hnames : ∀ g : Naming, (∀ κ, κ < r.freshKey → g κ = Naming.compOn t σ nm κ) →
      (∀ κ, κ < r.freshKey → g κ = nm κ ∨ ∀ s i, g κ s i = σ (nm κ s i)) ∧
      (∀ (j : ℕ) (hj : j < r.vertexTrees.length), j ≠ r.hubIndex (e x).val →
        ∀ κ ∈ r.vertexTrees[j].2.keys, g κ = nm κ) ∧
      (∀ s ∈ r.stretches, ∀ f ∈ s.2, ∀ κ ∈ f.2.keys, g κ = nm κ) := by
    intro g hg
    refine ⟨fun κ hκ => ?_, fun j hj hji κ hκ => ?_, fun s hs f hf κ hκ => ?_⟩
    · rw [hg κ hκ]
      unfold Naming.compOn
      by_cases hk : κ ∈ t.keys
      · exact .inr fun s i => by rw [ite_eq_left hk]; rfl
      · exact .inl (ite_eq_right hk)
    · rw [hg κ (keys_lt_freshKey (vertexTree_mem_trees hj) hκ)]
      unfold Naming.compOn
      exact ite_eq_right fun hk => keys_vert_disjoint hkn hi hj (Ne.symm hji) hk hκ
    · rw [hg κ (keys_lt_freshKey (stretchTree_mem_trees hs hf) hκ)]
      unfold Naming.compOn
      exact ite_eq_right fun hk => keys_vert_str_disjoint hkn hi hs hf hk hκ
  by_cases hxd : x ∈ v₀.ds
  · -- the vertex re-rooted at `x`
    have hrt : rootAt x v₀ = x := by unfold rootAt; rw [ite_eq_left hxd]
    rw [hrt, v₀.reroot_of_mem X₀.cname x hxd] at hv
    simp only [VRec.mk.injEq] at hv
    obtain ⟨-, -, hT⟩ := hv
    have hρx : v₀.root ≠ x := fun h => (List.nodup_cons.mp (hinv.vert_nodup hv₀m)).1 (h ▸ hxd)
    have kin : X₀.cname x ∈ v₀.tree.leaves := by
      rw [CTree.mem_leaves_iff_cv, hinv.items v₀ hv₀m]
      have hc : X₀.cornerItems x = [Sum.inr (X₀.cname x)] := by unfold OState.cornerItems; rw [ite_eq_left hxb]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨x, hxd, rfl⟩, by rw [hc]; exact List.mem_singleton_self _⟩
    have hk₁ := (hinv.cname_mark x hxb).1
    have hk₂ := (hinv.cname_mark x hxb).2
    have hρ₁ := (hinv.cname_mark _ hrb).1
    have hρ₂ := (hinv.cname_mark _ hrb).2
    have kinS : X₀.cname x ∈ v₀.tree.stripMarks.leaves := by
      unfold CTree.stripMarks
      rw [CTree.mem_leaves_substAt_nil hk₂, CTree.mem_leaves_substAt_nil hk₁]; exact kin
    have kinU : X₀.cname x ∈ U.leaves := by rw [hU, CTree.leaves_gclean]; exact kinS
    have hleaf : (CTree.leaf (X₀.cname v₀.root)).stripMarks = .leaf (X₀.cname v₀.root) :=
      CTree.stripMarks_of_not (by simp [CTree.leaves, Ne.symm hρ₁]) (by simp [CTree.leaves, Ne.symm hρ₂])
    have hdrop : U.rerootIn (X₀.cname x) (.leaf (X₀.cname v₀.root)) = T.dropMarks := by
      rw [← P.T_canon, ← hT, CTree.stripMarks_rerootIn_cv hk₁ hk₂, hleaf,
        (CTree.gclean_rerootIn _ _ _ kinS rfl).1]
      rfl
    have hpT : Pushes [] ((U.mapLegs σ).rerootIn (X₀.cname x) (.leaf (X₀.cname v₀.root)))
        ((gs ++ rest).filter fun c => !c.isMarkChain) (cu₁ ++ M' ++ cu₂) := by
      have := CTree.mapLegs_rerootIn σ (X₀.cname x) U (.leaf (X₀.cname v₀.root))
      rw [hdrop] at this
      rw [← show (CTree.leaf (X₀.cname v₀.root)).mapLegs σ = .leaf (X₀.cname v₀.root) from rfl, ← this]
      exact hH.push
    have hGU : U.Good := CTree.good_of _ letters _ (huS.tree_ok _ hu).1
      (CTree.noNil_of (CTree.hasGhost_gclean _) (CTree.isGhost_of_mem_leaves kinU))
    have hkt : X₀.cname x ∈ t.cornerNames := by
      have h₁ := hM'.leaves_eq
      rw [RTree.leaves_toCTree, CTree.leaves_clean] at h₁
      rw [h₁]; exact kinU
    have hne : (e v₀.root).val ≠ (e x).val := fun h => hρx (e.injective (Fin.val_injective h))
    have hre : rerootAt r.graph r.freshKey (e x).val (e v₀.root).val t =
        t.rerootIn r.freshKey (X₀.cname x) (.corner (X₀.cname v₀.root)) := by
      unfold rerootAt
      rw [ite_eq_left ⟨hne, by rw [hkN]; exact hkt⟩, hkN, hρN]
    set t₁ := t.rerootIn r.freshKey (X₀.cname x) (.corner (X₀.cname v₀.root)) with ht₁
    have hdata : r.clearData (e x).val = some ((e v₀.root).val,
        (t₁.bare none (r.program, r.freshKey + r.freshKey)).1, t₁.bareGaps none (r.program, r.freshKey + r.freshKey),
        (t₁.bare none (r.program, r.freshKey + r.freshKey)).2.1) := by
      unfold Record.clearData
      rw [dite_eq_left hi]
      simp only [← ht, ← hρ', hre]
    obtain ⟨g, hg, hch, hgaps, ms, hsplit, hms⟩ := chain_data_reroot Kt ((X₀.canon Kt).C.shore x) hI.backward
      (hI.treesBelow t htm) (hI.fit t htm) hkb hMσ (CTree.Good.mapLegs_cv σ hGU) hkt hpT
    obtain ⟨n₁, n₂, n₃⟩ := hnames g hg
    refine ⟨g, _, _, _, ms, hdata, n₁, n₂, n₃, hch, hgaps, hsplit, ?_⟩
    rw [hms, ← show (CTree.leaf (X₀.cname v₀.root)).mapLegs σ = .leaf (X₀.cname v₀.root) from rfl,
      ← CTree.mapLegs_rerootIn, hdrop, CTree.items_mapLegs]
  · -- the vertex rooted at `x`
    have hxr : x = v₀.root := by
      rcases List.mem_cons.mp hx₀ with h | h
      · exact h
      · exact absurd h hxd
    have hrt : rootAt x v₀ = v₀.root := by unfold rootAt; rw [ite_eq_right hxd]
    rw [hrt, v₀.reroot_of_not_mem X₀.cname _ (List.nodup_cons.mp (hinv.vert_nodup hv₀m)).1] at hv
    have hT : v₀.tree = T := by rw [hv]
    have hdrop : U = T.dropMarks := by rw [hU, hT, P.T_canon]
    have hGU : U.Good := CTree.good_of _ letters _ (huS.tree_ok _ hu).1
      (CTree.noNil_of (CTree.hasGhost_gclean _) (by rw [hdrop]; exact P.pair.dropMarks_not_ghost))
    have hpT : Pushes [] (U.mapLegs σ) ((gs ++ rest).filter fun c => !c.isMarkChain) (cu₁ ++ M' ++ cu₂) := by
      rw [hdrop]; exact hH.push
    have hre : rerootAt r.graph r.freshKey (e x).val (e v₀.root).val t = t := by
      unfold rerootAt
      rw [ite_eq_right fun h => h.1 (by rw [hxr])]
    have hdata : r.clearData (e x).val = some ((e v₀.root).val,
        (t.bare none (r.program, r.freshKey + r.freshKey)).1, t.bareGaps none (r.program, r.freshKey + r.freshKey),
        (t.bare none (r.program, r.freshKey + r.freshKey)).2.1) := by
      unfold Record.clearData
      rw [dite_eq_left hi]
      simp only [← ht, ← hρ', hre]
    obtain ⟨g, hg, hch, hgaps, ms, hsplit, hms⟩ := chain_data_root Kt ((X₀.canon Kt).C.shore x) hI.backward
      (hI.treesBelow t htm) (hI.fit t htm) hkb hMσ (CTree.Good.mapLegs_cv σ hGU) hpT
    obtain ⟨n₁, n₂, n₃⟩ := hnames g hg
    refine ⟨g, _, _, _, ms, hdata, n₁, n₂, n₃, hch, hgaps, hsplit, ?_⟩
    rw [hms, hdrop, CTree.items_mapLegs]

end HubClear

end SymPlGH.Paper.Section14Record
