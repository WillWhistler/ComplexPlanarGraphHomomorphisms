module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeContent
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeContent
public import SymPlGH.Paper.Section14RecordNormRecLive

/-!
# The unshaded bigon on records: the dead root after the merge (Theorem 14.10)

When the tree of the vertex of `d` without the chain of the deleted `P` has no leaf below the root crossing `ρ` of the
visit, the vertex has no corner after the corner beyond the stem, and that corner reads the second sides of the stack
of `P` and then the far side of `ρ`. So in the entry of the dart of `P`, after the items of the stretch and the far
side of `P`, the reading continues with the far side of `ρ` (`mgV_head_of_dead`).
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

mutual
/-- A tree with no leaf and a leaf below every crossing has an empty contour. -/
theorem RTree.items_nil_of_dead (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, t.StubFree → t.leaves = 0 → (t.toCTree ws nm).items = []
  | .equality cs, h, hl => by
    simp only [RTree.toCTree, CTree.items]
    exact RForest.items_nil_of_dead ws nm cs h hl
  | .crossing _ _ _ c, h, hl => by
    simp only [RTree.leaves] at hl
    exact absurd h.1 (by omega)
  | .readout _ _ _ _, _, hl => by simp [RTree.leaves] at hl
  | .corner _, _, hl => by simp [RTree.leaves] at hl

/-- A forest with no leaf and a leaf below every crossing has an empty contour. -/
theorem RForest.items_nil_of_dead (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, cs.StubFree → cs.leaves = 0 → (cs.toCForest ws nm).items = []
  | .nil, _, _ => rfl
  | .cons t rest, h, hl => by
    simp only [RForest.leaves] at hl
    simp only [RForest.toCForest, CForest.items]
    rw [RTree.items_nil_of_dead ws nm t h.1 (by omega), RForest.items_nil_of_dead ws nm rest h.2 (by omega)]
    rfl
end

theorem RForest.collapseR_leaves' (rest : RForest) : rest.collapseR.leaves = rest.leaves := by
  match rest with
  | .nil => rfl
  | .cons t .nil => simp [RForest.collapseR, RForest.leaves]
  | .cons t (.cons u rest) => rfl

/-- Splitting a list at a marker that occurs in neither prefix. -/
theorem append_cons_cancel {α : Type} {y : α} : ∀ {l₁ l₂ m₁ m₂ : List α}, l₁ ++ y :: l₂ = m₁ ++ y :: m₂ →
    y ∉ l₁ → y ∉ m₁ → l₂ = m₂
  | [], l₂, [], m₂, h, _, _ => by simpa using h
  | [], l₂, z :: m₁, m₂, h, _, hm => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hm
  | z :: l₁, l₂, [], m₂, h, hl, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hl
  | z :: l₁, l₂, z' :: m₁, m₂, h, hl, hm => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact append_cons_cancel h.2 (fun h' => hl (List.mem_cons_of_mem _ h')) (fun h' => hm (List.mem_cons_of_mem _ h'))

section Dead

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)

include hD hu hS in
/-- **After a dead root, the far side of the root crossing follows the far side of `P`.** Let the record of the
vertex of `d` have the darts `L⁻¹ d`, the corner of the deleted `P` at `L⁻¹ L⁻¹ d`, the corner beyond it and then a
black corner or nothing, and no ghost; let the visit have reached it with the root crossing `x`, and let the tree
without the chain of `P` have no leaf. Then the part `V` of the reading beyond starts with the far side of `x`. -/
theorem mgV_head_of_dead (d : Dt) (vis : Bool) (x : ℕ × ℕ × Bool) (hρ : r.mgRoot (e d).val vis = some x)
    (hkb : st.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true)
    {v : VRec Dt} (hv : v ∈ st.verts) (hvr : v.root = d) {dsX : List Dt}
    (hvds : v.ds = st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: st.S.left⁻¹ (st.S.left⁻¹ (st.S.left⁻¹ d)) :: dsX)
    (hvg : v.tree.hasGhost = false) (hwd : st.black (st.S.left⁻¹ d) = false)
    (hbw : st.black (st.S.left⁻¹ (st.S.left⁻¹ (st.S.left⁻¹ d))) = false)
    (hdsX : ∀ y, dsX.head? = some y → st.black y = true)
    {W : Word} {a b : List ℕ} (hshape : MergeShape r nm (e d).val (r.mgRoot (e d).val vis) W a b)
    (hroot : MergeRootOK r.program nm (some x) W a b)
    (hdead : ∀ w ∈ r.vertexTrees, w.1 = (e d).val → (w.2.dropAt true (r.mgKzN (e d).val)).leaves = 0) :
    (r.mgV (e d).val vis).head? = some ⟨x.1, some true, x.2.1⟩ := by
  set i := (e d).val with hi
  set kz := st.S.left⁻¹ (st.S.left⁻¹ d) with hkzdef
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hkz : r.graph.mgKz i = (e kz).val := by
    show r.graph.Linv (r.graph.Linv (e d).val) = _
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]
  have hcn : r.mgKzN i = st.cname kz := by
    show r.graph.cornerNames.getD (r.graph.mgKz i) 0 = _
    rw [hkz, ← hD.2.1.2.2.2.2.1 kz hkb]
  have hnd := hS.facesNodup.1
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  -- the tree of the vertex of `d`
  obtain ⟨w₀, hf₀⟩ : ∃ w₀, r.vertexTrees.find? (fun v => decide (v.1 = i)) = some w₀ := by
    obtain ⟨vs, hp, hf⟩ := hD.2.1.2.2.2.2.2.1
    obtain ⟨w, hw, h, -⟩ := forall₂_right_of_mem_mg hf (hp.symm.subset hv)
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨w, hw, by simp [← h, hvr, hi]⟩)
  have hw₀ : w₀ ∈ r.vertexTrees := List.mem_of_find?_eq_some hf₀
  have hw₀1 : w₀.1 = i := by simpa using List.find?_some hf₀
  have hTX : r.mgTreeX i = w₀.2 := by unfold Record.mgTreeX; rw [hf₀]; rfl
  obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w₀ hw₀ hw₀1
  rw [hρ] at hw2
  have hw₀r : w₀.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw₀)
  -- the record of the state matching it is the record of `d`
  obtain ⟨vs, hvp, hvf⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨u, hu₀, hue, hM⟩ := forall₂_mem_right_ex hvf hw₀
  have huv : u = v := by
    have hroots := roots_nodup_mg _ hu.records.vertNodup
    refine List.inj_on_of_nodup_map hroots (hvp.subset hu₀) hv ?_
    apply e.injective; apply Fin.ext; rw [hue, hw₀1, hi, hvr]
  subst huv
  -- the tree has a leaf, hence a leaf below every crossing
  have hArl : Ar.leaves = 1 := by
    rcases RTree.chainTo_shape hAr with rfl | ⟨κ, p, inv, rfl⟩ <;> rfl
  have hpos : 0 < w₀.2.leaves := by
    rw [hw2]
    rcases hbody with rfl | rfl
    · simp only [wrapRoot, RTree.leaves, RForest.leaves]; omega
    · simp only [wrapRoot, RTree.leaves]; omega
  have hlive : CTree.live u.tree = true := by
    rw [← CTree.live_clean_norm, ← hM.2.live_eq, RTree.live_toCTree]
    simpa using Nat.ne_of_gt hpos
  have hsf : w₀.2.StubFree :=
    RTree.stubFree_of_merged hM.2 (CTree.allLive_clean _ (CTree.allLive_of_noGhost _ hlive hvg))
  rw [hw2] at hsf
  -- the body without the chain has no leaf: its contour is that of the chain
  have hdead' := hdead w₀ hw₀ hw₀1
  rw [hw2] at hdead'
  have hbody_items : (body.toCTree r.program nm).items = (Ar.toCTree r.program nm).items := by
    rcases hbody with rfl | rfl
    · have hrl : rest.leaves = 0 := by
        have : ((RTree.equality (.cons Ar rest)).dropEq (r.mgKzN i)).leaves = 0 := hdead'
        simp only [RTree.dropEq, hAr, if_true, RForest.collapseR_leaves'] at this
        exact this
      have hrsf : rest.StubFree := hsf.2.2
      simp only [RTree.toCTree, RForest.toCForest, CTree.items, CForest.items]
      rw [RForest.items_nil_of_dead _ _ rest hrsf hrl, List.append_nil]
    · rfl
  -- the contour of the record tree and of the state record
  obtain ⟨hW, ha, hb, hne⟩ := hroot
  have hWne : W ≠ [] := by
    intro hW0
    apply hne
    refine ⟨hW0, ?_, ?_⟩
    · rw [← ha, hW0]; rfl
    · rw [← hb, hW0]; rfl
  have hrec : (w₀.2.toCTree r.program nm).items =
      a.map Sum.inl ++ ((Ar.toCTree r.program nm).items ++ b.map Sum.inl) := by
    rw [hw2]
    simp only [wrapRoot, RTree.toCTree, CTree.items]
    rw [hbody_items, hW, ha, hb]
  have hsta : u.tree.items = st.seg (st.S.left⁻¹ d) ++ (Sum.inr (st.cname kz) ::
      (st.seg (st.S.left⁻¹ kz) ++ (dsX.map st.cornerItems).flatten)) := by
    rw [hu.items u (hvp.subset hu₀), hvds]
    simp only [List.map_cons, List.flatten_cons, OState.cornerItems, hwd, hkb, hbw]
    simp
  have hEq := hM.1.1
  rw [hsta, hrec] at hEq
  have hsegl : Sum.inr (st.cname kz) ∉ st.seg (st.S.left⁻¹ d) := fun h => by
    obtain ⟨n, hn⟩ := hu.seg_legs _ hwd _ h
    cases hn
  -- the corner beyond reads what follows the corner leaf of `P` in the contour
  have hbey : ∀ F : List ℕ, st.seg (st.S.left⁻¹ kz) ++ (dsX.map st.cornerItems).flatten = (F ++ b).map Sum.inl →
      itemLegs (st.seg (st.S.left⁻¹ kz)) = F ++ b := by
    intro F h
    have hR : (dsX.map st.cornerItems).flatten = [] := by
      cases dsX with
      | nil => rfl
      | cons y ys =>
        exfalso
        have hy := hdsX y rfl
        have hm : Sum.inr (st.cname y) ∈ (F ++ b).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) := by
          rw [← h]
          refine List.mem_append_right _ (List.mem_flatten.mpr ⟨st.cornerItems y, List.mem_map_of_mem List.mem_cons_self, ?_⟩)
          simp [OState.cornerItems, hy]
        simp at hm
    rw [hR, List.append_nil] at h
    rw [h, itemLegs_map_inl]
  -- the entry of the dart of `P`
  obtain ⟨fB, hfB, hkfB, dsB, RB, rdB, hmB, hcB⟩ := spot_faceMatch hD hu (black_dart_white hkb)
  obtain ⟨hBnd, hBlt, hBlen⟩ := face_facts hS hfB
  have hFB : r.mgFB i = fB :=
    (faces_findIdx_getD (([], [], 0) : List ℕ × List (List RItem) × ℕ) r.faces hnd fB hfB _ (hkz ▸ hkfB)).2
  have hent := faceMatch_entry e hmB hcB hBnd hBlt hBlen hkfB
  have hLent : readingLegs r.program nm (faceItems fB (e kz).val) =
      st.deco.fringeLegs (st.S.right kz) ++ itemLegs (st.seg (st.S.left⁻¹ kz)) := by
    have h := congrArg itemLegs hent
    rw [itemLegs_map_inl, itemLegs_entry] at h
    rw [← h]
    show st.deco.fringeLegs (st.S.right kz) ++ itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ kz))) = _
    rw [spot_right_facePerm_inv]
  obtain ⟨t, ht⟩ := stretch_prefix hS hfB hkfB
  have hfit : ∀ g ∈ r.stretchOf (e (st.S.right kz)).val, g.2.ReadoutsFit r.program := fun g hg =>
    hS.fit _ (stretchOf_trees _ g hg)
  have hRs : readingLegs r.program nm (r.stretchItems (r.graph.R (e kz).val)) = st.deco.fringeLegs (st.S.right kz) := by
    rw [spot_R hD]
    show readingLegs r.program nm (intervalItems (r.stretchOf (e (st.S.right kz)).val)) = _
    rw [readingLegs_intervalItems r.program nm _ hfit]
    exact (fringeLegs_of_matches r.program nm (hD.2.1.2.2.2.2.2.2.1 (st.S.right kz))).symm
  have hLt : readingLegs r.program nm t = itemLegs (st.seg (st.S.left⁻¹ kz)) := by
    rw [← ht] at hLent
    unfold readingLegs at hLent hRs ⊢
    rw [List.flatMap_append, hRs] at hLent
    exact List.append_cancel_left hLent
  have hdrop : (r.mgEntry i).drop (r.mgN₀ i) = t := by
    show ((r.mgFB i).2.1.getD ((r.mgFB i).1.idxOf (r.graph.mgKz i)) []).drop
      (r.stretchItems (r.graph.R (r.graph.mgKz i))).length = t
    rw [hFB, hkz]
    show (faceItems fB (e kz).val).drop _ = t
    rw [← ht]; exact List.drop_left
  have htT : ∀ it ∈ t, it ∈ r.treeItems := fun it h =>
    hS.itemsOfTrees it (mem_allItems hfB hkfB hBnd hBlen (by rw [← ht]; exact List.mem_append_right _ h))
  -- the far side of the root crossing
  set g : RItem := ⟨x.1, some true, x.2.1⟩ with hg
  have hgT : g ∈ r.treeItems := by
    refine List.mem_flatMap.mpr ⟨w₀.2, hw₀r, ?_⟩
    rw [hw2]
    simp [wrapRoot, RTree.ritems, hg]
  obtain ⟨m, hm⟩ : ∃ m, W.length = m + 1 := ⟨W.length - 1, by
    have := List.length_pos_of_ne_nil hWne; omega⟩
  have hbhd : b = nm g.key g.sideCode 0 :: names nm x.1 farSide 1 m := by
    rw [← hb, hm]
    simp [names, List.range_succ_eq_map, hg, RItem.sideCode, Function.comp_def, Nat.add_comm]
  have hV : ∀ (t' : List RItem), (∀ it ∈ t', it ∈ r.treeItems) → readingLegs r.program nm t' = b →
      t'.head? = some g := by
    intro t' ht' hl
    rw [hbhd] at hl
    obtain ⟨l', rfl⟩ := head_of_legs r.program nm hTnd hTL (fun it h => (hTw it h).2) ht' hgT hl
    rfl
  rcases RTree.chainTo_shape hAr with hArE | ⟨κ, p, inv, hArE⟩
  · -- the deleted `P` is bare
    have hPK : r.mgPKey i vis = none := by
      unfold Record.mgPKey
      rw [hTX, hw2, hρ, pKey_wrapRoot]
      exact (bodyChainKey_chain hbody).2 hArE
    have hHas : r.mgHasP i vis = false := by unfold Record.mgHasP; rw [hPK]; rfl
    rw [hArE, hcn] at hEq
    simp only [RTree.toCTree, CTree.items, List.cons_append, List.nil_append] at hEq
    have h₁ := append_cons_cancel hEq hsegl (by simp)
    have hL₁ := hbey [] (by rw [h₁]; simp)
    have hlt : readingLegs r.program nm t = b := by rw [hLt, hL₁, List.nil_append]
    unfold Record.mgV
    rw [hHas, hdrop]
    simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]
    obtain ⟨l', rfl⟩ : ∃ l', t = g :: l' := by
      have := hV t htT hlt
      cases t with
      | nil => simp at this
      | cons y l' => simp at this; exact ⟨l', by rw [this]⟩
    rfl
  · -- the deleted `P` has its crossing
    have hPK : r.mgPKey i vis = some κ := by
      unfold Record.mgPKey
      rw [hTX, hw2, hρ, pKey_wrapRoot]
      exact (bodyChainKey_chain hbody).1 κ p inv hArE
    have hHas : r.mgHasP i vis = true := by unfold Record.mgHasP; rw [hPK]; rfl
    rw [hArE, hcn] at hEq
    simp only [RTree.toCTree, CTree.items, List.cons_append, List.nil_append, List.append_assoc] at hEq
    have h₁ := append_cons_cancel (l₁ := st.seg (st.S.left⁻¹ d))
      (m₁ := a.map Sum.inl ++ (names nm κ nearSide 0 (crossWord r.program p inv).length).map Sum.inl)
      (by simpa only [List.append_assoc] using hEq) hsegl (by simp)
    have hL₁ := hbey (names nm κ farSide 0 (crossWord r.program p inv).length)
      (by rw [h₁]; simp)
    have hlt : readingLegs r.program nm t = names nm κ farSide 0 (crossWord r.program p inv).length ++ b := by
      rw [hLt, hL₁]
    -- the far side of `P` first
    set f : RItem := ⟨κ, some true, p⟩ with hf
    have hfT : f ∈ r.treeItems := by
      refine List.mem_flatMap.mpr ⟨w₀.2, hw₀r, ?_⟩
      rw [hw2]
      rcases hbody with rfl | rfl <;> simp [wrapRoot, RTree.ritems, RForest.ritems, hArE, hf]
    have hpw : r.program.word p ≠ [] := (hTw f hfT).2
    have hfl : f.legs r.program nm = names nm κ farSide 0 (crossWord r.program p inv).length := by
      show names nm κ farSide 0 (r.program.word p).length = _
      rw [length_crossWord]
    obtain ⟨m', hm'⟩ : ∃ m', (crossWord r.program p inv).length = m' + 1 :=
      ⟨(crossWord r.program p inv).length - 1, by
        rw [length_crossWord]; have := List.length_pos_of_ne_nil hpw; omega⟩
    have hfhd : readingLegs r.program nm t = nm f.key f.sideCode 0 ::
        (names nm κ farSide 1 m' ++ b) := by
      rw [hlt, hm']
      simp [names, List.range_succ_eq_map, hf, RItem.sideCode, Function.comp_def, Nat.add_comm]
    obtain ⟨t', rfl⟩ := head_of_legs r.program nm hTnd hTL (fun it h => (hTw it h).2) htT hfT hfhd
    have hlt' : readingLegs r.program nm t' = b := by
      have : f.legs r.program nm ++ readingLegs r.program nm t' =
          names nm κ farSide 0 (crossWord r.program p inv).length ++ b := by
        simpa [readingLegs] using hlt
      rw [hfl] at this
      exact List.append_cancel_left this
    unfold Record.mgV
    rw [hHas, hdrop]
    simp only [↓reduceIte, List.drop_one, List.tail_cons]
    obtain ⟨l', rfl⟩ : ∃ l', t' = g :: l' := by
      have := hV t' (fun it h => htT it (List.mem_cons_of_mem _ h)) hlt'
      cases t' with
      | nil => simp at this
      | cons y l' => simp at this; exact ⟨l', by rw [this]⟩
    rfl

end Dead

end SymPlGH.Paper.Section14Record
