module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubRoot

/-!
# The corners of the vertex cleared with its marks (proof of Theorem 14.10, `Clearing`)

The chains not over the marks spell the contour of the chains with the marks and the legs of the chains over the
marks dropped (`HubClear.chS_items`); cut at their leaves they give the new white corners of the vertex, filtered
(`HubClear.splitInr_hub`), and the canonical cleared state reads them (`HubClear.seg_hub_Z`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem keepFilter_congr_gl {a b : List ℕ} {l : List Decision.Even.Open.Item}
    (h : ∀ n, Sum.inl n ∈ l → (n ∈ a ↔ n ∈ b)) : keepFilter a l = keepFilter b l := by
  unfold keepFilter
  refine List.filter_congr fun i hi => ?_
  have hi' := (List.mem_filter.mp hi).1
  cases i with
  | inl n => simp only [ghostKeep, h n hi']
  | inr _ => rfl

theorem keepFilter_flatten (gl : List ℕ) : ∀ L : List (List Decision.Even.Open.Item),
    keepFilter gl L.flatten = (L.map (keepFilter gl)).flatten
  | [] => rfl
  | l :: L => by
    rw [List.flatten_cons, keepFilter_append, keepFilter_flatten gl L]
    rfl

theorem filter_flatMap_keep (gl : List ℕ) : ∀ L : List CTree,
    (∀ c ∈ L, c.isMarkChain = false → keepFilter gl c.items = c.items) →
    (∀ c ∈ L, c.isMarkChain = true → keepFilter gl c.items = []) →
    (L.filter fun c => !c.isMarkChain).flatMap CTree.items = keepFilter gl (L.flatMap CTree.items)
  | [], _, _ => rfl
  | c :: L, h₁, h₂ => by
    have ih := filter_flatMap_keep gl L (fun c hc => h₁ c (List.mem_cons_of_mem _ hc))
      (fun c hc => h₂ c (List.mem_cons_of_mem _ hc))
    rw [List.flatMap_cons, keepFilter_append, ← ih]
    cases hm : c.isMarkChain
    · rw [List.filter_cons_of_pos (by simp [hm]), List.flatMap_cons, h₁ c List.mem_cons_self hm]
    · rw [List.filter_cons_of_neg (by simp [hm]), h₂ c List.mem_cons_self hm, List.nil_append]

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)
include P

/-- The legs of the chains are legs of the tree or names of its cups. -/
theorem chain_legs_perm :
    ((gs ++ rest).flatMap CTree.legs).Perm (T.legs ++ cupNames (cupPairs (T.pushNF blk [] []).2)) := by
  have h := (VertCupsData.tree_cupsIn P.inv P.data.2.2.1).legs_perm
  have h' : (CTree.copy (CForest.ofList (T.pushNF blk [] []).1)).legs.Perm
      (T.legs ++ cupNames (cupPairs (T.pushNF blk [] []).2)) := by
    rw [CTree.legs_eq_items, CTree.legs_eq_items]; exact h
  simpa [CTree.legs, CForest.legs_ofList, P.parts] using h'

theorem chainLeg_not_ghostX {n : ℕ} (hn : n ∈ (gs ++ rest).flatMap CTree.legs) : n ∉ X.strip.ghostLegsAll := by
  intro hg
  rcases List.mem_append.mp (P.chain_legs_perm.mem_iff.mp hn) with h | h
  · exact P.ghost_not_T hg h
  · exact P.ghost_not_cups hg h

theorem ci_leg_chain {y : Dt} (hy : y ∈ ds) {n : ℕ} (h : Sum.inl n ∈ P.ci y) :
    n ∈ (gs ++ rest).flatMap CTree.legs := by
  have hm : Sum.inl n ∈ (ds.map P.ci).flatten := List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, h⟩
  rw [P.contour] at hm
  obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hm
  exact List.mem_flatMap.mpr ⟨c, hc, by rw [CTree.legs_eq_items]; exact List.mem_filterMap.mpr ⟨_, hi, rfl⟩⟩

/-- On the corners of the vertex, the canonical cleared state drops the legs of the chains over the marks. -/
theorem keepZ_ci {y : Dt} (hy : y ∈ ds) {l : List Decision.Even.Open.Item} (hl : ∀ i ∈ l, i ∈ P.ci y) :
    keepFilter ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostLegsAll l =
      keepFilter (ghostLegs (gs ++ rest)) l := by
  refine keepFilter_congr_gl fun n hn => ?_
  have hnx := P.chainLeg_not_ghostX (P.ci_leg_chain hy (hl _ hn))
  rw [P.ghostLegsAll_Z]
  rw [P.ghostLegsAll_X] at hnx
  simp only [List.mem_append] at hnx ⊢
  tauto

/-- A leg of a chain not over a mark is no leg of a chain over a mark. -/
theorem nonmark_leg {c : CTree} (hc : c ∈ gs ++ rest) (hm : c.isMarkChain = false) {n : ℕ} (hn : n ∈ c.legs) :
    n ∉ ghostLegs (gs ++ rest) := by
  intro hg
  have hp := List.filter_append_perm (fun c : CTree => !c.isMarkChain) (gs ++ rest)
  have hnd : (((gs ++ rest).filter fun c : CTree => !c.isMarkChain) ++
      ((gs ++ rest).filter fun c : CTree => !!c.isMarkChain)).flatMap CTree.legs |>.Nodup :=
    ((hp.flatMap_right CTree.legs).nodup_iff).mpr P.chainLegs_nodup
  rw [List.flatMap_append] at hnd
  simp only [Bool.not_not] at hnd
  exact List.disjoint_of_nodup_append hnd
    (List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hm]⟩, hn⟩) hg

/-- **The chains not over the marks spell the contour without the marks and the legs of the chains over them.** -/
theorem chS_items : ((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.items =
    keepFilter (ghostLegs (gs ++ rest)) ((gs ++ rest).flatMap CTree.items) := by
  refine filter_flatMap_keep _ _ (fun c hc hm => keepFilter_self fun i hi => ?_) (fun c hc hm => ?_)
  · cases i with
    | inl n =>
      refine ⟨by simp [notMark], ?_⟩
      have hn : n ∈ c.legs := by rw [CTree.legs_eq_items]; exact List.mem_filterMap.mpr ⟨_, hi, rfl⟩
      simpa [ghostKeep] using P.nonmark_leg hc hm hn
    | inr k =>
      refine ⟨?_, rfl⟩
      have hk : k ∈ c.leaves := (CTree.mem_leaves_iff_cv c k).mpr hi
      have hnm := noMarks_of_not_markChain hm
      have h₁ : k ≠ markOne := fun h => hnm.1 (h ▸ hk)
      have h₂ : k ≠ markTwo := fun h => hnm.2 (h ▸ hk)
      simp [notMark, h₁, h₂]
  · obtain ⟨s, m, rfl, hm'⟩ := P.chains_mark c hc hm
    unfold keepFilter
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    obtain ⟨hi₁, hi₂⟩ := List.mem_filter.mp hi
    rcases stackOn_leaf_items m s i hi₁ with rfl | ⟨n, rfl⟩
    · rcases hm' with rfl | rfl <;> simp [notMark] at hi₂
    · have hn : n ∈ ghostLegs (gs ++ rest) := by
        refine List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hc, hm⟩, ?_⟩
        rw [CTree.legs_eq_items]; exact List.mem_filterMap.mpr ⟨_, hi₁, rfl⟩
      simp [ghostKeep, hn]

/-- **The contour of the chains not over the marks cut at the leaves** is the list of the new white corners,
filtered. -/
theorem splitInr_hub : splitInr (((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.items) =
    (evens ds).map fun y => keepFilter (ghostLegs (gs ++ rest)) (P.ci y) := by
  rw [P.chS_items, ← P.contour, keepFilter_flatten, List.map_map]
  set gl := ghostLegs (gs ++ rest)
  set ci' : Dt → List Decision.Even.Open.Item := fun y => if y ∈ ds then keepFilter gl (P.ci y) else
    (if X.black y then [Sum.inr (X.cname y)] else []) with hci'
  have e₁ : ds.map (keepFilter gl ∘ P.ci) = ds.map ci' := List.map_congr_left fun y hy => by simp [hci', hy]
  have e₂ : ((evens ds).map fun y => keepFilter gl (P.ci y)) = (evens ds).map ci' :=
    List.map_congr_left fun y hy => by simp [hci', evens_sub ds y hy]
  rw [e₁, e₂]
  refine splitInr_corners X.black ci' (fun y hy => ⟨X.cname y, ?_⟩) (fun y hy i hi => ?_) ds
    (P.inv.alt_darts P.mem)
  · by_cases hyd : y ∈ ds
    · simp only [hci', hyd, ↓reduceIte, P.ci_black hy]
      refine keepFilter_self fun i hi => ?_
      rw [List.mem_singleton] at hi
      subst hi
      have hc := P.inv.cname_mark y hy
      refine ⟨?_, rfl⟩
      simp only [notMark, ne_eq, Sum.inr.injEq, decide_not, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨hc.1, hc.2⟩
    · simp [hci', hyd, hy]
  · by_cases hyd : y ∈ ds
    · simp only [hci', hyd, ↓reduceIte] at hi
      unfold keepFilter at hi
      obtain ⟨hi₁, -⟩ := List.mem_filter.mp hi
      obtain ⟨hi₁, hi₂⟩ := List.mem_filter.mp hi₁
      rcases P.ci_items hyd hy i hi₁ with h | rfl | rfl
      · exact h
      · simp [notMark] at hi₂
      · simp [notMark] at hi₂
    · simp [hci', hyd, hy] at hi

theorem canonZ_seg_hub (u : Dt) : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).seg u =
    keepFilter ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostLegsAll
      (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).seg u) := rfl

/-- **The canonical cleared state reads the new white corners of the vertex**, the legs of the grafts moved out of
the first. -/
theorem seg_hub_Z (j : ℕ) (y : Dt) (hj : (evens ds)[j]? = some y) :
    (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).seg y =
      ((splitInr (((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.items)).getD j []).drop
        (if j = 0 then (gs.flatMap CTree.items).length else 0) := by
  have hyd : y ∈ ds := evens_sub ds y (List.mem_of_getElem? hj)
  have hyw : X.black y = false := evens_white (P.inv.alt_darts P.mem) y (List.mem_of_getElem? hj)
  have hget : ((evens ds).map fun y => keepFilter (ghostLegs (gs ++ rest)) (P.ci y)).getD j [] =
      keepFilter (ghostLegs (gs ++ rest)) (P.ci y) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hj]; rfl
  have hgi : gs.flatMap CTree.items = (gs.flatMap CTree.legs).map Sum.inl := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun g hg => CTree.items_eq_of_leaves (P.leafless g hg)
  obtain ⟨ds', hds', hw0, -⟩ := P.graftData.ds_head P.invY
  have hds'' : ds = X.S.left⁻¹ x :: ds' := hds'
  have hndds : (x :: ds).Nodup := P.inv.vert_nodup P.mem
  rw [P.canonZ_seg_hub, P.segZ, P.splitInr_hub, hget]
  by_cases hj0 : j = 0
  · subst hj0
    have hy0 : y = X.S.left⁻¹ x := by
      rw [evens_getElem?, hds''] at hj
      simpa using hj.symm
    subst hy0
    simp only [Function.update_self, hyw, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ds₂, -, -, hpre, -⟩ := P.graftData.split P.invY
    replace hpre : P.ci (X.S.left⁻¹ x) = (graftLegs gs).map Sum.inl ++
        (P.ci (X.S.left⁻¹ x)).drop (graftLegs gs).length := by
      rw [← P.seg_Y hyw]; exact hpre
    set G := (gs.flatMap CTree.legs).map (Sum.inl : ℕ → Decision.Even.Open.Item) with hG
    set R := (P.ci (X.S.left⁻¹ x)).drop (graftLegs gs).length with hR
    have hGl : G.length = (gs.flatMap CTree.legs).length := List.length_map _
    have hgl : (graftLegs gs).length = (gs.flatMap CTree.legs).length := rfl
    rw [P.keepZ_ci hyd fun i hi => List.mem_of_mem_drop hi, hgi, List.length_map]
    rw [← hgl, ← hR]
    conv_rhs => rw [hpre]
    rw [keepFilter_append]
    have hkG : keepFilter (ghostLegs (gs ++ rest)) G = G := by
      rw [hG]
      refine keepFilter_inl fun n hn => ?_
      obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp hn
      exact P.nonmark_leg (List.mem_append_left _ hg) (P.gs_nonmark g hg) hng
    rw [hkG, ← hgl, ← hGl, List.drop_left]
  · have hne : y ≠ X.S.left⁻¹ x := by
      intro hy0
      rw [evens_getElem?, hds''] at hj
      have hlt : 2 * j < (X.S.left⁻¹ x :: ds').length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hj
        cases hj
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hj
      have hnd : (X.S.left⁻¹ x :: ds').Nodup := by rw [← hds'']; exact (List.nodup_cons.mp hndds).2
      have := (List.Nodup.getElem_inj_iff hnd (i := 2 * j) (j := 0) (hi := hlt) (hj := by simp)).mp
        (by rw [hj, hy0]; rfl)
      omega
    simp only [Function.update_of_ne hne, hyw, Bool.false_eq_true, ↓reduceIte, hj0, List.drop_zero]
    exact P.keepZ_ci hyd fun i hi => hi

end HubClear

end SymPlGH.Paper.Section14Record
