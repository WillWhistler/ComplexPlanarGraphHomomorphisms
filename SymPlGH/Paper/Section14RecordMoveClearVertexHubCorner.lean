module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubCap

/-!
# The corner of the marks (proof of Theorem 14.10, `Clearing`)

A block of the contour without leaves of black corners lies in one white corner (`block_corner`). At the vertex of
`HubClear`, each chain over a mark lies in the white corner of the marks, which the outer face reads
(`HubClear.markChain_outer`); so the outer face reads the sides of the chains over the marks
(`HubClear.ghost_outer`) and the legs of every cup that holds one of them (`HubClear.cup_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem infix_split {α : Type} {A B C X Y : List α} (h : A ++ B ++ C = X ++ Y) :
    (∃ A' C', A' ++ B ++ C' = X) ∨ (∃ A' C', A' ++ B ++ C' = Y) ∨ ∃ B₁ B₂ C', B = B₁ ++ B₂ ∧ Y = B₂ ++ C' ∧ B₂ ≠ [] := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', hX, hBC⟩ | ⟨c', hA, hY⟩
  · rcases List.append_eq_append_iff.mp hBC with ⟨b', ha', hC⟩ | ⟨c'', hB, hY⟩
    · exact .inl ⟨A, b', by rw [hX, ha', List.append_assoc]⟩
    · by_cases hc : c'' = []
      · subst hc
        exact .inl ⟨A, [], by rw [hX, hB]; simp⟩
      · exact .inr (.inr ⟨a', c'', C, hB, hY, hc⟩)
  · exact .inr (.inl ⟨c', C, by rw [hY, List.append_assoc]⟩)

/-- **A block of the contour without leaves of black corners lies in one white corner.** -/
theorem block_corner {D : Type} (black : D → Bool) (ci : D → List Decision.Even.Open.Item)
    (hb : ∀ y, black y = true → ∃ k, ci y = [Sum.inr k]) :
    ∀ (ds : List D), AltDarts black ds → ∀ (A B C : List Decision.Even.Open.Item),
      A ++ B ++ C = (ds.map ci).flatten → B ≠ [] → (∀ y ∈ ds, black y = true → ∀ it ∈ ci y, it ∉ B) →
      ∃ y ∈ ds, black y = false ∧ ∀ it ∈ B, it ∈ ci y
  | [], h, _, _, _, _, _, _ => absurd h id
  | [w], h, A, B, C, he, hne, _ => by
    refine ⟨w, List.mem_singleton_self _, h, fun it hit => ?_⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at he
    rw [← he]
    exact List.mem_append_left _ (List.mem_append_right _ hit)
  | w :: b :: rest, h, A, B, C, he, hne, hbl => by
    obtain ⟨hw, hbb, hr⟩ := h
    obtain ⟨k, hk⟩ := hb b hbb
    simp only [List.map_cons, List.flatten_cons, hk] at he
    rcases infix_split he with ⟨A', C', e⟩ | ⟨A', C', e⟩ | ⟨B₁, B₂, C', eB, eY, hB₂⟩
    · exact ⟨w, List.mem_cons_self, hw, fun it hit => by
        rw [← e]; exact List.mem_append_left _ (List.mem_append_right _ hit)⟩
    · -- inside the black corner and the rest
      cases A' with
      | nil =>
        exfalso
        obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
        simp only [List.nil_append, List.cons_append, List.singleton_append, List.cons.injEq] at e
        exact hbl b (List.mem_cons_of_mem _ List.mem_cons_self) hbb x (by rw [hk, e.1]; exact List.mem_singleton_self _)
          List.mem_cons_self
      | cons a A'' =>
        simp only [List.cons_append, List.singleton_append, List.cons.injEq] at e
        obtain ⟨y, hy, hyw, hyB⟩ := block_corner black ci hb rest hr A'' B C' e.2 hne
          (fun y hy hyb => hbl y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) hyb)
        exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), hyw, hyB⟩
    · -- the block crosses into the black corner
      exfalso
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB₂
      simp only [List.cons_append, List.cons.injEq] at eY
      exact hbl b (List.mem_cons_of_mem _ List.mem_cons_self) hbb x (by rw [hk, eY.1]; exact List.mem_singleton_self _)
        (by rw [eB]; exact List.mem_append_right _ List.mem_cons_self)

theorem count_flatten_le {D α : Type} [BEq α] [LawfulBEq α] (f : D → List α) (a : α) :
    ∀ (ds : List D), ∀ y ∈ ds, (f y).count a ≤ ((ds.map f).flatten).count a
  | [], y, hy => absurd hy List.not_mem_nil
  | d :: ds, y, hy => by
    simp only [List.map_cons, List.flatten_cons, List.count_append]
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := count_flatten_le f a ds y hy; omega

/-- An item met at most once in the contour is in at most one corner. -/
theorem flatten_unique {D α : Type} [BEq α] [LawfulBEq α] (f : D → List α) :
    ∀ (ds : List D), ds.Nodup → ∀ a, ((ds.map f).flatten).count a ≤ 1 → ∀ y ∈ ds, ∀ z ∈ ds,
      a ∈ f y → a ∈ f z → y = z
  | [], _, _, _, y, hy, _, _, _, _ => absurd hy List.not_mem_nil
  | d :: ds, hnd, a, hc, y, hy, z, hz, hay, haz => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.flatten_cons, List.count_append] at hc
    rcases List.mem_cons.mp hy with rfl | hy' <;> rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exfalso
      have h₁ := List.count_pos_iff.mpr hay
      have h₂ := (List.count_pos_iff.mpr haz).trans_le (count_flatten_le f a ds z hz')
      omega
    · exfalso
      have h₁ := List.count_pos_iff.mpr haz
      have h₂ := (List.count_pos_iff.mpr hay).trans_le (count_flatten_le f a ds y hy')
      omega
    · exact flatten_unique f ds hnd'.2 a (by omega) y hy' z hz' hay haz

theorem count_inr_eq (m : ℕ) : ∀ l : List Decision.Even.Open.Item,
    l.count (Sum.inr m) = (l.filterMap Sum.getRight?).count m
  | [] => rfl
  | Sum.inl n :: l => by simp [List.filterMap_cons, count_inr_eq m l]
  | Sum.inr k :: l => by
    simp only [List.filterMap_cons, Sum.getRight?_inr, List.count_cons, count_inr_eq m l]
    simp

theorem count_inl_eq (n : ℕ) : ∀ l : List Decision.Even.Open.Item,
    l.count (Sum.inl n) = (itemLegs l).count n
  | [] => rfl
  | Sum.inr k :: l => by simp [itemLegs, List.filterMap_cons, count_inl_eq n l]
  | Sum.inl k :: l => by
    simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.count_cons]
    rw [show (List.filterMap Sum.getLeft? l) = itemLegs l from rfl, ← count_inl_eq n l]
    simp

theorem stackOn_leaf_items (m : ℕ) : ∀ (s : StripStack), ∀ it ∈ (Decision.Even.Open.stackOn s (.leaf m)).items,
    it = Sum.inr m ∨ ∃ n, it = Sum.inl n
  | [], it, h => by simp [Decision.Even.Open.stackOn, CTree.items] at h; exact .inl h
  | x :: s, it, h => by
    simp only [Decision.Even.Open.stackOn, CTree.items, List.mem_append, List.mem_map] at h
    rcases h with ⟨n, -, rfl⟩ | h | ⟨n, -, rfl⟩
    · exact .inr ⟨n, rfl⟩
    · exact stackOn_leaf_items m s it h
    · exact .inr ⟨n, rfl⟩

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)
include P

theorem contour : (ds.map P.ci).flatten = (gs ++ rest).flatMap CTree.items := by
  have hc : (CTree.copy (CForest.ofList (T.pushNF blk [] []).1)).items = (ds.map P.ci).flatten :=
    P.data.2.2.1.contour
  rw [← hc]
  simp only [CTree.items, CForest.items_ofList, P.parts]

theorem T_leaves_nodup : T.leaves.Nodup := by
  have h := P.inv.leaves_nodup
  rw [P.verts, List.flatMap_append, List.flatMap_cons] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1

theorem contour_inr (m : ℕ) : ((ds.map P.ci).flatten).count (Sum.inr m) ≤ 1 := by
  rw [count_inr_eq, P.contour]
  have hl : ((gs ++ rest).flatMap CTree.items).filterMap Sum.getRight? = T.leaves := by
    rw [← P.data.1.leaves, P.parts, List.filterMap_flatMap]
    exact List.flatMap_congr fun c _ => (CTree.leaves_eq_items c).symm
  rw [hl]
  exact List.nodup_iff_count_le_one.mp P.T_leaves_nodup m

theorem contour_inl (n : ℕ) : ((ds.map P.ci).flatten).count (Sum.inl n) ≤ 1 := by
  rw [count_inl_eq, P.contour]
  have hl : itemLegs ((gs ++ rest).flatMap CTree.items) = (gs ++ rest).flatMap CTree.legs := by
    unfold itemLegs
    rw [List.filterMap_flatMap]
    exact List.flatMap_congr fun c _ => (CTree.legs_eq_items c).symm
  rw [hl]
  exact List.nodup_iff_count_le_one.mp P.chainLegs_nodup n

theorem ds_nodup : ds.Nodup := (List.nodup_cons.mp (P.inv.vert_nodup P.mem)).2

theorem ci_items {y : Dt} (hy : y ∈ ds) (hw : X.black y = false) :
    ∀ it ∈ P.ci y, (∃ n, it = Sum.inl n) ∨ it = Sum.inr markOne ∨ it = Sum.inr markTwo := by
  intro it hit
  rcases (P.data.2.2.1.corners_in y hy).mem_old_or_leg it hit with h | h
  · have hcy : X.cornerItems y = X.seg y := by simp [OState.cornerItems, hw]
    rw [hcy] at h
    exact P.inv.seg_items y hw it h
  · exact .inl h

/-- **A chain over a mark lies in one white corner of the vertex.** -/
theorem markChain_corner {g : CTree} (hg : g ∈ gs ++ rest) (hm : g.isMarkChain = true) :
    ∃ y ∈ ds, X.black y = false ∧ ∀ it ∈ g.items, it ∈ P.ci y := by
  obtain ⟨s, m, rfl, hm'⟩ := P.chains_mark g hg hm
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hg
  refine block_corner X.black P.ci (fun y hy => ⟨_, P.ci_black hy⟩) ds (P.inv.alt_darts P.mem)
    (L₁.flatMap CTree.items) _ (L₂.flatMap CTree.items) ?_ ?_ ?_
  · rw [P.contour, hL]; simp
  · intro h
    have : Sum.inr m ∈ (Decision.Even.Open.stackOn s (.leaf m)).items := by
      rw [items_stackOn]; simp [CTree.items]
    rw [h] at this; exact List.not_mem_nil this
  · intro y _ hyb it hit hit'
    rw [P.ci_black hyb, List.mem_singleton] at hit
    subst hit
    rcases stackOn_leaf_items m s _ hit' with h | ⟨n, h⟩
    · have := Sum.inr_injective h
      rcases hm' with rfl | rfl
      · exact (P.inv.cname_mark y hyb).1 this
      · exact (P.inv.cname_mark y hyb).2 this
    · cases h

/-- **The corner of a mark is read by the outer face.** -/
theorem corner_outer {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) {y : Dt} (hy : y ∈ ds) (hw : X.black y = false)
    {m : ℕ} (hm : m = markOne ∨ m = markTwo) (hmy : Sum.inr m ∈ P.ci y) : ∃ w' ∈ ds₀, X.S.right w' = y := by
  have hpY : (X.bigonRootNext x ds T blk).pieces = [.face ds₀] := by rw [bigonRootNext_eq]; exact hp
  have hr : Sum.inr m ∈ (X.bigonRootNext x ds T blk).deco.reading ds₀ := by
    rcases P.invY.pieces_shape with ⟨Q, hQ, h₁, h₂⟩ | ⟨Q₁, Q₂, hQ, -⟩
    · rw [hpY] at hQ
      have : Q = .face ds₀ := (List.cons.inj hQ).1.symm
      subst this
      rcases hm with rfl | rfl
      · exact h₁
      · exact h₂
    · rw [hpY] at hQ; simp at hQ
  rcases Deco.mem_reading_seg _ hr with ⟨n, hn⟩ | ⟨w', hw', hx⟩
  · cases hn
  · refine ⟨w', hw', ?_⟩
    have hcol : X.C.faceColour w' = false :=
      (P.inv.records.outerCycle ds₀ (by rw [hp]; simp [facePieces])).2 w' hw'
    have hwb : X.black (X.S.right w') = false := by rw [OState.black_right]; exact hcol
    have hseg : (X.bigonRootNext x ds T blk).deco.seg ((X.bigonRootNext x ds T blk).deco.right w') =
        P.ci (X.S.right w') := by
      rw [bigonRootNext_eq]
      show (if X.black (X.S.right w') then X.seg (X.S.right w') else _) = _
      rw [hwb]; rfl
    rw [hseg] at hx
    by_cases hd : X.S.right w' ∈ ds
    · exact flatten_unique P.ci ds P.ds_nodup _ (P.contour_inr m) _ hd y hy hx hmy
    · exfalso
      rw [P.ci_off hd] at hx
      have hcw : X.cornerItems (X.S.right w') = X.seg (X.S.right w') := by simp [OState.cornerItems, hwb]
      rw [hcw] at hx
      obtain ⟨q, hq, he'⟩ := List.mem_flatMap.mp (P.inv.records.vertCover (X.S.right w'))
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      have hdv : X.S.right w' ∈ v.ds := by
        rcases List.mem_cons.mp he' with h | h
        · have := P.inv.records.rootBlack (v.root, v.ds) (List.mem_map_of_mem hv)
          rw [h] at hwb
          exact absurd (hwb.symm.trans this) (by decide)
        · exact h
      have hmv : m ∈ v.tree.leaves := by
        rw [CTree.mem_leaves_iff_cv, P.inv.items v hv]
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hdv, rfl⟩, by rw [hcw]; exact hx⟩
      have hmT : m ∈ T.leaves := by
        have hm' : Sum.inr m ∈ (gs ++ rest).flatMap CTree.items := by
          rw [← P.contour]; exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, hmy⟩
        obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hm'
        rw [← P.data.1.leaves, P.parts]
        exact List.mem_flatMap.mpr ⟨c, hc, (CTree.mem_leaves_iff_cv c m).mpr hmc⟩
      have e : v = ⟨x, ds, T⟩ := Decision.Even.Open.eq_of_mem_flatMap_nodup (fun v : VRec Dt => v.tree.leaves)
        P.inv.leaves_nodup hv P.mem hmv hmT
      subst e
      exact hd hdv

end HubClear

end SymPlGH.Paper.Section14Record
