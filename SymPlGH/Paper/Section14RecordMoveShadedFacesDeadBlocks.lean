module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesGraftTx
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseOK

/-!
# The blocks of the removed crossings (proof of Lemma 14.23)

A tree in normal form has a leaf below every crossing (`RTree.stubFree_of_normal`), and so has the tree re-rooted at a
corner leaf (`RTree.stubFree_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

mutual
theorem RTree.stubFree_of_normal : ∀ {t : RTree}, t.Normal → 0 < t.leaves ∧ t.StubFree
  | .equality cs, h => by
    obtain ⟨hl, -, hn⟩ := h
    exact RForest.stubFree_of_normal (cs := cs) hn (by omega)
  | .crossing _ _ _ c, h => by
    obtain ⟨h₁, h₂⟩ := RTree.stubFree_of_normal (t := c) h.2
    exact ⟨h₁, h₁, h₂⟩
  | .readout _ _ _ _, _ => ⟨by simp [RTree.leaves], trivial⟩
  | .corner _, _ => ⟨by simp [RTree.leaves], trivial⟩

theorem RForest.stubFree_of_normal : ∀ {cs : RForest}, cs.Normal → 0 < cs.length → 0 < cs.leaves ∧ cs.StubFree
  | .nil, _, h => by simp [RForest.length] at h
  | .cons t rest, h, _ => by
    obtain ⟨h₁, h₂⟩ := RTree.stubFree_of_normal h.1
    have h₃ : rest.StubFree := by
      cases rest with
      | nil => trivial
      | cons u rest' => exact (RForest.stubFree_of_normal h.2 (by simp [RForest.length])).2
    exact ⟨by simp only [RForest.leaves]; omega, h₂, h₃⟩
end

theorem RTree.stubFree_of_vertexNormal {t : RTree} (h : t.VertexNormal) : t.StubFree := by
  rcases h with h | rfl
  · exact (RTree.stubFree_of_normal h).2
  · trivial

theorem RForest.stubFree_ofTrees : ∀ ts : List RTree, (∀ t ∈ ts, t.StubFree) → (RForest.ofTrees ts).StubFree
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, RForest.stubFree_ofTrees ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RForest.stubFree_trees : ∀ {cs : RForest}, cs.StubFree → ∀ t ∈ cs.trees, t.StubFree
  | .nil, _, t, ht => by simp [RForest.trees] at ht
  | .cons u rest, h, t, ht => by
    simp only [RForest.trees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact RForest.stubFree_trees h.2 t ht

mutual
/-- **Re-rooting keeps a leaf below every crossing**, the tree attached at the old root having a leaf. -/
theorem RTree.stubFree_rerootIn (b k : ℕ) : ∀ (t H : RTree), t.StubFree → H.StubFree → 0 < H.leaves →
    (t.rerootIn b k H).StubFree
  | .equality cs, H, ht, hH, hl => RForest.stubFree_rerootIn b k cs H [] ht hH hl (by simp)
  | .crossing key p inv c, H, ht, hH, hl => RTree.stubFree_rerootIn b k c _ ht.2 ⟨hl, hH⟩ hl
  | .readout _ _ _ _, _, _, hH, _ => hH
  | .corner _, _, _, hH, _ => hH

theorem RForest.stubFree_rerootIn (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), cs.StubFree →
    H.StubFree → 0 < H.leaves → (∀ t ∈ pre, t.StubFree) → (RForest.rerootIn b k cs H pre).StubFree
  | .nil, H, _, _, hH, _, _ => hH
  | .cons t rest, H, pre, hc, hH, hl, hp => by
    unfold RForest.rerootIn
    split
    · refine RTree.stubFree_rerootIn b k t _ hc.1 ?_ ?_
      · refine RForest.stubFree_ofTrees _ fun u hu => ?_
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
        rcases hu with hu | rfl | hu
        · exact RForest.stubFree_trees hc.2 u hu
        · exact hH
        · exact hp u hu
      · show 0 < (RForest.ofTrees (rest.trees ++ H :: pre.reverse)).leaves
        rw [RForest.leaves_ofTrees]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
    · exact RForest.stubFree_rerootIn b k rest H (t :: pre) hc.2 hH hl
        fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hc.1
          · exact hp u hu
end

/-! ## The crossings of a tree without leaves -/

mutual
theorem RTree.leaves_zero_of_sides : ∀ t : RTree, (∀ y ∈ t.citems, ∃ it, y = .inl it ∧ it.side.isSome) →
    t.leaves = 0
  | .equality cs, h => RForest.leaves_zero_of_sides cs h
  | .crossing _ _ _ c, h => RTree.leaves_zero_of_sides c fun y hy => h y (by simp [RTree.citems, hy])
  | .readout key k' p dd, h => by
    obtain ⟨it, e, hs⟩ := h (.inl ⟨key, none, p⟩) (by simp [RTree.citems])
    cases e; simp at hs
  | .corner c, h => by
    obtain ⟨it, e, -⟩ := h (.inr c) (by simp [RTree.citems])
    cases e

theorem RForest.leaves_zero_of_sides : ∀ cs : RForest, (∀ y ∈ cs.citems, ∃ it, y = .inl it ∧ it.side.isSome) →
    cs.leaves = 0
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.leaves]
    rw [RTree.leaves_zero_of_sides t fun y hy => h y (by simp [RForest.citems, hy]),
      RForest.leaves_zero_of_sides rest fun y hy => h y (by simp [RForest.citems, hy])]
end

mutual
theorem RTree.crossingKeys_dead : ∀ t : RTree, t.leaves = 0 → ∀ κ ∈ t.crossingKeys, κ ∈ t.deadCross.map Prod.fst
  | .equality cs, h, κ, hκ => RForest.crossingKeys_dead cs h κ hκ
  | .crossing key p inv c, h, κ, hκ => by
    have hc : c.leaves = 0 := h
    simp only [RTree.crossingKeys, List.mem_cons] at hκ
    simp only [RTree.deadCross, hc, if_true, List.map_append, List.mem_append]
    rcases hκ with rfl | hκ
    · exact .inr (by simp)
    · exact .inl (RTree.crossingKeys_dead c hc κ hκ)
  | .readout _ _ _ _, _, κ, hκ => by simp [RTree.crossingKeys] at hκ
  | .corner _, _, κ, hκ => by simp [RTree.crossingKeys] at hκ

theorem RForest.crossingKeys_dead : ∀ cs : RForest, cs.leaves = 0 →
    ∀ κ ∈ cs.crossingKeys, κ ∈ cs.deadCross.map Prod.fst
  | .nil, _, κ, hκ => by simp [RForest.crossingKeys] at hκ
  | .cons t rest, h, κ, hκ => by
    simp only [RForest.leaves, Nat.add_eq_zero_iff] at h
    simp only [RForest.crossingKeys, List.mem_append] at hκ
    simp only [RForest.deadCross, List.map_append, List.mem_append]
    rcases hκ with hκ | hκ
    · exact .inl (RTree.crossingKeys_dead t h.1 κ hκ)
    · exact .inr (RForest.crossingKeys_dead rest h.2 κ hκ)
end

/-- The items of a tree without leaves have keys of its removed crossings. -/
theorem RTree.ritems_dead {t : RTree} (h : t.leaves = 0) : ∀ it ∈ t.ritems, it.key ∈ t.deadCross.map Prod.fst := by
  intro it hit
  rw [RTree.ritems_eq] at hit
  obtain ⟨y, hy, hyit⟩ := List.mem_filterMap.mp hit
  obtain ⟨it', rfl, -, hk⟩ := RTree.citems_leafless t h y hy
  simp only [Sum.getLeft?_inl, Option.some.injEq] at hyit
  subst hyit
  exact RTree.crossingKeys_dead t h _ hk

/-! ## The block of a removed crossing -/

mutual
/-- **The block of a removed crossing**: in the contour, its near side, the contour of the tree without leaves below it,
its far side; the crossings removed below it come just before it. -/
theorem RTree.dead_block : ∀ (t : RTree) {x : ℕ × ℕ × Bool}, x ∈ t.deadCross →
    ∃ (A Z : List (ℕ × ℕ × Bool)) (c : RTree) (P Q : List (RItem ⊕ ℕ)),
      t.deadCross = A ++ c.deadCross ++ x :: Z ∧ c.leaves = 0 ∧
      t.citems = P ++ .inl (nearI x) :: (c.citems ++ .inl (farI x) :: Q)
  | .equality cs, x, h => RForest.dead_block cs h
  | .crossing key p inv c, x, h => by
    simp only [RTree.deadCross, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨A, Z, c₁, P, Q, e₁, hl, e₂⟩ := RTree.dead_block c h
      refine ⟨A, Z ++ (if c.leaves = 0 then [(key, p, inv)] else []), c₁, .inl ⟨key, some false, p⟩ :: P,
        Q ++ [.inl ⟨key, some true, p⟩], ?_, hl, ?_⟩
      · simp [RTree.deadCross, e₁]
      · simp [RTree.citems, e₂]
    · split at h
      · next hc =>
        simp only [List.mem_singleton] at h
        subst h
        refine ⟨[], [], c, [], [], ?_, hc, ?_⟩
        · simp [RTree.deadCross, hc]
        · simp [RTree.citems, nearI, farI]
      · simp at h
  | .readout _ _ _ _, x, h => by simp [RTree.deadCross] at h
  | .corner _, x, h => by simp [RTree.deadCross] at h

theorem RForest.dead_block : ∀ (cs : RForest) {x : ℕ × ℕ × Bool}, x ∈ cs.deadCross →
    ∃ (A Z : List (ℕ × ℕ × Bool)) (c : RTree) (P Q : List (RItem ⊕ ℕ)),
      cs.deadCross = A ++ c.deadCross ++ x :: Z ∧ c.leaves = 0 ∧
      cs.citems = P ++ .inl (nearI x) :: (c.citems ++ .inl (farI x) :: Q)
  | .nil, x, h => by simp [RForest.deadCross] at h
  | .cons t rest, x, h => by
    simp only [RForest.deadCross, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨A, Z, c, P, Q, e₁, hl, e₂⟩ := RTree.dead_block t h
      exact ⟨A, Z ++ rest.deadCross, c, P, Q ++ rest.citems, by simp [RForest.deadCross, e₁], hl,
        by simp [RForest.citems, e₂]⟩
    · obtain ⟨A, Z, c, P, Q, e₁, hl, e₂⟩ := RForest.dead_block rest h
      exact ⟨t.deadCross ++ A, Z, c, t.citems ++ P, Q, by simp [RForest.deadCross, e₁], hl,
        by simp [RForest.citems, e₂]⟩
end

/-! ## The removed crossings of a tree with a tree in place of a corner leaf -/

/-- The case of a removed crossing of a grafted tree: inside the graft, or above the corner leaf. -/
def DeadCase (k : ℕ) (s t : RTree) (x : ℕ × ℕ × Bool) (C : List (ℕ × ℕ × Bool)) : Prop :=
  (∃ (c : RTree) (P Q : List (RItem ⊕ ℕ)), C = c.deadCross ∧ c.leaves = 0 ∧
      s.citems = P ++ .inl (nearI x) :: (c.citems ++ .inl (farI x) :: Q)) ∨
    ∃ (P Q : List (RItem ⊕ ℕ)) (U₁ U₂ : List RItem),
      t.citems = P ++ .inl (nearI x) :: (U₁.map Sum.inl ++ .inr k :: (U₂.map Sum.inl ++ .inl (farI x) :: Q)) ∧
      ∀ it ∈ U₁ ++ s.ritems ++ U₂, it.key ∈ C.map Prod.fst

theorem DeadCase.lift {k : ℕ} {s t t' : RTree} {x : ℕ × ℕ × Bool} {C : List (ℕ × ℕ × Bool)}
    (h : DeadCase k s t x C) (P₀ Q₀ : List (RItem ⊕ ℕ)) (ht : t'.citems = P₀ ++ t.citems ++ Q₀) :
    DeadCase k s t' x C := by
  rcases h with h | ⟨P, Q, U₁, U₂, e, hk⟩
  · exact .inl h
  · exact .inr ⟨P₀ ++ P, Q ++ Q₀, U₁, U₂, by rw [ht, e]; simp, hk⟩

mutual
theorem RTree.dead_subst (k : ℕ) (s : RTree) : ∀ (t : RTree), t.StubFree → t.cornerNames.count k ≤ 1 →
    ∀ {x : ℕ × ℕ × Bool}, x ∈ (RTree.sbSubstCorner k s t).deadCross →
      ∃ A Z C : List (ℕ × ℕ × Bool), (RTree.sbSubstCorner k s t).deadCross = A ++ C ++ x :: Z ∧
        DeadCase k s t x C
  | .equality cs, ht, hc, x, h => by
    obtain ⟨A, Z, C, e, hD⟩ := RForest.dead_subst k s cs ht hc h
    exact ⟨A, Z, C, e, hD.lift [] [] (by simp [RTree.citems])⟩
  | .crossing key p inv c, ht, hc, x, h => by
    have hc' : c.cornerNames.count k ≤ 1 := hc
    show ∃ A Z C : List (ℕ × ℕ × Bool), (RTree.crossing key p inv (RTree.sbSubstCorner k s c)).deadCross =
      A ++ C ++ x :: Z ∧ DeadCase k s (.crossing key p inv c) x C
    have h' : x ∈ (RTree.crossing key p inv (RTree.sbSubstCorner k s c)).deadCross := h
    simp only [RTree.deadCross, List.mem_append] at h' ⊢
    rcases h' with h' | h'
    · obtain ⟨A, Z, C, e, hD⟩ := RTree.dead_subst k s c ht.2 hc' h'
      refine ⟨A, Z ++ (if (RTree.sbSubstCorner k s c).leaves = 0 then [(key, p, inv)] else []), C, ?_,
        hD.lift [.inl ⟨key, some false, p⟩] [.inl ⟨key, some true, p⟩] (by simp [RTree.citems])⟩
      rw [e]; simp
    · split at h'
      · next hl =>
        simp only [List.mem_singleton] at h'
        subst h'
        refine ⟨[], [], (RTree.sbSubstCorner k s c).deadCross, by simp [hl], .inr ?_⟩
        have hsides := RTree.citems_leafless _ hl
        rw [RTree.citems_sbSubstCorner] at hsides
        by_cases hk : (Sum.inr k : RItem ⊕ ℕ) ∈ c.citems
        · obtain ⟨X, Y, hXY⟩ := List.append_of_mem hk
          have hcnt : (c.citems.filterMap fun x => x.getRight?).count k ≤ 1 := by
            rw [RTree.citems_corners]; exact hc'
          rw [hXY] at hcnt
          simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
            List.count_cons_self] at hcnt
          have hnot : ∀ (L : List (RItem ⊕ ℕ)), (L.filterMap fun x => x.getRight?).count k = 0 →
              Sum.inr k ∉ L := fun L hL hm => by
            have : k ∈ L.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
            exact (List.count_pos_iff.mpr this).ne' hL
          have hX := hnot X (by omega)
          have hY := hnot Y (by omega)
          have hsub : c.citems.flatMap (substCitem k s.citems) = X ++ s.citems ++ Y := by
            rw [hXY, List.flatMap_append, List.flatMap_cons, flatMap_substCitem_of_not_mem _ _ X hX,
              flatMap_substCitem_of_not_mem _ _ Y hY]
            simp [substCitem]
          rw [hsub] at hsides
          have hXl : (X.filterMap fun x => x.getRight?) = [] := List.filterMap_eq_nil_iff.mpr fun y hy => by
            obtain ⟨it, rfl, -⟩ := hsides y (by simp [hy])
            rfl
          have hYl : (Y.filterMap fun x => x.getRight?) = [] := List.filterMap_eq_nil_iff.mpr fun y hy => by
            obtain ⟨it, rfl, -⟩ := hsides y (by simp [hy])
            rfl
          refine ⟨[], [], X.filterMap Sum.getLeft?, Y.filterMap Sum.getLeft?, ?_, fun it hit => ?_⟩
          · rw [← list_inl_of_noRight X hXl, ← list_inl_of_noRight Y hYl]
            simp [RTree.citems, hXY, nearI, farI]
          · refine RTree.ritems_dead hl it ?_
            rw [RTree.ritems_eq, RTree.citems_sbSubstCorner, hsub, List.filterMap_append, List.filterMap_append,
              ← RTree.ritems_eq]
            simpa using hit
        · rw [flatMap_substCitem_of_not_mem _ _ _ hk] at hsides
          have := RTree.leaves_zero_of_sides c fun y hy => by
            obtain ⟨it, e, hs, -⟩ := hsides y hy
            exact ⟨it, e, hs⟩
          exact absurd ht.1 (by omega)
      · simp at h'
  | .readout _ _ _ _, _, _, x, h => by simp [RTree.sbSubstCorner, RTree.deadCross] at h
  | .corner c, _, _, x, h => by
    by_cases hck : c = k
    · subst hck
      have h' : x ∈ s.deadCross := by simpa [RTree.sbSubstCorner] using h
      obtain ⟨A, Z, c₁, P, Q, e, hl, hc⟩ := RTree.dead_block s h'
      refine ⟨A, Z, c₁.deadCross, by simpa [RTree.sbSubstCorner] using e, .inl ⟨c₁, P, Q, rfl, hl, hc⟩⟩
    · simp [RTree.sbSubstCorner, hck, RTree.deadCross] at h

theorem RForest.dead_subst (k : ℕ) (s : RTree) : ∀ (cs : RForest), cs.StubFree → cs.cornerNames.count k ≤ 1 →
    ∀ {x : ℕ × ℕ × Bool}, x ∈ (cs.sbSubstCorner k s).deadCross →
      ∃ A Z C : List (ℕ × ℕ × Bool), (cs.sbSubstCorner k s).deadCross = A ++ C ++ x :: Z ∧
        DeadCase k s (.equality cs) x C
  | .nil, _, _, x, h => by simp [RForest.sbSubstCorner, RForest.deadCross] at h
  | .cons t rest, ht, hc, x, h => by
    have hc' : (t.cornerNames ++ rest.cornerNames).count k ≤ 1 := hc
    rw [List.count_append] at hc'
    have h' : x ∈ (RTree.sbSubstCorner k s t).deadCross ++ (rest.sbSubstCorner k s).deadCross := h
    rcases List.mem_append.mp h' with h' | h'
    · obtain ⟨A, Z, C, e, hD⟩ := RTree.dead_subst k s t ht.1 (by omega) h'
      refine ⟨A, Z ++ (rest.sbSubstCorner k s).deadCross, C, ?_,
        hD.lift [] rest.citems (by simp [RTree.citems, RForest.citems])⟩
      show (RTree.sbSubstCorner k s t).deadCross ++ (rest.sbSubstCorner k s).deadCross = _
      rw [e]; simp
    · obtain ⟨A, Z, C, e, hD⟩ := RForest.dead_subst k s rest ht.2 (by omega) h'
      refine ⟨(RTree.sbSubstCorner k s t).deadCross ++ A, Z, C, ?_,
        hD.lift t.citems [] (by simp [RTree.citems, RForest.citems])⟩
      show (RTree.sbSubstCorner k s t).deadCross ++ (rest.sbSubstCorner k s).deadCross = _
      rw [e]; simp
end

/-! ## Lists of items with corners -/

theorem inl_split {L : List RItem} {P Q : List (RItem ⊕ ℕ)} {y : RItem} (h : L.map Sum.inl = P ++ .inl y :: Q) :
    ∃ P' Q', L = P' ++ y :: Q' ∧ P = P'.map Sum.inl ∧ Q = Q'.map Sum.inl := by
  obtain ⟨P', R', rfl, hP, hR⟩ := List.map_eq_append_iff.mp h
  obtain ⟨y', Q', rfl, hy, hQ⟩ := List.map_eq_cons_iff.mp hR
  cases hy
  exact ⟨P', Q', rfl, hP.symm, hQ.symm⟩

theorem inl_suffix {P CA : List (RItem ⊕ ℕ)} {y : RItem} {U Le : List RItem} {c₁ : Option ℕ}
    (h : P ++ .inl y :: U.map Sum.inl = CA ++ Le.map Sum.inl) (hc : LeftEnd c₁ CA) :
    ∃ Le₀, Le = Le₀ ++ y :: U := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hCA, ha⟩ | ⟨c', hP, hc'⟩
  · cases a' with
    | nil =>
      obtain ⟨P', Q', e, hP', hQ'⟩ := inl_split (L := Le) (P := []) (by simpa using ha.symm)
      cases P' with
      | nil =>
        simp only [List.nil_append, List.map_nil] at e hP'
        refine ⟨[], ?_⟩
        rw [e]
        have := (List.map_injective_iff.mpr Sum.inl_injective) hQ'.symm
        rw [this]; rfl
      | cons _ _ => simp at hP'
    | cons a as =>
      exfalso
      cases c₁ with
      | none =>
        simp only [LeftEnd] at hc
        rw [hc] at hCA
        simp at hCA
      | some c =>
        obtain ⟨CA₀, rfl⟩ := hc
        have h1 : (P ++ a :: as).getLast? = some (Sum.inr c) := by rw [← hCA]; simp
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a as)] at h1
        have hmem := List.mem_of_getLast? h1
        have hall : ∀ z ∈ (a :: as), ∃ it, z = Sum.inl it := by
          intro z hz
          have : z ∈ Sum.inl y :: U.map Sum.inl := by rw [ha]; exact List.mem_append_left _ hz
          rcases List.mem_cons.mp this with rfl | hz
          · exact ⟨y, rfl⟩
          · obtain ⟨it, -, rfl⟩ := List.mem_map.mp hz; exact ⟨it, rfl⟩
        obtain ⟨it, hit⟩ := hall _ hmem
        cases hit
  · obtain ⟨P', Q', e, -, hQ'⟩ := inl_split hc'
    have := (List.map_injective_iff.mpr Sum.inl_injective) hQ'.symm
    exact ⟨P', by rw [e, this]⟩

theorem map_inl_inj {L L' : List RItem} (h : L.map (Sum.inl : RItem → RItem ⊕ ℕ) = L'.map Sum.inl) : L = L' :=
  (List.map_injective_iff.mpr Sum.inl_injective) h

theorem citems_of_leafless {c : RTree} (h : c.leaves = 0) : c.citems = c.ritems.map Sum.inl := by
  rw [RTree.ritems_eq]
  refine list_inl_of_noRight _ (List.filterMap_eq_nil_iff.mpr fun y hy => ?_)
  obtain ⟨it, rfl, -⟩ := RTree.citems_leafless c h y hy
  rfl

/-- **The block of a removed crossing in the run of the graft**: the run of the old tree before the corner, the
graft, the run after the corner, read with the near side, the sides of earlier removed crossings, the far side. -/
theorem block_of_case {k : ℕ} {s t : RTree} {x : ℕ × ℕ × Bool} {C : List (ℕ × ℕ × Bool)}
    (hD : DeadCase k s t x C) {CA : List (RItem ⊕ ℕ)} {c₁ : Option ℕ} {Le Re : List RItem}
    (hs : s.citems = s.ritems.map Sum.inl)
    (ht : t.citems = CA ++ Le.map Sum.inl ++ .inr k :: Re.map Sum.inl) (hLE : LeftEnd c₁ CA)
    (hk1 : (t.citems.filterMap fun x => x.getRight?).count k = 1) :
    ∃ W₁ B W₂ : List RItem, Le ++ s.ritems ++ Re = W₁ ++ nearI x :: (B ++ farI x :: W₂) ∧
      ∀ it ∈ B, it.key ∈ C.map Prod.fst := by
  rcases hD with ⟨c, P, Q, rfl, hl, hc⟩ | ⟨P, Q, U₁, U₂, e, hk⟩
  · rw [hs, citems_of_leafless hl] at hc
    obtain ⟨P', R', e₁, -, hR⟩ := inl_split hc
    obtain ⟨R₁, Q', e₂, hR₁, -⟩ := inl_split hR.symm
    rw [map_inl_inj hR₁.symm] at e₂
    refine ⟨Le ++ P', c.ritems, Q' ++ Re, ?_, RTree.ritems_dead hl⟩
    rw [e₁, e₂]; simp
  · have hnot : ∀ (L : List (RItem ⊕ ℕ)), (L.filterMap fun x => x.getRight?).count k = 0 →
        Sum.inr k ∉ L := fun L hL hm => by
      have : k ∈ L.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      exact (List.count_pos_iff.mpr this).ne' hL
    have hcnt2 := hk1
    rw [e] at hcnt2
    simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inl, Sum.getRight?_inr,
      List.count_append, List.count_cons_self] at hcnt2
    have h₁ : Sum.inr k ∉ P ++ Sum.inl (nearI x) :: U₁.map Sum.inl :=
      hnot _ (by simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inl, List.count_append] at hcnt2 ⊢; omega)
    have h₂ : Sum.inr k ∉ U₂.map Sum.inl ++ Sum.inl (farI x) :: Q :=
      hnot _ (by simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inl, List.count_append] at hcnt2 ⊢; omega)
    have e' : (P ++ Sum.inl (nearI x) :: U₁.map Sum.inl) ++ Sum.inr k :: (U₂.map Sum.inl ++ Sum.inl (farI x) :: Q) =
        (CA ++ Le.map Sum.inl) ++ Sum.inr k :: Re.map Sum.inl := by
      rw [← ht, e]; simp
    have hcnt3 := hk1
    rw [ht] at hcnt3
    simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
      List.count_cons_self] at hcnt3
    have h₃ : Sum.inr k ∉ CA ++ Le.map Sum.inl :=
      hnot _ (by simp only [List.filterMap_append, List.count_append] at hcnt3 ⊢; omega)
    have h₄ : Sum.inr k ∉ Re.map (Sum.inl : RItem → RItem ⊕ ℕ) := by simp
    obtain ⟨eL, eR⟩ := split_of_once e' h₃ h₄
    obtain ⟨Le₀, hLe⟩ := inl_suffix eL hLE
    obtain ⟨U₂', Q'', e₃, hU, -⟩ := inl_split eR.symm
    rw [map_inl_inj hU.symm] at e₃
    refine ⟨Le₀, U₁ ++ s.ritems ++ U₂, Q'', ?_, hk⟩
    rw [hLe, e₃]; simp

end SymPlGH.Paper.Section14Record