module

public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkPropMain
public import SymPlGH.Paper.Section14OpenUnmarkedStripInv
public import SymPlGH.Paper.Section14OpenUnmarkedCleanTrees

/-!
# Re-rooting, renaming and cleaning trees with marks (proof of Theorem 14.10, `Clearing`)

Re-rooting a tree commutes with renaming its legs (`CTree.mapLegs_rerootIn`), with making a leaf other than the new
root trivial (`CTree.substAt_rerootIn_cv`), and with removing the ghosts (`CTree.gclean_rerootIn`, the ghosts kept up to
order); a tree whose two marks are adjacent children of one COPY vertex, with its marks made trivial and its ghosts
removed, is the tree with its marks dropped, and its ghosts have no legs (`MarkPairIn.stripMarks_gclean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Renaming -/

theorem CForest.mapLegs_ofList_cv (σ : ℕ → ℕ) : ∀ L : List CTree,
    (CForest.ofList L).mapLegs σ = CForest.ofList (L.map (CTree.mapLegs σ))
  | [] => rfl
  | t :: L => by simp only [CForest.ofList, CForest.mapLegs, List.map_cons, CForest.mapLegs_ofList_cv σ L]

theorem CForest.toList_mapLegs_cv (σ : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs σ).toList = cs.toList.map (CTree.mapLegs σ)
  | .nil => rfl
  | .cons t rest => by simp only [CForest.mapLegs, CForest.toList, List.map_cons, CForest.toList_mapLegs_cv σ rest]

mutual
/-- **Re-rooting commutes with renaming the legs.** -/
theorem CTree.mapLegs_rerootIn (σ : ℕ → ℕ) (k : ℕ) : ∀ t H : CTree,
    (t.rerootIn k H).mapLegs σ = (t.mapLegs σ).rerootIn k (H.mapLegs σ)
  | .copy cs, H => by
    simp only [CTree.rerootIn, CTree.mapLegs]
    simpa using CForest.mapLegs_rerootIn σ k cs H []
  | .strip W a b c, H => by
    simp only [CTree.rerootIn, CTree.mapLegs]
    rw [CTree.mapLegs_rerootIn σ k c]
    rfl
  | .decoder _ _, H => rfl
  | .leaf _, H => rfl

theorem CForest.mapLegs_rerootIn (σ : ℕ → ℕ) (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre : List CTree),
    (cs.rerootIn k H pre).mapLegs σ = (cs.mapLegs σ).rerootIn k (H.mapLegs σ) (pre.map (CTree.mapLegs σ))
  | .nil, H, pre => rfl
  | .cons t rest, H, pre => by
    simp only [CForest.rerootIn, CForest.mapLegs, CTree.leaves_mapLegs]
    split
    · rw [CTree.mapLegs_rerootIn σ k t]
      congr 1
      simp only [CTree.mapLegs, CForest.mapLegs_ofList_cv, List.map_append, List.map_cons, List.map_reverse,
        CForest.toList_mapLegs_cv]
    · rw [CForest.mapLegs_rerootIn σ k rest H (t :: pre)]
      rfl
end

/-! ## Trivial leaves -/

theorem CTree.mem_leaves_substAt_nil {k m : ℕ} (hkm : k ≠ m) (t : CTree) :
    k ∈ (t.substAt m (.copy .nil)).leaves ↔ k ∈ t.leaves := by
  rw [CTree.leaves_substAt]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hk⟩
    split at hk
    · simp [CTree.leaves, CForest.leaves] at hk
    · rw [List.mem_singleton] at hk; exact hk ▸ hj
  · intro hk
    exact ⟨k, hk, by rw [if_neg hkm]; exact List.mem_singleton_self _⟩

theorem CForest.substAt_ofList_cv (m : ℕ) (s : CTree) : ∀ L : List CTree,
    (CForest.ofList L).substAt m s = CForest.ofList (L.map fun t => t.substAt m s)
  | [] => rfl
  | t :: L => by simp only [CForest.ofList, CForest.substAt, List.map_cons, CForest.substAt_ofList_cv m s L]

theorem CForest.toList_substAt_cv (m : ℕ) (s : CTree) : ∀ cs : CForest,
    (cs.substAt m s).toList = cs.toList.map fun t => t.substAt m s
  | .nil => rfl
  | .cons t rest => by simp only [CForest.substAt, CForest.toList, List.map_cons, CForest.toList_substAt_cv m s rest]

mutual
/-- **Re-rooting commutes with making a leaf other than the new root trivial.** -/
theorem CTree.substAt_rerootIn_cv {k m : ℕ} (hkm : k ≠ m) : ∀ t H : CTree,
    (t.rerootIn k H).substAt m (.copy .nil) = (t.substAt m (.copy .nil)).rerootIn k (H.substAt m (.copy .nil))
  | .copy cs, H => by
    simp only [CTree.rerootIn, CTree.substAt]
    simpa using CForest.substAt_rerootIn_cv hkm cs H []
  | .strip W a b c, H => by
    simp only [CTree.rerootIn, CTree.substAt]
    rw [CTree.substAt_rerootIn_cv hkm c]
    rfl
  | .decoder _ _, H => rfl
  | .leaf j, H => by
    simp only [CTree.rerootIn, CTree.substAt]
    split <;> rfl

theorem CForest.substAt_rerootIn_cv {k m : ℕ} (hkm : k ≠ m) : ∀ (cs : CForest) (H : CTree) (pre : List CTree),
    (cs.rerootIn k H pre).substAt m (.copy .nil) =
      (cs.substAt m (.copy .nil)).rerootIn k (H.substAt m (.copy .nil)) (pre.map fun t => t.substAt m (.copy .nil))
  | .nil, H, pre => rfl
  | .cons t rest, H, pre => by
    simp only [CForest.rerootIn, CForest.substAt]
    by_cases ht : k ∈ t.leaves
    · rw [if_pos ht, if_pos ((CTree.mem_leaves_substAt_nil hkm t).mpr ht), CTree.substAt_rerootIn_cv hkm t]
      congr 1
      simp only [CTree.substAt, CForest.substAt_ofList_cv, List.map_append, List.map_cons, List.map_reverse,
        CForest.toList_substAt_cv]
    · rw [if_neg ht, if_neg (fun h => ht ((CTree.mem_leaves_substAt_nil hkm t).mp h)),
        CForest.substAt_rerootIn_cv hkm rest H (t :: pre)]
      rfl
end

theorem CTree.stripMarks_rerootIn_cv {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) (t H : CTree) :
    (t.rerootIn k H).stripMarks = t.stripMarks.rerootIn k H.stripMarks := by
  unfold CTree.stripMarks
  rw [CTree.substAt_rerootIn_cv h₁, CTree.substAt_rerootIn_cv h₂]

/-! ## Removing the ghosts -/

/-- The cleaned members of a list of trees that are not ghosts. -/
def cleanL (L : List CTree) : List CTree := L.filterMap fun t => if t.gclean.isGhost then none else some t.gclean

/-- The ghosts removed from a list of trees, each with its own. -/
def ghostL (L : List CTree) : List CTree :=
  L.flatMap fun t => t.ghosts ++ (if t.gclean.isGhost then [t.gclean] else [])

theorem CForest.gclean_ofList_cv : ∀ L : List CTree, (CForest.ofList L).gclean = CForest.ofList (cleanL L)
  | [] => rfl
  | t :: L => by
    simp only [CForest.ofList, CForest.gclean, cleanL, List.filterMap_cons]
    split <;> simp [CForest.ofList, CForest.gclean_ofList_cv L, cleanL]

theorem CForest.ghosts_ofList_cv : ∀ L : List CTree, (CForest.ofList L).ghosts = ghostL L
  | [] => rfl
  | t :: L => by
    simp only [CForest.ofList, CForest.ghosts, ghostL, List.flatMap_cons, CForest.ghosts_ofList_cv L]
    simp [ghostL, List.append_assoc]

theorem CForest.toList_gclean_cv : ∀ cs : CForest, cs.gclean.toList = cleanL cs.toList
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.gclean, CForest.toList, cleanL, List.filterMap_cons]
    split <;> simp [CForest.toList, CForest.toList_gclean_cv rest, cleanL]

theorem CForest.ghosts_toList_cv : ∀ cs : CForest, cs.ghosts = ghostL cs.toList
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.ghosts, CForest.toList, ghostL, List.flatMap_cons, CForest.ghosts_toList_cv rest]
    simp [ghostL, List.append_assoc]

theorem cleanL_append (A B : List CTree) : cleanL (A ++ B) = cleanL A ++ cleanL B := by
  simp [cleanL, List.filterMap_append]

theorem cleanL_reverse (A : List CTree) : cleanL A.reverse = (cleanL A).reverse := by
  simp [cleanL, List.filterMap_reverse]

theorem ghostL_append (A B : List CTree) : ghostL (A ++ B) = ghostL A ++ ghostL B := by
  simp [ghostL]

theorem ghostL_reverse_perm (A : List CTree) : (ghostL A.reverse).Perm (ghostL A) := by
  unfold ghostL
  exact (List.reverse_perm A).flatMap_right _

theorem CTree.isGhost_of_leaf_cv {t : CTree} {k : ℕ} (h : k ∈ t.leaves) : t.isGhost = false := by
  cases hg : t.isGhost
  · rfl
  · rw [CTree.leaves_ghost hg] at h; cases h

theorem hasGhost_ofList_mem_cv : ∀ {L : List CTree}, (CTree.copy (CForest.ofList L)).hasGhost = false →
    ∀ c ∈ L, c.isGhost = false ∧ c.hasGhost = false
  | [], _, c, hc => absurd hc List.not_mem_nil
  | c' :: L, h, c, hc => by
    simp only [CForest.ofList, CTree.hasGhost, CForest.hasGhost, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h.1.1, h.1.2⟩
    · exact hasGhost_ofList_mem_cv (L := L) h.2 c hc

theorem CTree.isGhost_gclean_of_leaf {t : CTree} {k : ℕ} (h : k ∈ t.leaves) : t.gclean.isGhost = false :=
  CTree.isGhost_of_leaf_cv (by rw [CTree.leaves_gclean]; exact h)

mutual
/-- **Re-rooting commutes with removing the ghosts**, the ghosts kept up to order. -/
theorem CTree.gclean_rerootIn (k : ℕ) : ∀ t H : CTree, k ∈ t.leaves → H.gclean.isGhost = false →
    (t.rerootIn k H).gclean = t.gclean.rerootIn k H.gclean ∧ ((t.rerootIn k H).ghosts).Perm (t.ghosts ++ H.ghosts)
  | .copy cs, H, hk, hH => by
    have := CForest.gclean_rerootIn k cs H [] hk hH
    simp only [CTree.rerootIn, CTree.gclean, CTree.ghosts]
    simpa [cleanL, ghostL] using this
  | .strip W a b c, H, hk, hH => by
    have hH' : (CTree.strip (WordNode.dualWord W) b a H).gclean.isGhost = false := by
      simpa [CTree.gclean, CTree.isGhost] using hH
    obtain ⟨h₁, h₂⟩ := CTree.gclean_rerootIn k c _ hk hH'
    refine ⟨?_, ?_⟩
    · simp only [CTree.rerootIn, CTree.gclean]
      rw [h₁]
      rfl
    · simpa [CTree.rerootIn, CTree.ghosts] using h₂
  | .decoder _ _, H, _, _ => ⟨rfl, by simp [CTree.rerootIn, CTree.ghosts]⟩
  | .leaf _, H, _, _ => ⟨rfl, by simp [CTree.rerootIn, CTree.ghosts]⟩

theorem CForest.gclean_rerootIn (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre : List CTree), k ∈ cs.leaves →
    H.gclean.isGhost = false →
    (cs.rerootIn k H pre).gclean = cs.gclean.rerootIn k H.gclean (cleanL pre) ∧
      ((cs.rerootIn k H pre).ghosts).Perm (cs.ghosts ++ ghostL pre ++ H.ghosts)
  | .nil, _, _, hk, _ => absurd hk List.not_mem_nil
  | .cons t rest, H, pre, hk, hH => by
    by_cases ht : k ∈ t.leaves
    · have htg : t.gclean.isGhost = false := CTree.isGhost_gclean_of_leaf ht
      set H' := CTree.copy (CForest.ofList (rest.toList ++ H :: pre.reverse)) with hH'd
      have eH' : H'.gclean = .copy (CForest.ofList (rest.gclean.toList ++ H.gclean :: (cleanL pre).reverse)) := by
        simp only [hH'd, CTree.gclean, CForest.gclean_ofList_cv, cleanL_append, cleanL_reverse,
          CForest.toList_gclean_cv]
        simp [cleanL, hH]
      have hH'g : H'.gclean.isGhost = false := by
        rw [eH']
        obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil
          (show rest.gclean.toList ++ H.gclean :: (cleanL pre).reverse ≠ [] by simp)
        rw [hz]; rfl
      obtain ⟨h₁, h₂⟩ := CTree.gclean_rerootIn k t H' ht hH'g
      refine ⟨?_, ?_⟩
      · simp only [CForest.rerootIn, if_pos ht, CForest.gclean, htg, Bool.false_eq_true, ↓reduceIte]
        rw [h₁, eH']
        simp only [CForest.rerootIn, if_pos (show k ∈ t.gclean.leaves by rw [CTree.leaves_gclean]; exact ht)]
      · simp only [CForest.rerootIn, if_pos ht]
        refine h₂.trans ?_
        have eg : H'.ghosts = ghostL (rest.toList ++ H :: pre.reverse) := by
          simp only [hH'd, CTree.ghosts, CForest.ghosts_ofList_cv]
        rw [eg, ghostL_append]
        simp only [ghostL, List.flatMap_cons, hH, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        simp only [CForest.ghosts, htg, Bool.false_eq_true, ↓reduceIte, List.nil_append, CForest.ghosts_toList_cv rest]
        classical
        have hp := ghostL_reverse_perm pre
        unfold ghostL at hp ⊢
        rw [List.perm_iff_count]
        intro a
        have := hp.count_eq a
        simp only [List.count_append] at this ⊢
        omega
    · have hk' : k ∈ rest.leaves := by
        simp only [CForest.leaves, List.mem_append] at hk
        exact hk.resolve_left ht
      obtain ⟨h₁, h₂⟩ := CForest.gclean_rerootIn k rest H (t :: pre) hk' hH
      refine ⟨?_, ?_⟩
      · simp only [CForest.rerootIn, if_neg ht]
        rw [h₁]
        simp only [CForest.gclean]
        split
        · rename_i hg
          simp [cleanL, hg]
        · rename_i hg
          simp only [CForest.rerootIn, if_neg (show k ∉ t.gclean.leaves by rw [CTree.leaves_gclean]; exact ht)]
          simp [cleanL, hg]
      · simp only [CForest.rerootIn, if_neg ht]
        refine h₂.trans ?_
        classical
        simp only [CForest.ghosts, ghostL, List.flatMap_cons]
        rw [List.perm_iff_count]
        intro a
        simp only [List.count_append]
        omega
end

/-! ## The marks made trivial and the ghosts removed -/

theorem CTree.NoMarks.stripMarks {t : CTree} (h : t.NoMarks) : t.stripMarks = t := CTree.stripMarks_of_not h.1 h.2

theorem stripMarks_copy (cs : CForest) : (CTree.copy cs).stripMarks =
    .copy ((cs.substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)) := rfl

theorem CTree.stripMarks_leaf_mark {m : ℕ} (hm : m = markOne ∨ m = markTwo) : (CTree.leaf m).stripMarks = .copy .nil := by
  unfold CTree.stripMarks
  have hne : markTwo ≠ markOne := by simp [markOne, markTwo]
  rcases hm with rfl | rfl
  · simp [CTree.substAt, CForest.substAt]
  · simp only [CTree.substAt]
    rw [ite_eq_right hne]
    simp [CTree.substAt]

theorem CForest.stripMarks_ofList (L : List CTree) :
    (((CForest.ofList L).substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)) =
      CForest.ofList (L.map CTree.stripMarks) := by
  rw [CForest.substAt_ofList_cv, CForest.substAt_ofList_cv, List.map_map]
  rfl

theorem CTree.stripMarks_strip (W : Word) (a b : List ℕ) (c : CTree) :
    (CTree.strip W a b c).stripMarks = .strip W a b c.stripMarks := rfl

theorem cleanL_clean {L : List CTree} (h : ∀ c ∈ L, c.isGhost = false ∧ c.hasGhost = false) : cleanL L = L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have hc := h c List.mem_cons_self
    have hg := (CTree.gclean_of_noGhost hc.2).1
    simp only [cleanL, List.filterMap_cons, hg, hc.1, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

theorem ghostL_clean {L : List CTree} (h : ∀ c ∈ L, c.isGhost = false ∧ c.hasGhost = false) : ghostL L = [] := by
  unfold ghostL
  rw [List.flatMap_eq_nil_iff]
  intro c hc
  have hc' := h c hc
  simp [(CTree.gclean_of_noGhost hc'.2).2, (CTree.gclean_of_noGhost hc'.2).1, hc'.1]

theorem MarkPairIn.dropMarks_not_ghost : ∀ {X : CTree}, MarkPairIn X → X.dropMarks.isGhost = false
  | _, .node L₁ L₂ m₁ m₂ hm hne hno => by
    show (CTree.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)).dropMarks).isGhost = false
    rw [dropMarks_ofList_pair hm L₁ L₂ hno]
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
    rw [hy]; rfl
  | _, .strip W a b c _ _ hc => by
    show (CTree.strip W a b c.dropMarks).isGhost = false
    exact MarkPairIn.dropMarks_not_ghost hc
  | _, .child L₁ L₂ c hc hno => by
    show (CTree.copy (CForest.ofList (L₁ ++ c :: L₂)).dropMarks).isGhost = false
    rw [dropMarks_ofList_child hc.not_markLeaf L₁ L₂ hno]
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show L₁ ++ c.dropMarks :: L₂ ≠ [] by simp)
    rw [hy]; rfl

/-- **The marks made trivial and the ghosts removed**: the tree with its marks dropped, with ghosts without legs. -/
theorem MarkPairIn.stripMarks_gclean : ∀ {X : CTree}, MarkPairIn X → X.hasGhost = false →
    X.stripMarks.gclean = X.dropMarks ∧ ∀ g ∈ X.stripMarks.ghosts, g.legs = []
  | _, .node L₁ L₂ m₁ m₂ hm hne hno, hg => by
    have hm₁ : m₁ = markOne ∨ m₁ = markTwo := by rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hm₂ : m₂ = markOne ∨ m₂ = markTwo := by rcases hm with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    have hmem := hasGhost_ofList_mem_cv hg
    have hL : ∀ c ∈ L₁ ++ L₂, c.isGhost = false ∧ c.hasGhost = false := fun c hc =>
      hmem c (by simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto)
    have hs : ((L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂).map CTree.stripMarks) =
        L₁ ++ .copy .nil :: .copy .nil :: L₂ := by
      simp only [List.map_append, List.map_cons, CTree.stripMarks_leaf_mark hm₁, CTree.stripMarks_leaf_mark hm₂]
      rw [List.map_congr_left fun c hc => (hno c (List.mem_append_left _ hc)).stripMarks,
        List.map_congr_left fun c hc => (hno c (List.mem_append_right _ hc)).stripMarks, List.map_id', List.map_id']
    have hL₁ : ∀ c ∈ L₁, c.isGhost = false ∧ c.hasGhost = false := fun c hc => hL c (List.mem_append_left _ hc)
    have hL₂ : ∀ c ∈ L₂, c.isGhost = false ∧ c.hasGhost = false := fun c hc => hL c (List.mem_append_right _ hc)
    show (CTree.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂))).stripMarks.gclean =
      (CTree.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)).dropMarks) ∧ _
    rw [dropMarks_ofList_pair hm L₁ L₂ hno, stripMarks_copy, CForest.stripMarks_ofList, hs]
    refine ⟨?_, ?_⟩
    · simp only [CTree.gclean, CForest.gclean_ofList_cv, cleanL_append]
      rw [cleanL_clean hL₁]
      simp only [cleanL, List.filterMap_cons]
      simp only [CTree.gclean, CForest.gclean, CTree.isGhost, ↓reduceIte]
      rw [show (L₂.filterMap fun t => if t.gclean.isGhost then none else some t.gclean) = cleanL L₂ from rfl,
        cleanL_clean hL₂]
    · intro g hgm
      simp only [CTree.ghosts, CForest.ghosts_ofList_cv, ghostL_append, ghostL_clean hL₁, List.nil_append] at hgm
      simp only [ghostL, List.flatMap_cons] at hgm
      rw [show (L₂.flatMap fun t => t.ghosts ++ if t.gclean.isGhost then [t.gclean] else []) = ghostL L₂ from rfl,
        ghostL_clean hL₂] at hgm
      simp [CTree.ghosts, CForest.ghosts, CTree.gclean, CForest.gclean, CTree.isGhost] at hgm
      rcases hgm with rfl | rfl <;> rfl
  | _, .strip W a b c _ _ hc, hg => by
    obtain ⟨h₁, h₂⟩ := MarkPairIn.stripMarks_gclean hc hg
    refine ⟨?_, fun g hgm => h₂ g hgm⟩
    show (CTree.strip W a b c.stripMarks).gclean = .strip W a b c.dropMarks
    simp only [CTree.gclean, h₁]
  | _, .child L₁ L₂ c hc hno, hg => by
    have hmem := hasGhost_ofList_mem_cv hg
    have hL₁ : ∀ c' ∈ L₁, c'.isGhost = false ∧ c'.hasGhost = false := fun c' hc' => hmem c' (by simp [hc'])
    have hL₂ : ∀ c' ∈ L₂, c'.isGhost = false ∧ c'.hasGhost = false := fun c' hc' => hmem c' (by simp [hc'])
    have hcg : c.hasGhost = false := (hmem c (by simp)).2
    obtain ⟨h₁, h₂⟩ := MarkPairIn.stripMarks_gclean hc hcg
    have hs : ((L₁ ++ c :: L₂).map CTree.stripMarks) = L₁ ++ c.stripMarks :: L₂ := by
      simp only [List.map_append, List.map_cons]
      rw [List.map_congr_left fun c' hc' => (hno c' (List.mem_append_left _ hc')).stripMarks,
        List.map_congr_left fun c' hc' => (hno c' (List.mem_append_right _ hc')).stripMarks, List.map_id', List.map_id']
    show (CTree.copy (CForest.ofList (L₁ ++ c :: L₂))).stripMarks.gclean =
      (CTree.copy (CForest.ofList (L₁ ++ c :: L₂)).dropMarks) ∧ _
    rw [dropMarks_ofList_child hc.not_markLeaf L₁ L₂ hno, stripMarks_copy, CForest.stripMarks_ofList, hs]
    have hng := MarkPairIn.dropMarks_not_ghost hc
    refine ⟨?_, ?_⟩
    · simp only [CTree.gclean, CForest.gclean_ofList_cv, cleanL_append]
      rw [cleanL_clean hL₁]
      simp only [cleanL, List.filterMap_cons, h₁, hng, Bool.false_eq_true, ↓reduceIte]
      rw [show (L₂.filterMap fun t => if t.gclean.isGhost then none else some t.gclean) = cleanL L₂ from rfl,
        cleanL_clean hL₂]
    · intro g hgm
      simp only [CTree.ghosts, CForest.ghosts_ofList_cv, ghostL_append, ghostL_clean hL₁, List.nil_append] at hgm
      simp only [ghostL, List.flatMap_cons, h₁, hng, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hgm
      rw [show (L₂.flatMap fun t => t.ghosts ++ if t.gclean.isGhost then [t.gclean] else []) = ghostL L₂ from rfl,
        ghostL_clean hL₂, List.append_nil] at hgm
      exact h₂ g hgm

/-- **The contour with the marks dropped** is the contour without the marks. -/
theorem MarkPairIn.items_dropMarks : ∀ {X : CTree}, MarkPairIn X → X.dropMarks.items = X.items.filter notMark
  | _, .node L₁ L₂ m₁ m₂ hm hne hno => by
    show (CTree.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)).dropMarks).items = _
    rw [dropMarks_ofList_pair hm L₁ L₂ hno]
    have h := CTree.items_stripMarks (.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)))
    rw [stripMarks_copy, CForest.stripMarks_ofList] at h
    rw [← h]
    have hm₁ : m₁ = markOne ∨ m₁ = markTwo := by rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hm₂ : m₂ = markOne ∨ m₂ = markTwo := by rcases hm with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    simp only [List.map_append, List.map_cons, CTree.stripMarks_leaf_mark hm₁, CTree.stripMarks_leaf_mark hm₂]
    rw [List.map_congr_left fun c hc => (hno c (List.mem_append_left _ hc)).stripMarks,
      List.map_congr_left fun c hc => (hno c (List.mem_append_right _ hc)).stripMarks, List.map_id', List.map_id']
    simp [CTree.items, CForest.items_ofList, CForest.items]
  | _, .strip W a b c _ _ hc => by
    show (CTree.strip W a b c.dropMarks).items = (CTree.strip W a b c).items.filter notMark
    simp only [CTree.items, List.filter_append, MarkPairIn.items_dropMarks hc]
    rw [filter_notMark_map_inl, filter_notMark_map_inl]
  | _, .child L₁ L₂ c hc hno => by
    show (CTree.copy (CForest.ofList (L₁ ++ c :: L₂)).dropMarks).items = _
    rw [dropMarks_ofList_child hc.not_markLeaf L₁ L₂ hno]
    have hn : ∀ c' ∈ L₁ ++ L₂, c'.items.filter notMark = c'.items := fun c' hc' => by
      rw [← CTree.items_stripMarks, (hno c' hc').stripMarks]
    simp only [CTree.items, CForest.items_ofList, List.flatMap_append, List.flatMap_cons, List.filter_append,
      MarkPairIn.items_dropMarks hc]
    rw [(List.flatMap_congr fun c' hc' => (hn c' (List.mem_append_left _ hc')).symm),
      (List.flatMap_congr (l := L₂) fun c' hc' => (hn c' (List.mem_append_right _ hc')).symm)]
    simp [List.filter_flatMap]

end SymPlGH.Decision.Even.Open
