module

public import SymPlGH.Paper.Section14RecordSeedMap
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The sectors, the trees and the items of the record of `D₀` (Lemma 14.21)

At a vertex `v` of half-degree `m` the shaded darts `b₁, …, b_m` are listed in the order of the inverse rotation
(`siteDarts`), and every shaded dart of `v` is among them (`mem_siteDarts`). The unshaded sector after `b_{i+1}` has
the index `i < m` (`sectorIndex_lt`), and two unshaded darts of one vertex with the same index are equal
(`sectorIndex_inj`). The program nodes of the vertices are consecutive blocks of the half-degrees (`siteOffset`),
disjoint for distinct vertices (`siteOffset_disjoint`).

From this we read the invariants of the trees of the record `entranceAt` (the nodes they refer to lie in the program,
their readout leaves fit, at most `|E| + |V|` leaves) and of its items: every item names a crossing or a readout leaf
of the trees, no two items have the same key and side (`entrance_itemsKeyed`), and the nodes of the items lie in the
program (`entrance_item_node_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open SymPlGH.Source.Rows
open scoped BigOperators

/-! ## Sums of blocks -/

theorem sum_take_succ_idxOf {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → ℕ) {a : α} (ha : a ∈ l) :
    ((l.take (l.idxOf a + 1)).map f).sum = ((l.take (l.idxOf a)).map f).sum + f a := by
  have hi : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
  simp

theorem sum_take_mono {α : Type} (l : List α) (f : α → ℕ) {i j : ℕ} (h : i ≤ j) :
    ((l.take i).map f).sum ≤ ((l.take j).map f).sum := by
  have : l.take i = (l.take j).take i := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  conv_rhs => rw [← List.take_append_drop i (l.take j), List.map_append, List.sum_append]
  omega

theorem sum_blocks_take_add_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → ℕ) {a : α} (ha : a ∈ l) :
    ((l.take (l.idxOf a)).map f).sum + f a ≤ (l.map f).sum := by
  rw [← sum_take_succ_idxOf l f ha]
  conv_rhs => rw [← List.take_append_drop (l.idxOf a + 1) l, List.map_append, List.sum_append]
  omega

theorem sum_take_idxOf_disjoint {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → ℕ) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) :
    ((l.take (l.idxOf a)).map f).sum + f a ≤ ((l.take (l.idxOf b)).map f).sum ∨
      ((l.take (l.idxOf b)).map f).sum + f b ≤ ((l.take (l.idxOf a)).map f).sum := by
  have hia : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  have hib : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
  have hne : l.idxOf a ≠ l.idxOf b := fun h => hab ((List.idxOf_inj ha).mp h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left; rw [← sum_take_succ_idxOf l f ha]; exact sum_take_mono l f h
  · right; rw [← sum_take_succ_idxOf l f hb]; exact sum_take_mono l f h

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (x : Input D)

attribute [local irreducible] rotP pairP halfDegree

/-! ## The shaded darts of a site -/

theorem rotBack_val_perm (d : IDart x) : rotBack x d.val = ((rotP x)⁻¹ d).val := by
  unfold rotBack rotP
  rw [dif_pos d.isLt, Equiv.Perm.inv_def]

theorem rotBack_iterate (k : ℕ) (d : IDart x) : (rotBack x)^[k] d.val = (((rotP x)⁻¹ ^ k) d).val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rotBack_val_perm, pow_succ', Equiv.Perm.mul_apply]

theorem firstBlack_val (v : PublicExteriorSite (seedGraph x)) : (firstBlack x v).val = (siteBlacks x v).headD 0 := by
  unfold firstBlack
  exact Fin.val_mk _

theorem siteDarts_eq (v : PublicExteriorSite (seedGraph x)) :
    siteDarts x v = (List.range (halfDegree x v)).map fun k => (((rotP x)⁻¹ ^ (2 * k)) (firstBlack x v)).val := by
  unfold siteDarts
  rw [← firstBlack_val]
  exact List.map_congr_left fun k _ => rotBack_iterate x (2 * k) (firstBlack x v)

theorem icol_rot_inv_pow_two_mul (k : ℕ) (d : IDart x) : icol x (((rotP x)⁻¹ ^ (2 * k)) d) = icol x d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ', Equiv.Perm.mul_apply, icol_rot_inv, pow_succ',
      Equiv.Perm.mul_apply, icol_rot_inv, Bool.not_not, ih]

/-- **Every shaded dart of a site is among its listed shaded darts.** -/
theorem mem_siteDarts (e : IDart x) (he : icol x e = true) : e.val ∈ siteDarts x (ihost x e) := by
  obtain ⟨sd, hsd⟩ := dartAt_surjective x e
  have hv : ihost x e = sd.1 := by rw [← hsd]; exact host_dartAt x sd
  have hj : sd.2.val < 2 * halfDegree x sd.1 := sd.2.isLt
  have he' : e = ((rotP x)⁻¹ ^ sd.2.val) (rotP x (firstBlack x sd.1)) := by rw [← hsd, dartAt_eq]; rfl
  rw [hv, siteDarts_eq, List.mem_map]
  generalize sd.2.val = j at hj he'
  generalize sd.1 = v at hj he' hv
  cases j with
  | zero =>
    rw [he', pow_zero, Equiv.Perm.one_apply, icol_rot, firstBlack_col] at he
    exact absurd he (by decide)
  | succ j =>
    have he'' : e = ((rotP x)⁻¹ ^ j) (firstBlack x v) := by
      rw [he', pow_succ, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (rotP x)⁻¹ (rotP x) (firstBlack x v),
        inv_mul_cancel, Equiv.Perm.one_apply]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact ⟨k, List.mem_range.mpr (by omega), by rw [he'']⟩
    · exfalso
      rw [he'', pow_succ', Equiv.Perm.mul_apply, icol_rot_inv, icol_rot_inv_pow_two_mul, firstBlack_col] at he
      exact absurd he (by decide)

theorem dartSite_eq (d : IDart x) : dartSite x d = ihost x d := rfl

theorem sectorIndex_eq (d : IDart x) : sectorIndex x d = (siteDarts x (ihost x d)).idxOf ((rotP x)⁻¹ d).val := by
  unfold sectorIndex rotP
  rw [Equiv.Perm.inv_def]
  rfl

theorem mem_siteDarts_rot_inv (d : IDart x) (hd : icol x d = false) :
    ((rotP x)⁻¹ d).val ∈ siteDarts x (ihost x d) := by
  have h := mem_siteDarts x ((rotP x)⁻¹ d) (by rw [icol_rot_inv, hd]; rfl)
  rwa [ihost_rot_inv] at h

/-- **The index of the sector of an unshaded dart is less than the half-degree of its site.** -/
theorem sectorIndex_lt (d : IDart x) (hd : icol x d = false) : sectorIndex x d < halfDegree x (ihost x d) := by
  rw [sectorIndex_eq, ← length_siteDarts x (ihost x d)]
  exact List.idxOf_lt_length_iff.mpr (mem_siteDarts_rot_inv x d hd)

/-- **Two unshaded darts of one site with the same sector index are equal.** -/
theorem sectorIndex_inj {d d' : IDart x} (hd : icol x d = false) (hd' : icol x d' = false)
    (hs : ihost x d = ihost x d') (hi : sectorIndex x d = sectorIndex x d') : d = d' := by
  rw [sectorIndex_eq, sectorIndex_eq, hs] at hi
  have m1 := mem_siteDarts_rot_inv x d hd
  rw [hs] at m1
  have : (rotP x)⁻¹ d = (rotP x)⁻¹ d' := Fin.ext ((List.idxOf_inj m1).mp hi)
  exact (rotP x)⁻¹.injective this

/-! ## The blocks of the program -/

/-- **The blocks of the program nodes of the sites**, `nodesPerSite m` nodes at a site of half-degree `m`. -/
def blocksTotal : ℕ := ((seedSites x).map fun u => nodesPerSite (halfDegree x u)).sum

theorem blocksTotal_eq : blocksTotal x = 4 * edges D x - vertices D x + (sitesTwo x).length := by
  have e : ∀ l : List (PublicExteriorSite (seedGraph x)),
      (l.map fun v => nodesPerSite (halfDegree x v)).sum + l.length =
        4 * (l.map (halfDegree x)).sum + (l.filter fun v => 2 ≤ halfDegree x v).length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      have := halfDegree_pos x a
      rw [List.filter_cons]
      simp only [List.map_cons, List.sum_cons, List.length_cons, nodesPerSite] at ih ⊢
      split_ifs with h2
      · simp only [decide_eq_true_eq] at h2
        simp only [List.length_cons]
        have : min 1 (halfDegree x a - 1) = 1 := by omega
        omega
      · simp only [decide_eq_true_eq] at h2
        have : min 1 (halfDegree x a - 1) = 0 := by omega
        omega
  have h := e (seedSites x)
  have hv := length_le_sum_halfDegree x (seedSites x)
  rw [sum_halfDegree, length_seedSites] at h hv
  unfold blocksTotal sitesTwo
  rw [Nat.eq_sub_of_add_eq h]
  omega

/-- **The program nodes of a site lie in the blocks.** -/
theorem siteOffset_add_le (v : PublicExteriorSite (seedGraph x)) :
    siteOffset x v + nodesPerSite (halfDegree x v) ≤ blocksTotal x :=
  sum_blocks_take_add_le _ (fun u => nodesPerSite (halfDegree x u)) (mem_seedSites x v)

/-- **The program nodes of distinct sites are disjoint blocks.** -/
theorem siteOffset_disjoint {v w : PublicExteriorSite (seedGraph x)} (h : v ≠ w) :
    siteOffset x v + nodesPerSite (halfDegree x v) ≤ siteOffset x w ∨
      siteOffset x w + nodesPerSite (halfDegree x w) ≤ siteOffset x v :=
  sum_take_idxOf_disjoint _ (fun u => nodesPerSite (halfDegree x u)) (mem_seedSites x v) (mem_seedSites x w) h

/-- A key in the blocks of two sites: the sites are equal. -/
theorem site_eq_of_key {v w : PublicExteriorSite (seedGraph x)} {κ : ℕ} (h1 : siteOffset x v ≤ κ)
    (h2 : κ < siteOffset x v + halfDegree x v) (h3 : siteOffset x w ≤ κ) (h4 : κ < siteOffset x w + halfDegree x w) :
    v = w := by
  by_contra h
  rcases siteOffset_disjoint x h with h | h <;> unfold nodesPerSite at h <;> omega

end Instance

/-! ## The items of a sector -/

theorem mem_sectorItems (o m i : ℕ) (it : RItem) :
    it ∈ sectorItems o m i ↔ (1 ≤ i ∧ it = ⟨o + i, some true, o + i⟩) ∨ (i + 1 = m ∧ it = ⟨o, none, o⟩) ∨
      (i + 1 < m ∧ it = ⟨o + (i + 1), some false, o + (i + 1)⟩) := by
  unfold sectorItems
  split_ifs <;> simp_all <;> (intro; omega)

theorem nodup_sectorItems (o m i : ℕ) : ((sectorItems o m i).map fun it => (it.key, it.side)).Nodup := by
  unfold sectorItems
  split_ifs <;> simp

theorem length_sectorItems_le (o m i : ℕ) : (sectorItems o m i).length ≤ 3 := by
  unfold sectorItems
  split_ifs <;> simp

/-! ## The trees of the sites -/

theorem RForest.crossingKeys_ofList : ∀ ts : List RTree,
    (RForest.ofList ts).crossingKeys = ts.flatMap RTree.crossingKeys
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.crossingKeys, RForest.crossingKeys_ofList ts]

theorem RForest.readoutKeys_ofList : ∀ ts : List RTree,
    (RForest.ofList ts).readoutKeys = ts.flatMap RTree.readoutKeys
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.readoutKeys, RForest.readoutKeys_ofList ts]

theorem RForest.leaves_ofList_sum : ∀ ts : List RTree, (RForest.ofList ts).leaves = (ts.map RTree.leaves).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.leaves, RForest.leaves_ofList_sum ts]

theorem RForest.nodesBelow_ofList (b : ℕ) : ∀ ts : List RTree, (∀ t ∈ ts, t.NodesBelow b) →
    (RForest.ofList ts).NodesBelow b
  | [] => fun _ => trivial
  | t :: ts => fun h => ⟨h t (by simp), RForest.nodesBelow_ofList b ts fun u hu => h u (by simp [hu])⟩

theorem readoutsFit_equality_cons (ws : WordProgram) (t : RTree) (rest : RForest) :
    RTree.ReadoutsFit ws (.equality (.cons t rest)) ↔
      RTree.ReadoutsFit ws t ∧ RTree.ReadoutsFit ws (.equality rest) := Iff.rfl

theorem readoutsFit_ofList (ws : WordProgram) : ∀ ts : List RTree, (∀ t ∈ ts, t.ReadoutsFit ws) →
    RTree.ReadoutsFit ws (.equality (RForest.ofList ts))
  | [] => fun _ => trivial
  | t :: ts => fun h => (readoutsFit_equality_cons ws t _).mpr
      ⟨h t (by simp), readoutsFit_ofList ws ts fun u hu => h u (by simp [hu])⟩

theorem map_snd_zipIdx {α : Type} : ∀ (l : List α) (k : ℕ), (l.zipIdx k).map Prod.snd = List.range' k l.length
  | [], _ => rfl
  | a :: l, k => by
    rw [List.zipIdx_cons, List.map_cons, map_snd_zipIdx l (k + 1)]
    simp [List.range'_succ]

theorem siteTree_crossingKeys (o k : ℕ) (bs : List ℕ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < bs.length) :
    o + j ∈ (siteTree o k bs).crossingKeys := by
  match bs with
  | [] => simp at h2
  | [_] => simp only [List.length_singleton] at h2; omega
  | b :: c :: cs =>
    simp only [siteTree, RTree.crossingKeys, RForest.crossingKeys_ofList, List.flatMap_append, List.mem_append]
    left
    rw [List.mem_flatMap]
    have hj : j ∈ ((c :: cs).zipIdx 1).map Prod.snd := by
      rw [map_snd_zipIdx, List.mem_range'_1]; simp at h2 ⊢; omega
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    exact ⟨_, List.mem_map_of_mem hp, by simp [RTree.crossingKeys]⟩

theorem siteTree_readoutKeys (o k : ℕ) (bs : List ℕ) : o ∈ (siteTree o k bs).readoutKeys := by
  match bs with
  | [] => simp [siteTree, RTree.readoutKeys]
  | [_] => simp [siteTree, RTree.readoutKeys]
  | b :: c :: cs =>
    simp only [siteTree, RTree.readoutKeys, RForest.readoutKeys_ofList, List.flatMap_append, List.mem_append]
    right
    simp [RTree.readoutKeys]

theorem siteTree_nodesBelow (o k : ℕ) (bs : List ℕ) (B : ℕ) (h1 : 1 ≤ bs.length) (h2 : o + bs.length ≤ B) :
    (siteTree o k bs).NodesBelow B := by
  match bs with
  | [] => simp at h1
  | [_] => simp only [siteTree, RTree.NodesBelow]; simp at h2; omega
  | b :: c :: cs =>
    simp only [siteTree, RTree.NodesBelow]
    refine RForest.nodesBelow_ofList B _ fun t ht => ?_
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨p, hp, rfl⟩ | rfl
    · have hj : p.2 ∈ ((c :: cs).zipIdx 1).map Prod.snd := List.mem_map_of_mem hp
      rw [map_snd_zipIdx, List.mem_range'_1] at hj
      simp only [RTree.NodesBelow, and_true]
      simp at h2 hj
      omega
    · simp only [RTree.NodesBelow]; simp at h2; omega

theorem siteTree_readoutsFit (o k : ℕ) (bs : List ℕ) (ws : WordProgram) : (siteTree o k bs).ReadoutsFit ws := by
  match bs with
  | [] => exact trivial
  | [_] => exact trivial
  | b :: c :: cs =>
    refine readoutsFit_ofList ws _ fun t ht => ?_
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨p, _, rfl⟩ | rfl
    · exact trivial
    · exact trivial

theorem siteTree_leaves_le (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).leaves ≤ bs.length + 1 := by
  match bs with
  | [] => simp [siteTree, RTree.leaves]
  | [_] => simp [siteTree, RTree.leaves]
  | b :: c :: cs =>
    simp only [siteTree, RTree.leaves, RForest.leaves_ofList_sum, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : ∀ l : List (ℕ × ℕ), (l.map (RTree.leaves ∘ fun p => RTree.crossing (o + p.2) (o + p.2) true
        (.corner (p.1 + 2)))).sum = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Function.comp,
          RTree.leaves]; ring
    rw [this]
    simp [List.length_zipIdx]

/-! ## The record of `D₀`: trees and items -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (x : Input D) (C : EntranceCodes) (wt : PublicExteriorSite (seedGraph x) → ℕ)

/-- **The items of an unshaded dart**: each has its key in the block of the site and its node equal to its key; the
key and the side determine the index of the sector. -/
theorem dartItems_spec (d : IDart x) (hd : icol x d = false) (it : RItem) (hit : it ∈ dartItems x d) :
    siteOffset x (ihost x d) ≤ it.key ∧ it.key < siteOffset x (ihost x d) + halfDegree x (ihost x d) ∧
      it.node = it.key ∧
      (it.side = some true → 1 ≤ sectorIndex x d ∧ it.key = siteOffset x (ihost x d) + sectorIndex x d) ∧
      (it.side = none → sectorIndex x d + 1 = halfDegree x (ihost x d) ∧ it.key = siteOffset x (ihost x d)) ∧
      (it.side = some false → sectorIndex x d + 1 < halfDegree x (ihost x d) ∧
        it.key = siteOffset x (ihost x d) + (sectorIndex x d + 1)) := by
  have hlt := sectorIndex_lt x d hd
  have hm := halfDegree_pos x (ihost x d)
  unfold dartItems at hit
  rw [dartSite_eq, mem_sectorItems] at hit
  rcases hit with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp <;> omega

theorem entrance_trees : (entranceAt C x wt).trees =
    (seedSites x).map fun v => siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v) := by
  unfold Record.trees
  rw [entrance_vertexTrees, entrance_stretches]
  simp [Function.comp_def]

theorem entrance_program_length : (entranceAt C x wt).program.length = blocksTotal x := by
  have := entrance_programNodes C x wt
  unfold Record.programNodes at this
  rw [this, blocksTotal_eq]

/-- **The trees of `D₀` refer to nodes of the program.** -/
theorem entrance_treesBelow : ∀ t ∈ (entranceAt C x wt).trees, t.NodesBelow (entranceAt C x wt).program.length := by
  intro t ht
  rw [entrance_trees] at ht
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
  have hlen := entrance_program_length x C wt
  have := siteOffset_add_le x v
  unfold nodesPerSite at this
  refine siteTree_nodesBelow _ _ _ _ ?_ ?_
  · rw [length_siteDarts]; exact halfDegree_pos x v
  · rw [length_siteDarts]; omega

theorem readoutsFit_map {α : Type} (l : List α) (f g : α → ℕ) (h : α → List ℕ) (ws : WordProgram) :
    ∀ t ∈ l.map (fun v => siteTree (f v) (g v) (h v)), t.ReadoutsFit ws := by
  intro t ht
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
  exact siteTree_readoutsFit _ _ _ _

/-- **The readout leaves of the trees of `D₀` fit their strings**: none has an absorbed crossing. -/
theorem entrance_fit : ∀ t ∈ (entranceAt C x wt).trees, t.ReadoutsFit (entranceAt C x wt).program := by
  rw [entrance_trees]
  exact readoutsFit_map _ _ _ _ _

/-- **The trees of `D₀` have at most `|E| + |V|` leaves.** -/
theorem entrance_treeLeaves_le : (entranceAt C x wt).treeLeaves ≤ edges D x + vertices D x := by
  unfold Record.treeLeaves
  rw [entrance_trees, List.map_map, ← sum_halfDegree x, ← length_seedSites x]
  generalize seedSites x = l
  induction l with
  | nil => simp
  | cons v l ih =>
    have := siteTree_leaves_le (siteOffset x v) (C.readout (wt v)) (siteDarts x v)
    rw [length_siteDarts] at this
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp] at ih ⊢
    omega

theorem facesFrom_items : ∀ (base : ℕ) (ds : List (Fin (board D x).dartCount)) (ts : List ETree),
    ((facesFrom C x wt base ds ts).1.flatMap fun f => f.2.1.flatten) =
      (ds.flatMap (faceWalk x)).flatMap (dartItems x)
  | _, [], _ => by simp [facesFrom]
  | base, d :: ds, ts => by
    simp only [facesFrom, List.flatMap_cons, facesFrom_items _ ds [], List.flatMap_append]
    simp [List.flatMap_def, Function.comp_def]

theorem entrance_allItems :
    (entranceAt C x wt).allItems = ((faceStarts x).flatMap (faceWalk x)).flatMap (dartItems x) :=
  facesFrom_items x C wt 0 (faceStarts x) (outerTree C x wt)

/-- **The darts of the walks of the unshaded faces are unshaded.** -/
theorem icol_of_mem_walks (d : IDart x) (hd : d ∈ (faceStarts x).flatMap (faceWalk x)) : icol x d = false :=
  unshaded_of_mem_walks x hd

/-- **The nodes of the items of the darts of the walks lie in the program.** -/
theorem walk_item_node_lt (d : IDart x) (hd : d ∈ (faceStarts x).flatMap (faceWalk x)) (it : RItem)
    (hit : it ∈ dartItems x d) : it.node < blocksTotal x := by
  obtain ⟨_, h2, h3, -⟩ := dartItems_spec x d (icol_of_mem_walks x d hd) it hit
  have := siteOffset_add_le x (ihost x d)
  unfold nodesPerSite at this
  omega

theorem items_unique {d d' : IDart x} (hd : icol x d = false) (hd' : icol x d' = false) {it it' : RItem}
    (hit : it ∈ dartItems x d) (hit' : it' ∈ dartItems x d') (hk : it.key = it'.key) (hs : it.side = it'.side) :
    d = d' := by
  obtain ⟨a1, a2, -, a4, a5, a6⟩ := dartItems_spec x d hd it hit
  obtain ⟨b1, b2, -, b4, b5, b6⟩ := dartItems_spec x d' hd' it' hit'
  have hv : ihost x d = ihost x d' :=
    site_eq_of_key x (w := ihost x d') a1 a2 (by rw [hk]; exact b1) (by rw [hk]; exact b2)
  refine sectorIndex_inj x hd hd' hv ?_
  rw [hv] at a4 a5 a6
  cases h : it.side with
  | none => have := (a5 h).1; have := (b5 (hs.symm.trans h)).1; omega
  | some b =>
    cases b with
    | false => have := (a6 h).2; have := (b6 (hs.symm.trans h)).2; omega
    | true => have := (a4 h).2; have := (b4 (hs.symm.trans h)).2; omega

/-- **The items of `D₀` are keyed**: each names a crossing or a readout leaf of the trees, and no two items have the
same key and side. -/
theorem entrance_itemsKeyed : (entranceAt C x wt).ItemsKeyed := by
  refine ⟨?_, ?_⟩
  · rw [entrance_allItems, List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun d _ => nodup_sectorItems _ _ _, ?_⟩
    refine (nodup_flatten_faceWalks x).pairwise_of_forall_ne fun d hd d' hd' hne => ?_
    rw [Function.onFun, List.disjoint_iff_ne]
    rintro a ha b hb rfl
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    obtain ⟨it', hit', he⟩ := List.mem_map.mp hb
    simp only [Prod.mk.injEq] at he
    exact hne (items_unique x (icol_of_mem_walks x d hd) (icol_of_mem_walks x d' hd') hit hit' he.1.symm
      he.2.symm)
  · intro it h
    rw [entrance_allItems] at h
    obtain ⟨d, hd, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, _, h4, h5, h6⟩ := dartItems_spec x d (icol_of_mem_walks x d hd) it hit
    have hT : siteTree (siteOffset x (ihost x d)) (C.readout (wt (ihost x d))) (siteDarts x (ihost x d)) ∈
        (entranceAt C x wt).trees := by
      rw [entrance_trees]; exact List.mem_map_of_mem (mem_seedSites x _)
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · unfold Record.crossingKeys
      refine List.mem_flatMap.mpr ⟨_, hT, ?_⟩
      cases hside : it.side with
      | none => rw [hside] at hs; simp at hs
      | some b =>
        cases b with
        | false =>
          obtain ⟨e1, e2⟩ := h6 hside
          rw [e2]; exact siteTree_crossingKeys _ _ _ _ (by omega) (by rw [length_siteDarts]; omega)
        | true =>
          obtain ⟨e1, e2⟩ := h4 hside
          have := sectorIndex_lt x d (icol_of_mem_walks x d hd)
          rw [e2]; exact siteTree_crossingKeys _ _ _ _ e1 (by rw [length_siteDarts]; omega)
    · unfold Record.readoutKeys
      refine List.mem_flatMap.mpr ⟨_, hT, ?_⟩
      rw [(h5 hs).2]
      exact siteTree_readoutKeys _ _ _

theorem siteTree_readoutKeys_eq (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).readoutKeys = [o] := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | b :: c :: cs =>
    simp only [siteTree, RTree.readoutKeys, RForest.readoutKeys_ofList, List.flatMap_append]
    have : ∀ l : List (ℕ × ℕ), l.flatMap (fun p => RTree.readoutKeys
        (RTree.crossing (o + p.2) (o + p.2) true (.corner (p.1 + 2)))) = [] := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [RTree.readoutKeys]
    simp [List.flatMap_map, RTree.readoutKeys]

theorem readouts_map {α : Type} (l : List α) (f g : α → ℕ) (h : α → List ℕ) :
    ((l.map fun v => siteTree (f v) (g v) (h v)).map RTree.readouts).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, RTree.readouts, siteTree_readoutKeys_eq,
      List.length_nil]
    omega

/-- **One readout leaf for each vertex of `D₀`, and `2|E|` darts**: `4 · readouts + darts = 4|V| + 2|E|`. -/
theorem entrance_readouts_count :
    4 * (entranceAt C x wt).treeReadouts + (entranceAt C x wt).graph.count ≤ 4 * vertices D x + 2 * edges D x := by
  unfold Record.treeReadouts
  rw [entrance_trees, readouts_map, length_seedSites, entrance_graph, count_dartCode]

/-! ## The keys of the trees -/

theorem RForest.keys_ofList : ∀ ts : List RTree, (RForest.ofList ts).keys = ts.flatMap RTree.keys
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.keys, RForest.keys_ofList ts]

theorem flatMap_zipIdx_keys (o : ℕ) : ∀ (l : List ℕ) (k : ℕ),
    ((l.zipIdx k).flatMap fun p => [o + p.2]) = (List.range' k l.length).map (o + ·)
  | [], _ => rfl
  | a :: l, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, flatMap_zipIdx_keys o l (k + 1)]
    simp [List.range'_succ]

/-- **The keys of the tree of a site**: distinct, in the block of its readout and its crossings. -/
theorem siteTree_keys (o k : ℕ) (bs : List ℕ) (h : 1 ≤ bs.length) :
    (siteTree o k bs).keys.Nodup ∧ ∀ κ ∈ (siteTree o k bs).keys, o ≤ κ ∧ κ < o + bs.length := by
  match bs with
  | [] => simp at h
  | [_] => simp [siteTree, RTree.keys]
  | b :: c :: cs =>
    simp only [siteTree, RTree.keys, RForest.keys_ofList, List.flatMap_append, List.flatMap_map]
    rw [flatMap_zipIdx_keys]
    simp only [List.flatMap_cons, List.flatMap_nil, RTree.keys, List.append_nil]
    refine ⟨List.nodup_append.mpr ⟨(List.nodup_range').map (fun a b h => by simpa using h),
      List.nodup_singleton _, fun a ha b hb hab => ?_⟩, fun κ hκ => ?_⟩
    · simp only [List.mem_map, List.mem_range'_1, List.mem_singleton] at ha hb
      obtain ⟨y, hy, rfl⟩ := ha; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range'_1, List.mem_singleton] at hκ
      rcases hκ with ⟨y, hy, rfl⟩ | rfl
      · simp at hy ⊢; omega
      · simp

/-- **The keys of the trees of `D₀` are distinct.** -/
theorem entrance_keysNodup : ((entranceAt C x wt).rtrees.flatMap RTree.keys).Nodup := by
  have e : (entranceAt C x wt).rtrees = (seedSites x).map fun v =>
      siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v) := by
    unfold Record.rtrees
    rw [entrance_vertexTrees, entrance_stretches]
    simp [Function.comp_def]
  rw [e, List.flatMap_map]
  refine List.nodup_flatMap.mpr ⟨fun v _ => (siteTree_keys _ _ _ (by
    rw [length_siteDarts]; exact halfDegree_pos x v)).1, ?_⟩
  refine (seedSites_nodup x).pairwise_of_forall_ne fun v _ w _ hne => ?_
  rw [Function.onFun, List.disjoint_iff_ne]
  rintro a ha b hb rfl
  have h1 := (siteTree_keys _ _ _ (by rw [length_siteDarts]; exact halfDegree_pos x v)).2 a ha
  have h2 := (siteTree_keys _ _ _ (by rw [length_siteDarts]; exact halfDegree_pos x w)).2 a hb
  rw [length_siteDarts] at h1 h2
  rcases siteOffset_disjoint x hne with h | h <;> unfold nodesPerSite at h <;> omega

/-! ## The items of the readings are items of the trees -/

theorem RForest.ritems_ofList : ∀ ts : List RTree, (RForest.ofList ts).ritems = ts.flatMap RTree.ritems
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.ritems, RForest.ritems_ofList ts]

theorem siteTree_ritems (o k : ℕ) (bs : List ℕ) (hb : 1 ≤ bs.length) :
    RItem.mk o none o ∈ (siteTree o k bs).ritems ∧ ∀ j, 1 ≤ j → j < bs.length →
      RItem.mk (o + j) (some false) (o + j) ∈ (siteTree o k bs).ritems ∧
        RItem.mk (o + j) (some true) (o + j) ∈ (siteTree o k bs).ritems := by
  match bs with
  | [] => simp at hb
  | [_] => exact ⟨by simp [siteTree, RTree.ritems], fun j h1 h2 => by simp at h2; omega⟩
  | b :: c :: cs =>
    simp only [siteTree, RTree.ritems, RForest.ritems_ofList, List.flatMap_append, List.mem_append]
    refine ⟨Or.inr (by simp [RTree.ritems]), fun j h1 h2 => ?_⟩
    have hj : j ∈ ((c :: cs).zipIdx 1).map Prod.snd := by
      rw [map_snd_zipIdx, List.mem_range'_1]; simp at h2 ⊢; omega
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    constructor <;> left <;> refine List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hp, ?_⟩ <;>
      simp [RTree.ritems]

theorem ritems_map {α : Type} (l : List α) (f g : α → ℕ) (h : α → List ℕ) (a : α) (ha : a ∈ l) (it : RItem)
    (hit : it ∈ (siteTree (f a) (g a) (h a)).ritems) :
    it ∈ (l.map fun v => siteTree (f v) (g v) (h v)).flatMap RTree.ritems :=
  List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem ha, hit⟩

/-- **The items of the readings of `D₀` are items of its trees.** -/
theorem entrance_itemsOfTrees : ∀ it ∈ (entranceAt C x wt).allItems,
    it ∈ (entranceAt C x wt).rtrees.flatMap RTree.ritems := by
  have e : (entranceAt C x wt).rtrees = (seedSites x).map fun v =>
      siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v) := by
    unfold Record.rtrees
    rw [entrance_vertexTrees, entrance_stretches]
    simp [Function.comp_def]
  rw [e, entrance_allItems]
  intro it hit
  obtain ⟨d, hd, hit⟩ := List.mem_flatMap.mp hit
  have hlt := sectorIndex_lt x d (icol_of_mem_walks x d hd)
  have hpos := halfDegree_pos x (ihost x d)
  have hb : 1 ≤ (siteDarts x (ihost x d)).length := by rw [length_siteDarts]; exact hpos
  obtain ⟨r0, r1⟩ := siteTree_ritems (siteOffset x (ihost x d)) (C.readout (wt (ihost x d))) _ hb
  refine ritems_map _ _ _ _ (ihost x d) (mem_seedSites x _) it ?_
  unfold dartItems at hit
  rw [dartSite_eq, mem_sectorItems] at hit
  rw [length_siteDarts] at r1
  rcases hit with ⟨h1, rfl⟩ | ⟨_, rfl⟩ | ⟨h1, rfl⟩
  · exact (r1 _ h1 hlt).2
  · exact r0
  · exact (r1 _ (by omega) h1).1

/-- **The sizes of the record of `D₀`** (the size conjuncts of `Holds`): at most `2|G|` tree leaves and at most `2|E|`
darts. -/
theorem entrance_holds_sizes :
    (entranceAt C x wt).treeLeaves ≤ 2 * gsize D x ∧ (entranceAt C x wt).graph.count ≤ 2 * edges D x := by
  refine ⟨?_, ?_⟩
  · have := entrance_treeLeaves_le x C wt
    unfold gsize; omega
  · rw [entrance_graph, count_dartCode]

end Instance

end SymPlGH.Paper.Section14Record
