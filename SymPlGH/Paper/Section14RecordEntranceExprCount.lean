module

public import SymPlGH.Paper.Section14RecordEntranceRunInvPairs

/-!
# The expression nodes of the record of `D₀` (Lemma 14.23, Table 17, the entrance row)

The expressions of the record `entranceAt` of the diagram `D₀` have exactly `6|E| + |E|/2 + 3|V₂| - F` nodes, `F` the
number of unshaded faces and `|V₂|` the number of vertices of half-degree at least two (`entrance_exprNodes_add`):

* the sector of a corner has `1` node at a vertex of half-degree one, and at a vertex of half-degree `m ≥ 2` the
  sectors have `1, 2, …, 2, 5` nodes, `2m + 2` in all (`sum_range_sectorSize`);
* every unshaded dart is the sector of exactly one corner (`sum_unshaded_dartTree_size`);
* a pair of sectors adds `7` nodes and the juxtapositions of a face of `L` darts add `L/2 - 1` (`faceTree_size_add_one`);
* the walks of the unshaded faces cover the unshaded darts once each (`walks_toFinset`);
* the fixed scalars of the outer face are `|V| + |E|/2`.

With the plane Euler formula `V + F' = |E| + 2` for the plane map, where the vertices number at most `|V|` and the
faces at most `F` plus the shaded faces, at most `|E|/2`, the entrance writes fewer than `6|G|` expression nodes,
`|G| = |V| + |E|` (`entrance_exprNodes_lt_gsize`). It also writes fewer than `8|E|` (`entrance_exprNodes_lt`) and at
least `6|E| + 3|V₂|` (`entrance_exprNodes_ge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## The sizes of the sectors -/

/-- **The number of nodes of the sector** of the `k`-th unshaded corner of a vertex of half-degree `m`. -/
def sectorSize (m k : ℕ) : ℕ := if m = 1 then 1 else if k = 0 then 1 else if k + 1 < m then 2 else 5

/-- **The number of nodes of the sectors of a vertex** of half-degree `m`: `1` for `m = 1`, `2m + 2` for `m ≥ 2`. -/
def siteSectorNodes (m : ℕ) : ℕ := if m = 1 then 1 else 2 * m + 2

theorem sectorTreeN_size (C : EntranceCodes) (s : Bool) (key m o k : ℕ) :
    (sectorTreeN C s key m o k).size = sectorSize m k := by
  unfold sectorTreeN sectorSize
  split_ifs <;> simp [ETree.size]

theorem sum_range_sectorSize (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, sectorSize m k = siteSectorNodes m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have e : m = 1 := by omega
    subst e
    simp [sectorSize, siteSectorNodes]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have e1 : ∀ k ∈ Finset.range j, sectorSize (j + 1 + 1) (k + 1) = 2 := by
      intro k hk
      simp only [Finset.mem_range] at hk
      unfold sectorSize
      split_ifs <;> first | omega | contradiction
    rw [Finset.sum_congr rfl e1]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, sectorSize, siteSectorNodes]
    split_ifs <;> first | omega | contradiction

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)

theorem dartTree_size (d : IDart x) :
    (dartTree C x wt d).size = sectorSize (halfDegree x (ihost x d)) (sectorIndex x d) := by
  unfold dartTree sectorTree
  rw [sectorTreeN_size]
  rfl

theorem pairTree_size (dR dL : IDart x) :
    (pairTree C x wt dR dL).size = (dartTree C x wt dR).size + (dartTree C x wt dL).size + 7 := by
  simp only [pairTree, pairTreeN, ETree.size]
  omega

/-! ## Every unshaded dart is the sector of one corner -/

/-- The unshaded darts. -/
def unshadedDarts : Finset (IDart x) := Finset.univ.filter fun d => icol x d = false

theorem card_unshadedDarts : (unshadedDarts x).card = edges D x := card_unshaded x

theorem sum_univ_sites (f : PublicExteriorSite (seedGraph x) → ℕ) :
    ∑ v, f v = ((seedSites x).map f).sum := by
  classical
  rw [← List.sum_toFinset f (seedSites_nodup x)]
  congr 1
  ext v
  simp [mem_seedSites x v]

open Classical in
/-- **The sectors of a vertex** are the unshaded darts of the vertex, one for each index below its half-degree. -/
theorem image_sectorIndex (v : PublicExteriorSite (seedGraph x)) :
    ((unshadedDarts x).filter fun d => ihost x d = v).image (sectorIndex x) = Finset.range (halfDegree x v) ∧
      Set.InjOn (sectorIndex x) ↑((unshadedDarts x).filter fun d => ihost x d = v) := by
  have inj : ∀ u : PublicExteriorSite (seedGraph x),
      Set.InjOn (sectorIndex x) ↑((unshadedDarts x).filter fun d => ihost x d = u) := by
    intro u a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [unshadedDarts, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact sectorIndex_inj x ha.1 hb.1 (ha.2.trans hb.2.symm) hab
  have sub : ∀ u : PublicExteriorSite (seedGraph x),
      ((unshadedDarts x).filter fun d => ihost x d = u).image (sectorIndex x) ⊆ Finset.range (halfDegree x u) := by
    intro u k hk
    simp only [Finset.mem_image, unshadedDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨d, ⟨hd, hu⟩, rfl⟩ := hk
    have := sectorIndex_lt x d hd
    rw [hu] at this
    exact Finset.mem_range.mpr this
  have le : ∀ u : PublicExteriorSite (seedGraph x),
      ((unshadedDarts x).filter fun d => ihost x d = u).card ≤ halfDegree x u := by
    intro u
    rw [← Finset.card_image_of_injOn (inj u)]
    simpa using Finset.card_le_card (sub u)
  have tot : ∑ u, ((unshadedDarts x).filter fun d => ihost x d = u).card = ∑ u, halfDegree x u := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := ihost x) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      card_unshadedDarts, sum_univ_sites x, sum_halfDegree]
  have eq := (Finset.sum_eq_sum_iff_of_le fun u _ => le u).mp tot v (Finset.mem_univ v)
  refine ⟨Finset.eq_of_subset_of_card_le (sub v) ?_, inj v⟩
  rw [Finset.card_image_of_injOn (inj v), eq, Finset.card_range]

theorem sum_siteSectorNodes : ∀ l : List (PublicExteriorSite (seedGraph x)),
    (l.map fun v => siteSectorNodes (halfDegree x v)).sum + l.length =
      2 * (l.map (halfDegree x)).sum + 3 * (l.filter fun v => 2 ≤ halfDegree x v).length
  | [] => rfl
  | a :: l => by
    have ih := sum_siteSectorNodes l
    have ha := halfDegree_pos x a
    by_cases h : 2 ≤ halfDegree x a
    · have e : siteSectorNodes (halfDegree x a) = 2 * halfDegree x a + 2 := by
        unfold siteSectorNodes; split_ifs <;> omega
      rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, List.length_cons, e]
      omega
    · have e : siteSectorNodes (halfDegree x a) = 1 := by
        unfold siteSectorNodes; split_ifs <;> omega
      rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, List.length_cons, e]
      omega

/-- **The sectors of all corners have `2|E| + 3|V₂| - |V|` nodes.** -/
theorem sum_unshaded_dartTree_size :
    ∑ d ∈ unshadedDarts x, (dartTree C x wt d).size + vertices D x = 2 * edges D x + 3 * (sitesTwo x).length := by
  classical
  have h1 : ∑ d ∈ unshadedDarts x, (dartTree C x wt d).size =
      ∑ v, ∑ d ∈ (unshadedDarts x).filter (fun d => ihost x d = v), (dartTree C x wt d).size :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  have h2 : ∀ v, ∑ d ∈ (unshadedDarts x).filter (fun d => ihost x d = v), (dartTree C x wt d).size =
      siteSectorNodes (halfDegree x v) := by
    intro v
    obtain ⟨him, hinj⟩ := image_sectorIndex x v
    have e : ∀ d ∈ (unshadedDarts x).filter (fun d => ihost x d = v),
        (dartTree C x wt d).size = sectorSize (halfDegree x v) (sectorIndex x d) := by
      intro d hd
      simp only [Finset.mem_filter] at hd
      rw [dartTree_size, hd.2]
    rw [Finset.sum_congr rfl e, ← Finset.sum_image (f := sectorSize (halfDegree x v)) hinj, him,
      sum_range_sectorSize _ (halfDegree_pos x v)]
  rw [h1, Finset.sum_congr rfl fun v _ => h2 v, sum_univ_sites x, ← length_seedSites x, ← sum_halfDegree x]
  exact sum_siteSectorNodes x (seedSites x)

/-! ## The faces -/

theorem sum_pairTrees_add : ∀ l : List (IDart x), l.length % 2 = 0 →
    ((pairTrees C x wt l).map fun u => u.size + 1).sum = 4 * l.length + (l.map fun d => (dartTree C x wt d).size).sum
  | dR :: dL :: l, he => by
    simp only [List.length_cons] at he
    have := sum_pairTrees_add l (by omega)
    simp only [pairTrees, List.map_cons, List.sum_cons, List.length_cons, pairTree_size]
    omega
  | [], _ => by simp [pairTrees]
  | [_], he => by simp at he

theorem pairTrees_ne_nil (l : List (IDart x)) (h : 2 ≤ l.length) : pairTrees C x wt l ≠ [] := by
  match l, h with
  | _ :: _ :: _, _ => simp [pairTrees]

/-- **The content of a face of `L ≥ 2` darts, `L` even, has `4L - 1` nodes besides its sectors.** -/
theorem faceTree_size_add_one (d : IDart x) :
    (faceTree C x wt d).size + 1 = 4 * (faceWalk x d).length + ((faceWalk x d).map fun e => (dartTree C x wt e).size).sum := by
  have hev := even_period x d
  have hpos : 0 < Function.minimalPeriod (facePerm x) d :=
    Function.minimalPeriod_pos_of_mem_periodicPts ((facePerm x).injective.mem_periodicPts d)
  rw [← length_faceWalk] at hev hpos
  have hs := sum_pairTrees_add C x wt (faceWalk x d).reverse (by rw [List.length_reverse]; exact hev)
  rw [List.length_reverse, List.map_reverse, List.sum_reverse] at hs
  have hne := pairTrees_ne_nil C x wt (faceWalk x d).reverse (by rw [List.length_reverse]; omega)
  unfold faceTree juxtAll
  cases hp : pairTrees C x wt (faceWalk x d).reverse with
  | nil => exact absurd hp hne
  | cons t ts =>
    rw [size_foldl_juxt]
    rw [hp] at hs
    simp only [List.map_cons, List.sum_cons] at hs
    omega

theorem mem_walks_iff (d : IDart x) : d ∈ (faceStarts x).flatMap (faceWalk x) ↔ icol x d = false := by
  constructor
  · exact unshaded_of_mem_walks x
  · intro hd
    obtain ⟨s, hs, hsd⟩ := exists_start x d
    rw [hd] at hs
    refine List.mem_flatMap.mpr ⟨s, ?_, ?_⟩
    · rw [faceStarts_eq, mem_starts]; exact hs
    · rw [faceWalk_eq, mem_orbitList]; exact hsd

/-- **The walks of the unshaded faces cover the unshaded darts once each.** -/
theorem walks_toFinset : ((faceStarts x).flatMap (faceWalk x)).toFinset = unshadedDarts x := by
  ext d
  rw [List.mem_toFinset, mem_walks_iff]
  simp [unshadedDarts]

theorem length_walks : ((faceStarts x).flatMap (faceWalk x)).length = edges D x := by
  rw [← List.toFinset_card_of_nodup (nodup_flatten_faceWalks x), walks_toFinset, card_unshadedDarts]

theorem faceStarts_ne_nil : faceStarts x ≠ [] := by
  intro h
  have hpos := edges_pos x
  rw [← length_walks, h] at hpos
  simp at hpos

/-- The faces written with the content of their pairs. -/
theorem length_facesFrom_nil : ∀ (base : ℕ) (ds : List (IDart x)),
    (facesFrom C x wt base ds []).2.length = (ds.map fun d => (faceTree C x wt d).size).sum
  | _, [] => by simp [facesFrom]
  | base, d :: ds => by
    simp only [facesFrom, List.length_append, ETree.length_emit, List.headD_nil, List.map_cons, List.sum_cons]
    rw [length_facesFrom_nil]

theorem sum_faceTree_add :
    ((faceStarts x).map fun d => (faceTree C x wt d).size).sum + (faceStarts x).length =
      4 * edges D x + ∑ d ∈ unshadedDarts x, (dartTree C x wt d).size := by
  have h : ∀ ds : List (IDart x), ((ds.map fun d => (faceTree C x wt d).size).sum + ds.length =
      4 * (ds.flatMap (faceWalk x)).length +
        ((ds.flatMap (faceWalk x)).map fun e => (dartTree C x wt e).size).sum) := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have := faceTree_size_add_one C x wt d
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons, List.length_append,
        List.map_append, List.sum_append]
      omega
  rw [h, length_walks, ← walks_toFinset, List.sum_toFinset _ (nodup_flatten_faceWalks x)]

/-- **The exact count of the expression nodes of the entrance**: with `F` the number of unshaded faces,
`exprNodes + F = 6|E| + |E|/2 + 3|V₂|`. -/
theorem entrance_exprNodes_add :
    (entranceAt C x wt).exprNodes + (faceStarts x).length =
      6 * edges D x + edges D x / 2 + 3 * (sitesTwo x).length := by
  have hsum := sum_faceTree_add C x wt
  have hsec := sum_unshaded_dartTree_size C x wt
  have hsc := length_entranceScalars C x wt
  unfold Record.exprNodes
  rw [entrance_exprs]
  have hne := faceStarts_ne_nil x
  unfold outerTree
  cases hf : faceStarts x with
  | nil => exact absurd hf hne
  | cons d ds =>
    rw [hf] at hsum
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
    simp only [facesFrom, List.length_append, ETree.length_emit, List.headD_cons, length_facesFrom_nil,
      size_withScalars, List.length_cons]
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    omega

/-- At most half of the half-degrees belong to vertices of half-degree at least two: `2|V₂| ≤ |E|`. -/
theorem two_mul_sitesTwo_le : 2 * (sitesTwo x).length ≤ edges D x := by
  rw [← sum_halfDegree x]
  unfold sitesTwo
  induction seedSites x with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega

/-- Every unshaded face has at least two darts: `2F ≤ |E|`. -/
theorem two_mul_faceStarts_le : 2 * (faceStarts x).length ≤ edges D x := by
  rw [← length_walks x]
  have : ∀ ds : List (IDart x), 2 * ds.length ≤ (ds.flatMap (faceWalk x)).length := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hev := even_period x d
      have hpos : 0 < Function.minimalPeriod (facePerm x) d :=
        Function.minimalPeriod_pos_of_mem_periodicPts ((facePerm x).injective.mem_periodicPts d)
      rw [← length_faceWalk] at hev hpos
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  exact this _

/-- **The entrance writes fewer than `8|E|` expression nodes** (Table 17, the entrance row). -/
theorem entrance_exprNodes_lt : (entranceAt C x wt).exprNodes < 8 * edges D x := by
  have h := entrance_exprNodes_add C x wt
  have h2 := two_mul_sitesTwo_le x
  have hF : 0 < (faceStarts x).length := List.length_pos_iff.mpr (faceStarts_ne_nil x)
  have hE := even_edges x
  obtain ⟨k, hk⟩ := hE
  omega

/-- **The entrance writes at least `6|E| + 3|V₂|` expression nodes.** -/
theorem entrance_exprNodes_ge : 6 * edges D x + 3 * (sitesTwo x).length ≤ (entranceAt C x wt).exprNodes := by
  have h := entrance_exprNodes_add C x wt
  have h2 := two_mul_faceStarts_le x
  omega

/-! ## Fewer than `6|G|` expression nodes, by the plane Euler formula -/

/-- **The Euler formula of the plane map of an instance**: `V + F = E + 2` for the vertices and faces of the map. -/
theorem board_euler : (board D x).vertexCount + (board D x).faceCount = edges D x + 2 := by
  have h : ((board D x).vertexCount : ℤ) + (board D x).faceCount - (board D x).edgeCount = 2 :=
    x.val.property.1.2.2.2
  have he : (board D x).edgeCount = edges D x := by
    unfold MapCode.edgeCount
    rw [dartCount_publicBlockFaceMap]
    simp [edges]
  rw [he] at h
  omega

theorem isOrbitMin_rot {a : IDart x} (ha : MapCode.isOrbitMin (board D x).rotation a = true) :
    ∀ b, (rotP x).SameCycle a b → a ≤ b :=
  (Permutation.isOrbitMin_iff_sameCycle_min (rotP x) (board D x).rotation (fun _ => rfl) a).mp ha

theorem isOrbitMin_face {a : IDart x} (ha : MapCode.isOrbitMin (board D x).faceRotation a = true) :
    ∀ b, (facePerm x).SameCycle a b → a ≤ b := by
  refine (Permutation.isOrbitMin_iff_sameCycle_min (facePerm x) (board D x).faceRotation (fun d => ?_) a).mp ha
  rw [facePerm_eq, Equiv.Perm.mul_apply, rotP_apply, pairP_apply]
  rfl

/-- **The vertices of the plane map are at most the sites**: an orbit of the rotation is a site. -/
theorem vertexCount_le : (board D x).vertexCount ≤ vertices D x := by
  classical
  have hc : (Finset.univ : Finset (PublicExteriorSite (seedGraph x))).card = vertices D x := by
    simp [vertices, seedGraph, Finset.card_univ, Fintype.card_sum]
  rw [← hc]
  unfold MapCode.vertexCount MapCode.countOrbits
  refine Finset.card_le_card_of_injOn (ihost x) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_filter] at ha hb
  have hs : (rotP x).SameCycle a b := (sameCycle_rotP x a b).mpr hab
  exact le_antisymm (isOrbitMin_rot x ha.2 b hs) (isOrbitMin_rot x hb.2 a hs.symm)

/-- **The faces of the plane map are at most the first darts of the unshaded and of the shaded faces.** -/
theorem faceCount_le : (board D x).faceCount ≤ (faceStarts x).length + (starts x true).length := by
  classical
  let φ : IDart x → IDart x := fun d => Classical.choose (exists_start x d)
  have hφ : ∀ d, IsStart x (icol x d) (φ d) ∧ (facePerm x).SameCycle (φ d) d := fun d =>
    Classical.choose_spec (exists_start x d)
  have hu : ((starts x false).toFinset ∪ (starts x true).toFinset).card ≤
      (faceStarts x).length + (starts x true).length := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [List.toFinset_card_of_nodup (starts_nodup x false), List.toFinset_card_of_nodup (starts_nodup x true),
      faceStarts_eq]
  refine le_trans ?_ hu
  unfold MapCode.faceCount MapCode.countOrbits
  refine Finset.card_le_card_of_injOn φ (fun d _ => ?_) ?_
  · rw [Finset.mem_coe, Finset.mem_union, List.mem_toFinset, List.mem_toFinset, mem_starts, mem_starts]
    cases h : icol x d
    · left; have := (hφ d).1; rwa [h] at this
    · right; have := (hφ d).1; rwa [h] at this
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hs : (facePerm x).SameCycle a b := ((hφ a).2.symm.trans (hab ▸ (hφ b).2))
    exact le_antisymm (isOrbitMin_face x ha.2 b hs) (isOrbitMin_face x hb.2 a hs.symm)

/-- **The shaded faces are at most `|E|/2`**: their first darts are shaded darts of the left shore. -/
theorem two_mul_shadedStarts_le : 2 * (starts x true).length ≤ edges D x := by
  classical
  rw [← two_mul_card_shoreColour x false, ← List.toFinset_card_of_nodup (starts_nodup x true)]
  refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun d hd => ?_)
  rw [List.mem_toFinset, mem_starts] at hd
  obtain ⟨hc, hl, -⟩ := hd
  simp only [shoreColour, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, hc⟩
  unfold AtLeft at hl
  cases h : publicBlockFaceHost (seedGraph x) d <;> simp_all

theorem sitesTwo_le_vertices : (sitesTwo x).length ≤ vertices D x := by
  rw [← length_seedSites x]
  exact List.length_filter_le _ _

/-- **The entrance writes fewer than `6|G|` expression nodes** (Table 17 and Lemma 14.23), `|G| = |V| + |E|`. -/
theorem entrance_exprNodes_lt_gsize : (entranceAt C x wt).exprNodes < 6 * gsize D x := by
  have h := entrance_exprNodes_add C x wt
  have he := board_euler x
  have hv := vertexCount_le x
  have hf := faceCount_le x
  have hb := two_mul_shadedStarts_le x
  have ht := sitesTwo_le_vertices x
  obtain ⟨k, hk⟩ := even_edges x
  unfold gsize
  omega

/-- **The expression nodes of the entrance** (Table 17, the entrance row; Lemma 14.23): the exact count
`exprNodes + F = 6|E| + |E|/2 + 3|V₂|`, `F` the number of unshaded faces; fewer than `6|G|`; fewer than `8|E|`; at least
`6|E| + 3|V₂|`. -/
theorem entrance_exprNodes_counts (w : Bool → List ℕ → ℕ → ℕ) :
    (entrance C x w).exprNodes + (faceStarts x).length = 6 * edges D x + edges D x / 2 + 3 * (sitesTwo x).length ∧
      (entrance C x w).exprNodes < 6 * gsize D x ∧ (entrance C x w).exprNodes < 8 * edges D x ∧
      6 * edges D x + 3 * (sitesTwo x).length ≤ (entrance C x w).exprNodes :=
  ⟨entrance_exprNodes_add C x (siteWeight x w), entrance_exprNodes_lt_gsize C x (siteWeight x w),
    entrance_exprNodes_lt C x (siteWeight x w), entrance_exprNodes_ge C x (siteWeight x w)⟩

end Instance

end SymPlGH.Paper.Section14Record
