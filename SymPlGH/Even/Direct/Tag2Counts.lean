module

public import SymPlGH.Even.Direct.Leaf.LeafWrittenGrafts
public import SymPlGH.Even.Direct.Tag2Material

/-!
# The counts of a state written with detached COPY nodes

Lemmas 14.9, 14.22 and 14.23 (the count). After the
black leaf petal the state writes the live map with detached COPY nodes and grafted decoders (`WrittenGrafts`). Its
physical nodes are those of a written state, a COPY node per detached node and, per grafted decoder, its strips and
itself (`WrittenGrafts.physNodeCount_eq`); its decoders are the fringe leaves and the grafted decoders
(`WrittenGrafts.decoderNodeCount_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A grafted decoder has one physical node per link plus one. -/
theorem nodeSum_physNode_graft (g : GraftedDecoder) (h : g.decoder ∈ T.decoders g.shore) :
    nodeSum (indic T.physNode) (GraftedDecoder.nodes T g) = g.links.length + 1 := by
  unfold GraftedDecoder.nodes
  rw [nodeSum_append, T.nodeSum_physNode_linkNodes, nodeSum_cons, nodeSum_nil]
  simp [indic, T.physNode_decoder _ _ _ _ h]

/-- A grafted decoder has one decoder node. -/
theorem nodeSum_decNode_graft (g : GraftedDecoder) (h : g.decoder ∈ T.decoders g.shore) :
    nodeSum (indic T.decNode) (GraftedDecoder.nodes T g) = 1 := by
  have dec : T.decNode (decoderNode g.decoder g.input (linkEnd g.root g.links)) = true := by
    cases hs : g.shore <;> rw [hs] at h <;> simp [decNode, decoderNode, h]
  have links : nodeSum (indic T.decNode) (linkNodes (T.strip g.shore) g.root g.links) = 0 :=
    nodeSum_eq_zero _ _ fun v hv => by simp [indic, T.decNode_linkNodes _ _ _ v hv]
  unfold GraftedDecoder.nodes
  rw [nodeSum_append, links, nodeSum_cons, nodeSum_nil]
  simp [indic, dec]

/-- **The physical nodes of a state written with detached COPY nodes**: a corner per black dart, a COPY node per vertex
and per detached node, a strip per link of a stem, per fringe leaf its decoder, its strips and its corner, and per
grafted decoder its strips and itself. -/
theorem WrittenGrafts.physNodeCount_eq {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {grafts : List GraftedDecoder} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenGrafts T M m hostIn legs detached grafts physical old root stem fringe)
    (oldP : ∀ v ∈ old, T.physNode v = false) :
    T.physNodeCount m = M.blackDarts.length + M.vertexReps.length + detached.length + stemTotal M stem +
      leafTotal M fringe (· + 2) + (grafts.map fun g => g.links.length + 1).sum := by
  rw [T.physNodeCount_eq, nodeSum_perm _ W.nodes]
  simp only [nodeSum_append]
  have hc : nodeSum (indic T.physNode) (M.corners T.L hostIn) = M.blackDarts.length := by
    rw [nodeSum_const _ 1 _ fun v hv => ?_]
    · simp [LiveMap.corners]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      simp [indic, cornerLabel_eq, T.physNode_corner]
  have hk : nodeSum (indic T.physNode) (M.copies T.L legs) = M.vertexReps.length := by
    rw [nodeSum_const _ 1 _ fun v hv => ?_]
    · simp [LiveMap.copies]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      simp [indic, T.physNode_copy]
  have hdt : nodeSum (indic T.physNode) (detached.map (copyNode T.L)) = detached.length := by
    rw [nodeSum_const _ 1 _ fun v hv => ?_]
    · simp
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hv
      simp [indic, T.physNode_copy]
  have hp₁ : nodeSum (indic T.physNode) (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) =
      stemTotal M stem + leafTotal M fringe (· + 2) := by
    rw [nodeSum_flatMap]
    unfold stemTotal leafTotal
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    rw [nodeSum_append, T.nodeSum_physNode_linkNodes, nodeSum_flatMap]
    congr 1
    congr 1
    refine List.map_congr_left fun f hf => ?_
    exact T.nodeSum_physNode_leaf f (W.leaves k hk f hf).1
  have hp₂ : nodeSum (indic T.physNode) (grafts.flatMap (GraftedDecoder.nodes T)) =
      (grafts.map fun g => g.links.length + 1).sum := by
    rw [nodeSum_flatMap]
    congr 1
    exact List.map_congr_left fun g hg => T.nodeSum_physNode_graft g (W.graftWords g hg).1
  have hp : nodeSum (indic T.physNode) physical = stemTotal M stem + leafTotal M fringe (· + 2) +
      (grafts.map fun g => g.links.length + 1).sum := by
    rw [nodeSum_perm _ W.phys, nodeSum_append, hp₁, hp₂]
  have ho : nodeSum (indic T.physNode) old = 0 := nodeSum_eq_zero _ _ fun v hv => by simp [indic, oldP v hv]
  omega

/-- **The decoders of a state written with detached COPY nodes** are its fringe leaves and its grafted decoders. -/
theorem WrittenGrafts.decoderNodeCount_eq {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {grafts : List GraftedDecoder} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenGrafts T M m hostIn legs detached grafts physical old root stem fringe)
    (oldP : ∀ v ∈ old, T.physNode v = false) :
    T.decoderNodeCount m = leafTotal M fringe (fun _ => 1) + grafts.length := by
  rw [T.decoderNodeCount_eq, nodeSum_perm _ W.nodes]
  simp only [nodeSum_append]
  have hc : nodeSum (indic T.decNode) (M.corners T.L hostIn) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    simp [indic, cornerLabel_eq, T.decNode_corner]
  have hk : nodeSum (indic T.decNode) (M.copies T.L legs) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    simp [indic, T.decNode_copy]
  have hdt : nodeSum (indic T.decNode) (detached.map (copyNode T.L)) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hv
    simp [indic, T.decNode_copy]
  have hp₁ : nodeSum (indic T.decNode) (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) =
      leafTotal M fringe (fun _ => 1) := by
    rw [nodeSum_flatMap]
    unfold leafTotal
    congr 1
    refine List.map_congr_left fun k hk => ?_
    rw [nodeSum_append, nodeSum_eq_zero _ _ fun v hv => by simp [indic, T.decNode_linkNodes _ _ _ v hv],
      nodeSum_flatMap, Nat.zero_add]
    congr 1
    refine List.map_congr_left fun f hf => ?_
    exact T.nodeSum_decNode_leaf f (W.leaves k hk f hf).1
  have hp₂ : nodeSum (indic T.decNode) (grafts.flatMap (GraftedDecoder.nodes T)) = grafts.length := by
    rw [nodeSum_flatMap, List.map_congr_left fun g hg => T.nodeSum_decNode_graft g (W.graftWords g hg).1,
      sum_map_one]
  have hp : nodeSum (indic T.decNode) physical = leafTotal M fringe (fun _ => 1) + grafts.length := by
    rw [nodeSum_perm _ W.phys, nodeSum_append, hp₁, hp₂]
  have ho : nodeSum (indic T.decNode) old = 0 := nodeSum_eq_zero _ _ fun v hv => by
    have := T.indic_decNode_le v
    have h0 : indic T.physNode v = 0 := by simp [indic, oldP v hv]
    omega
  omega

end ReplayTable

/-! ## The grafted decoders of the sweeps -/

/-- Moving a host path keeps the shores and the lengths of the chains of its leaves. -/
theorem shiftPath_map_shoreLinks (h : ℕ) : ∀ (fs : List FringeLeaf) (a : ℕ),
    (shiftPath a h fs).map (fun f => (f.shore, f.links.length)) = fs.map fun f => (f.shore, f.links.length)
  | [], _ => rfl
  | [_], _ => rfl
  | f :: g :: rest, a => by
      rw [show shiftPath a h (f :: g :: rest) = { f with hostIn := a } :: shiftPath g.hostIn h (g :: rest) from rfl,
        List.map_cons, shiftPath_map_shoreLinks h (g :: rest) g.hostIn]
      rfl

/-- A sum read off the shores and the chain lengths of the leaves is kept by renaming the old ribbons of the leaves
and moving the path. -/
theorem sum_shiftRename (F : Bool → ℕ → ℕ) (σ : ℕ → ℕ) (a h : ℕ) (fs : List FringeLeaf) :
    ((shiftPath a h (fs.map (renameLeaf σ))).map fun f => F f.shore f.links.length).sum =
      (fs.map fun f => F f.shore f.links.length).sum := by
  have e := shiftPath_map_shoreLinks h (fs.map (renameLeaf σ)) a
  have e₁ : ((shiftPath a h (fs.map (renameLeaf σ))).map fun f => F f.shore f.links.length) =
      ((shiftPath a h (fs.map (renameLeaf σ))).map fun f => (f.shore, f.links.length)).map fun p => F p.1 p.2 := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e]
  simp [List.map_map, Function.comp_def, renameLeaf]

/-- **The decoders grafted onto the COPY node of the leaf by the sweep** are at most the leaves of the other shore, each
with a chain of at most two more strips. -/
theorem sweepGraftsV_counts (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (y vIn : ℕ),
    (sweepGraftsV s base n k fs y vIn).length ≤ (fs.map fun f => if f.shore = s then 0 else 1).sum ∧
      ((sweepGraftsV s base n k fs y vIn).map fun g => g.links.length + 1).sum ≤
        (fs.map fun f => if f.shore = s then 0 else f.links.length + 3).sum
  | 0, _, _, _, _ => by simp [sweepGraftsV]
  | _ + 1, _, [], _, _ => by simp [sweepGraftsV]
  | n + 1, k, f :: rest, y, vIn => by
      by_cases hf : f.shore = s
      · obtain ⟨h₁, h₂⟩ := sweepGraftsV_counts s base n (k + 1) rest y vIn
        simp only [sweepGraftsV, hf, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · obtain ⟨h₁, h₂⟩ := sweepGraftsV_counts s base n (k + 2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) (sweepName base (k + 1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
        have e₁ : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => if f.shore = s then 0 else 1).sum = (rest.map fun f => if f.shore = s then 0 else 1).sum :=
          sum_shiftRename (fun t _ => if t = s then 0 else 1) _ _ _ rest
        have e₂ : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => if f.shore = s then 0 else f.links.length + 3).sum =
            (rest.map fun f => if f.shore = s then 0 else f.links.length + 3).sum :=
          sum_shiftRename (fun t l => if t = s then 0 else l + 3) _ _ _ rest
        have hl : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).links.length ≤
            f.links.length + 1 :=
          length_passLinks_le rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        simp only [sweepGraftsV, hf, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons, graftOf,
          length_revLinks, List.length_append]
        simp only [List.length_nil] at *
        omega

/-- **The decoders grafted onto the COPY node of the hub of a digon by the sweep** are at most the leaves of the shore
of the hub, each with a chain of one more strip. -/
theorem sweepGraftsU_counts (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (y : ℕ),
    (sweepGraftsU s base n k fs y).length ≤ (fs.map fun f => if f.shore = s then 1 else 0).sum ∧
      ((sweepGraftsU s base n k fs y).map fun g => g.links.length + 1).sum ≤
        (fs.map fun f => if f.shore = s then f.links.length + 2 else 0).sum
  | 0, _, _, _ => by simp [sweepGraftsU]
  | _ + 1, _, [], _ => by simp [sweepGraftsU]
  | n + 1, k, f :: rest, y => by
      by_cases hf : f.shore = s
      · obtain ⟨h₁, h₂⟩ := sweepGraftsU_counts s base n (k + 1) rest (sweepName base k 0)
        simp only [sweepGraftsU, hf, ↓reduceIte, List.length_append, List.length_singleton, List.map_append,
          List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, graftOf, length_revLinks]
        omega
      · obtain ⟨h₁, h₂⟩ := sweepGraftsU_counts s base n (k + 2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) y
        have e₁ : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => if f.shore = s then 1 else 0).sum = (rest.map fun f => if f.shore = s then 1 else 0).sum :=
          sum_shiftRename (fun t _ => if t = s then 1 else 0) _ _ _ rest
        have e₂ : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => if f.shore = s then f.links.length + 2 else 0).sum =
            (rest.map fun f => if f.shore = s then f.links.length + 2 else 0).sum :=
          sum_shiftRename (fun t l => if t = s then l + 2 else 0) _ _ _ rest
        simp only [sweepGraftsU, hf, ↓reduceIte, List.map_cons, List.sum_cons]
        omega

/-- A grafted decoder after the clearing of its COPY node has at most one more strip. -/
theorem clearGraft_links_le (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (g : GraftedDecoder) :
    (clearGraft B ts g).links.length ≤ g.links.length + 1 := by
  simp only [clearGraft, List.length_append]
  have := Option.length_toList_le (o := (clearLinks B ts).lookup g.root)
  omega

/-- Clearing grafts adds at most one to the weight of each graft. -/
theorem sum_clearGraft_le (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (gs : List GraftedDecoder) :
    ((gs.map (clearGraft B ts)).map fun g => g.links.length + 1).sum ≤
      (gs.map fun g => g.links.length + 1).sum + gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      have := clearGraft_links_le B ts g
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Splitting a sum by shore bounds it by the sum of the bounds. -/
theorem sum_shore_split (s : Bool) (F G H : FringeLeaf → ℕ) (hF : ∀ f, F f ≤ H f) (hG : ∀ f, G f ≤ H f)
    (fs : List FringeLeaf) :
    (fs.map fun f => if f.shore = s then 0 else F f).sum + (fs.map fun f => if f.shore = s then G f else 0).sum ≤
      (fs.map H).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      have := hF f
      have := hG f
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The grafted decoders after a black leaf petal whose hub has degree two** are at most the leaves of the interval,
with at most the weight of the interval and two more strips per leaf. -/
theorem graftsDigon_counts (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    (graftsDigon M hostIn root stem fringe d b).length ≤ (tag1Interval M hostIn fringe d b).length ∧
      ((graftsDigon M hostIn root stem fringe d b).map fun g => g.links.length + 1).sum ≤
        ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
          2 * (tag1Interval M hostIn fringe d b).length := by
  obtain ⟨v₁, v₂⟩ := sweepGraftsV_counts (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨u₁, u₂⟩ := sweepGraftsU_counts (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (sweepName b 4 1)
  have c₁ := sum_shore_split (M.shore (M.face d)) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)
    (fun _ => le_rfl) (tag1Interval M hostIn fringe d b)
  have c₂ := sum_shore_split (M.shore (M.face d)) (fun f => f.links.length + 3) (fun f => f.links.length + 2)
    (fun f => f.links.length + 3) (fun _ => le_rfl) (fun _ => by omega) (tag1Interval M hostIn fringe d b)
  have hc₁ : ((tag1Interval M hostIn fringe d b).map fun _ => 1).sum = (tag1Interval M hostIn fringe d b).length := by
    simp [List.map_const', List.sum_replicate]
  have hc₂ : ∀ l : List FringeLeaf, (l.map fun f => f.links.length + 3).sum =
      (l.map fun f => f.links.length + 2).sum + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons f l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
  have hc₃ := hc₂ (tag1Interval M hostIn fringe d b)
  have s₁ := sum_clearGraft_le (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
    (revChain (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      (digonEnd M hostIn root stem fringe d b).2.1.others 0))
    (sweepGraftsV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
      (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d))))
  have s₂ := sum_clearGraft_le (sweepName b (digonStepU M hostIn root stem fringe d b) 0)
    (revChain (clearChain b (digonStepU M hostIn root stem fringe d b) (digonEnd M hostIn root stem fringe d b).1.others
      0)) (sweepGraftsU (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (sweepName b 4 1))
  unfold graftsDigon
  simp only [List.length_append, List.length_map, List.map_append, List.sum_append]
  constructor <;> omega

/-- **The detached COPY nodes after a black leaf petal whose hub has degree two** are at most two. -/
theorem detachedDigon_length (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : (detachedDigon M hostIn root stem fringe d b).length ≤ 2 := by
  unfold detachedDigon
  split_ifs <;> simp

/-- **The counts after a black leaf petal whose hub has degree two** (Lemma 14.23): the live map after the cut is empty,
so the decoders are the grafted decoders, at most the leaves of the interval, and the physical nodes the two detached
COPY nodes and the grafted decoders with their chains, at most the weight of the interval and two per decoder. -/
theorem tag2Digon_counts (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (bl : M.BlackLeafAt d) (b : ℕ) (m' : Macro) {physical' old' : List MacroVertex}
    (W' : WrittenGrafts T M' m' (fun _ => 0) (fun _ => []) (detachedDigon M hostIn root stem fringe d b)
      (graftsDigon M hostIn root stem fringe d b) physical' old' (fun _ => 0) (fun _ => []) (fun _ => []))
    (oldNP' : ∀ v ∈ old', T.physNode v = false) (empty : M'.count = 0) :
    T.decoderNodeCount m' ≤ T.decoderNodeCount m ∧
      T.physNodeCount m' ≤ T.physNodeCount m + 2 * T.decoderNodeCount m + 2 := by
  have D' := WrittenGrafts.decoderNodeCount_eq T W' oldNP'
  have P' := WrittenGrafts.physNodeCount_eq T W' oldNP'
  obtain ⟨hN, hL, -⟩ := T.tag2_material_le M m hostIn legs physical old root stem fringe W oldNP d bl b
  obtain ⟨g₁, g₂⟩ := graftsDigon_counts M hostIn root stem fringe d b
  have hdet := detachedDigon_length M hostIn root stem fringe d b
  have hB := length_blackDarts_le M'
  have hV := length_vertexReps_le M'
  have l₀ : ∀ g : ℕ → ℕ, leafTotal M' (fun _ => []) g = 0 := fun g => by simp [leafTotal]
  have s₀ : stemTotal M' (fun _ => []) = 0 := by simp [stemTotal]
  rw [l₀] at D' P'
  rw [s₀] at P'
  constructor <;> omega

end ReplayTable

end SymPlGH.Record.Direct
