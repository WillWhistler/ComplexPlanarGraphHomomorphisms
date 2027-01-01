module

public import SymPlGH.Even.Direct.Tag3.Tag3ChordGrow

/-!
# The counts of the move of tag 3: the pieces

Theorem 14.10 and Lemma 14.23 (the count). The darts after a vertex, the interior and the
inner ribbons of the chord after the gather, and the constructors of the recipes after the chord: the recipes of the
nodes the chord keeps and of its junctions, none in its physical nodes (`tag3GatherIO_length_le`,
`recipeSum_chordOldAfter`, `Shape.recipeSum_eq`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The vertex after a dart has at most as many darts as the black darts. -/
theorem length_vertexAfter_le (M : LiveMap) (i : ℕ) : (M.vertexAfter i).length ≤ M.blackDarts.length := by
  unfold LiveMap.vertexAfter
  rw [List.length_map, List.length_range]
  have := List.length_filter_le (fun k => decide (M.vertex k = M.vertex i)) M.blackDarts
  omega

/-- The ports of a sublist up to permutation are at most the ports of the list. -/
theorem ports_le_of_subperm {O l : List MacroVertex} (h : O.Subperm l) :
    nodeSum (fun v => v.2.length) O ≤ nodeSum (fun v => v.2.length) l := by
  obtain ⟨l', p, s⟩ := h
  rw [← nodeSum_perm _ p]
  exact nodeSum_sublist_le _ s

/-- The port count of nodes is the number of their port names. -/
theorem nodeSum_ports_eq (l : List MacroVertex) :
    nodeSum (fun v => v.2.length) l = (l.flatMap fun v => v.2.map Prod.fst).length := by
  rw [List.length_flatMap]
  unfold nodeSum
  simp

/-- The boundary of a bigon has at most the ports of its nodes. -/
theorem length_bigonIO_le (O : List MacroVertex) (u w : ℕ) :
    (bigonIO O u w).length ≤ nodeSum (fun v => v.2.length) O := by
  unfold bigonIO
  rw [nodeSum_ports_eq]
  exact (List.dedup_sublist _).length_le.trans ((List.filter_sublist).length_le)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The preparation of the chord gather has at most two owners. -/
theorem chordGatherPre_owners_length (X : T.FoldedExtraction) (M : LiveMap) (D : ClearData) (d b u w : ℕ)
    (O rest : List MacroVertex) (IO : List ℕ) : (X.chordGatherPre M D d b u w O rest IO).2.2.length ≤ 2 := by
  unfold FoldedExtraction.chordGatherPre
  split_ifs
  · simp
  · unfold FoldedExtraction.chordGatherTwo
    simp

/-- The owner after the fusion is an owner node. -/
theorem ownerAfter_inr (X : T.FoldedExtraction) (D : ClearData) (b kk : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) : ∃ r, (X.ownerAfter D b kk O rest IO Bd).1 = .inr r := by
  unfold FoldedExtraction.ownerAfter
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The owners of the preparation of the chord gather are owner nodes. -/
theorem chordGatherPre_owners_inr (X : T.FoldedExtraction) (M : LiveMap) (D : ClearData) (d b u w : ℕ)
    (O rest : List MacroVertex) (IO : List ℕ) :
    ∀ v ∈ (X.chordGatherPre M D d b u w O rest IO).2.2, ∃ r, v.1 = .inr r := by
  unfold FoldedExtraction.chordGatherPre
  split_ifs
  · intro v hv
    simp only [List.mem_singleton] at hv
    rw [hv]
    exact T.ownerAfter_inr X _ _ _ _ _ _ _
  · unfold FoldedExtraction.chordGatherTwo
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact T.ownerAfter_inr X _ _ _ _ _ _ _
    · exact T.ownerAfter_inr X _ _ _ _ _ _ _

/-- The gather interior has at most three nodes. -/
theorem tag3GatherInterior_length_le (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : (T.tag3GatherInterior X M D₀ d b e₀ rest).length ≤ 3 := by
  unfold tag3GatherInterior tag3GatherPre
  rw [List.length_append, List.length_singleton]
  have := T.chordGatherPre_owners_length X M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))
  omega

/-- The gather interior has no decoder nodes. -/
theorem tag3GatherInterior_decNode (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : ∀ v ∈ T.tag3GatherInterior X M D₀ d b e₀ rest, T.decNode v = false := by
  intro v hv
  unfold tag3GatherInterior at hv
  rcases List.mem_append.mp hv with hv | hv
  · unfold tag3GatherPre at hv
    obtain ⟨r, hr⟩ := T.chordGatherPre_owners_inr X M _ d b _ _ _ rest _ v hv
    simp [decNode, hr]
  · rw [List.mem_singleton] at hv
    rw [hv]
    rfl

/-- The gather boundary of tag 3 is bounded by the stems and black darts. -/
theorem tag3GatherIO_length_le (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts) :
    (T.tag3GatherIO X M D₀ d b e₀ rest).length ≤ stemTotal M D₀.stem + 2 * M.blackDarts.length + 9 := by
  unfold tag3GatherIO
  rw [List.length_map]
  have h₁ := stem_le_stemTotal M (T.tag3GatherPre X M D₀ d b e₀ rest).1.stem qDB
  have h₂ := X.chordGatherPre_stemTotal M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)) qDB
  have h₃ : stemTotal M (T.tag3ClearedD M D₀ d b e₀).stem ≤ stemTotal M D₀.stem + 2 * M.blackDarts.length + 5 :=
    T.tag3ClearD_stemTotal M D₀ d b e₀ _ _ pDB qDB
  unfold tag3GatherPre at h₁ ⊢
  omega

end ReplayTable

/-! ## The recipes after the chord -/

/-- The unfolded junctions have five recipe objects per segment. -/
theorem recipeSum_unfoldJunctions (e₀ aW yOut : ℕ) : ∀ ts : List SegTerm,
    recipeSum (unfoldJunctions e₀ aW yOut ts) = 5 * ts.length
  | [] => rfl
  | [_] => rfl
  | t :: t' :: ts => by
      have := recipeSum_unfoldJunctions e₀ aW yOut (t' :: ts)
      simp only [unfoldJunctions, recipeSum_cons, recipeCount_junction, List.length_cons] at this ⊢
      omega

/-- The chord interior keeps the recipe sum. -/
theorem recipeSum_chordInterior (n : ChordNames) (Oold : List MacroVertex) :
    recipeSum (chordInterior n Oold) = recipeSum Oold := by
  unfold chordInterior recipeSum
  exact nodeSum_map MacroVertex.recipeCount (renameNode fun e => if e = n.u then n.e₁ else e) (fun _ => rfl) Oold

/-- The old nodes after the chord add five recipe objects per segment. -/
theorem recipeSum_chordOldAfter (M : LiveMap) (hostIn root : ℕ → ℕ) (fringe : ℕ → List FringeLeaf)
    (d e₁ u w e₃ : ℕ) {Oold old : List MacroVertex} (base : ℕ) (m : Macro) (sub : Oold.Subperm old) :
    recipeSum (chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m) =
      recipeSum old + 5 * (chordSeg M fringe base d).length := by
  unfold chordOldAfter
  rw [recipeSum_append, recipeSum_append, recipeSum_chordInterior, recipeSum_unfoldJunctions, List.length_map]
  have := nodeSum_eraseAll MacroVertex.recipeCount sub
  unfold recipeSum at this ⊢
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical nodes after the chord have recipe sum zero. -/
theorem recipeSum_chordPhysicalAfter (M M' : LiveMap) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (base d w : ℕ) :
    recipeSum (chordPhysicalAfter T M M' root stem fringe base d w) = 0 := by
  unfold recipeSum chordPhysicalAfter
  refine nodeSum_eq_zero _ _ fun v hv => ?_
  obtain ⟨k, -, hv⟩ := List.mem_flatMap.mp hv
  rcases List.mem_append.mp hv with hv | hv
  · exact recipeCount_inl (linkNodes_fst_inl _ _ _ v hv)
  · have := T.recipeSum_flatMap_nodes (chordFringeAfter M fringe base d w k)
    unfold recipeSum at this
    have le := nodeSum_sublist_le MacroVertex.recipeCount (List.singleton_sublist.mpr hv)
    simp only [nodeSum_cons, nodeSum_nil] at le
    omega

/-- The recipes of a shape: those of its old nodes, the corners, the COPY nodes and its physical material being
coupons. -/
theorem Shape.recipeSum_eq {entrance : MacroState} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {physical old : List MacroVertex} (shape : Shape T entrance M m hostIn legs [] physical old)
    (hp : recipeSum physical = 0) : recipeSum m.1.2.2 = recipeSum old := by
  unfold recipeSum at hp ⊢
  rw [nodeSum_perm _ shape.nodes]
  simp only [nodeSum_append, List.map_nil, nodeSum_nil, Nat.add_zero, hp]
  have hc : nodeSum MacroVertex.recipeCount (M.corners T.L hostIn) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    rfl
  have hk : nodeSum MacroVertex.recipeCount (M.copies T.L legs) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    rfl
  omega

end ReplayTable

end SymPlGH.Record.Direct
