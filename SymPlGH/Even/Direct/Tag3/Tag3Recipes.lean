module

public import SymPlGH.Even.Direct.Tag3.Tag3Grow

/-!
# The recipes of the old nodes through the gather of a white bigon

See Section 14. The
gather replaces the old nodes of the interior of a chord by the owners of its disks: the recipe of a fused owner has
the constructors of the recipes of its disk and a cube of the disk (`FoldedExtraction.fusedOwner_recipe`), the ungluing
of its vacuum adds eight (the cup of the factor and the zigzag through the current cup), the vacua and the moved vacua
have no recipe, and the bundling adds two grouping junctions. So the constructors of the recipes of the old nodes after
the gather are those before, a cube of the interior and twenty-two (`ReplayTable.tag3Gathered_old_recipes`). In a
written state the physical nodes have no recipe, so the constructors of the recipes of the drawing are those of its old
nodes (`WrittenData.recipeSum_eq`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The cube of a disk: its ports, its nodes and its internal ribbons. -/
def diskCube (O : List MacroVertex) (IO : List ℕ) : ℕ :=
  (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) ^ 3

/-- The disk cube is positive. -/
theorem diskCube_pos (O : List MacroVertex) (IO : List ℕ) : 1 ≤ diskCube O IO :=
  Nat.one_le_pow _ _ (by omega)

/-- The disk cube is monotone. -/
theorem diskCube_mono {O O' : List MacroVertex} {IO IO' : List ℕ} (hO : O'.Sublist O) (hIO : IO'.length ≤ IO.length) :
    diskCube O' IO' ≤ diskCube O IO := by
  unfold diskCube
  refine Nat.pow_le_pow_left ?_ 3
  have := nodeSum_sublist_le (fun v => v.2.length) hO
  have := hO.length_le
  omega

/-- The recipe sum of a concatenation is the sum of the recipe sums. -/
theorem recipeSum_append (l l' : List MacroVertex) : recipeSum (l ++ l') = recipeSum l + recipeSum l' :=
  nodeSum_append _ _ _

/-- The recipe sum of a list headed by `v` adds the recipe count of `v`. -/
theorem recipeSum_cons (v : MacroVertex) (l : List MacroVertex) :
    recipeSum (v :: l) = v.recipeCount + recipeSum l := nodeSum_cons _ _ _

/-- Erasing a node does not increase the recipe sum. -/
theorem recipeSum_erase_le (l : List MacroVertex) (a : MacroVertex) : recipeSum (l.erase a) ≤ recipeSum l :=
  nodeSum_sublist_le _ (List.erase_sublist ..)

/-- The recipe sum is invariant under permutations. -/
theorem recipeSum_perm {l l' : List MacroVertex} (h : l.Perm l') : recipeSum l = recipeSum l' := nodeSum_perm _ h

/-- The last factor of the unglue adds eleven constructors. -/
theorem nodeCount_unglueLast (κ e₀ w : ℕ) (vb J : Expr) (y z : ℕ) :
    (unglueLast κ e₀ w vb J y z).nodeCount = vb.nodeCount + J.nodeCount + 11 := by
  simp only [unglueLast, cupSnake, Expr.nodeCount]
  omega

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The unglued recipe is bounded by the recipe sum and the disk cube. -/
theorem unglued_recipe (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) (κ e₀ w y z : ℕ) :
    (unglueLast κ e₀ w (X.vexprE (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2.fb) (X.fusedNode m O IO Bd).2.map y
      z).nodeCount ≤ recipeSum O + 606 * diskCube O IO + 6 := by
  rw [nodeCount_unglueLast, X.nodeCount_vexprE]
  have h := X.fusedNode_size m O IO Bd
  have := diskCube_pos O IO
  unfold diskCube at *
  omega

/-- The fused owner is bounded by the recipe sum and the disk cube. -/
theorem fusedOwner_recipe' (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    (X.fusedOwner m O IO Bd).recipeCount ≤ recipeSum O + 606 * diskCube O IO := by
  have h := X.fusedOwner_recipe m O IO Bd
  have := diskCube_pos O IO
  unfold diskCube at *
  omega

/-- The owner after the fusion is bounded by the recipe sum and the disk cube. -/
theorem recipeCount_ownerAfter (D : ClearData) (b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) :
    (X.ownerAfter D b kk O rest IO Bd).recipeCount ≤ recipeSum O + 606 * diskCube O IO + 6 := by
  unfold ownerAfter
  split
  · have := X.fusedOwner_recipe' D.m O IO Bd
    omega
  · exact X.unglued_recipe D.m O IO Bd _ _ _ _ _

/-- The remaining owners are bounded by the recipe sums and the disk cube. -/
theorem recipeSum_ownerRest (D : ClearData) (b kk : ℕ) (O restF rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) :
    recipeSum (X.ownerRest D b kk O restF rest IO Bd) ≤ recipeSum rest + recipeSum O + 606 * diskCube O IO + 6 := by
  unfold ownerRest
  split
  · have h₁ := X.fusedOwner_recipe' D.m O IO Bd
    unfold recipeSum at h₁ ⊢
    simp only [nodeSum_append, nodeSum_cons, nodeSum_nil]
    omega
  · rename_i ω _
    have h₁ := X.recipeCount_ownerAfter D b kk O restF IO Bd
    have h₂ : MacroVertex.recipeCount ((Sum.inl ω, [(sweepName b (kk + 1) 1, false)]) : MacroVertex) = 0 := rfl
    unfold recipeSum at h₁ ⊢
    simp only [nodeSum_append, nodeSum_cons, nodeSum_nil]
    omega

/-- The old nodes after the owner gather are bounded by the recipe sums and the disk cube. -/
theorem recipeSum_ownerGatherD (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) :
    recipeSum (X.ownerGatherD M D d b kk O rest IO Bd).1.old ≤
      recipeSum rest + recipeSum O + 606 * diskCube O IO + 6 := by
  unfold ownerGatherD
  split
  · show recipeSum (rest ++ [X.fusedOwner D.m O IO Bd]) ≤ _
    have h₁ := X.fusedOwner_recipe' D.m O IO Bd
    unfold recipeSum at h₁ ⊢
    simp only [nodeSum_append, nodeSum_cons, nodeSum_nil]
    omega
  · rename_i ω _
    dsimp only
    simp only [exitD, unglueD, fuseD]
    set owner : MacroVertex := (.inr (unglueLast (X.currentCup ω) (X.fuseF D.m O IO Bd).e₀
      ((X.fuseWrite D.m O IO Bd).1.length + 1) (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb)
      (X.fusedNode D.m O IO Bd).2.map ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true)
      (X.fuseWrite D.m O IO Bd).1.length), (X.fusedOwner D.m O IO Bd).2 ++ [(sweepName b kk 0, true)]) with hown
    have e := recipeSum_erase_le (rest ++ [owner, (.inl ω, [(sweepName b kk 0, false)])])
      (.inl ω, [(sweepName b kk 0, false)])
    have u := X.unglued_recipe D.m O IO Bd (X.currentCup ω) (X.fuseF D.m O IO Bd).e₀
      ((X.fuseWrite D.m O IO Bd).1.length + 1) ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true)
      (X.fuseWrite D.m O IO Bd).1.length
    have h₁ : MacroVertex.recipeCount owner =
      (unglueLast (X.currentCup ω) (X.fuseF D.m O IO Bd).e₀ ((X.fuseWrite D.m O IO Bd).1.length + 1)
        (X.vexprE (X.fuseF D.m O IO Bd) (X.fusedNode D.m O IO Bd).2.fb)
        (X.fusedNode D.m O IO Bd).2.map ((X.fuseF D.m O IO Bd).letter (X.vacLetter ω) true)
        (X.fuseWrite D.m O IO Bd).1.length).nodeCount := rfl
    have h₂ : MacroVertex.recipeCount ((Sum.inl ω, [(sweepName b kk 0, false)]) : MacroVertex) = 0 := rfl
    have h₃ : MacroVertex.recipeCount ((Sum.inl ω, [(sweepName b (kk + 1) 1, false)]) : MacroVertex) = 0 := rfl
    unfold recipeSum at e u ⊢
    simp only [nodeSum_append, nodeSum_cons, nodeSum_nil] at e ⊢
    omega

/-- **The recipes of the old nodes after the gather of a chord**: those of the others, those of the interior, twice
its cube and twelve. -/
theorem recipeSum_chordGatherPre (M : LiveMap) (C : ClearData) (d b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) :
    recipeSum (X.chordGatherPre M C d b u w O rest IO).1.old ≤
      recipeSum rest + recipeSum O + 1212 * diskCube O IO + 12 := by
  unfold chordGatherPre
  split_ifs
  · have := X.recipeSum_ownerGatherD M C d b 8 O rest IO [(u, false), (w, true)]
    dsimp only
    omega
  · unfold chordGatherTwo
    dsimp only
    have g := X.recipeSum_ownerGatherD M
      (X.ownerGatherD M C d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u) [(w, true)]).1 d b
      (X.ownerGatherD M C d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u) [(w, true)]).2
      (linkedPart O u) (X.ownerRest C b 8 (unlinkedPart O u) (linkedPart O u ++ rest) rest (unlinkedNames IO O u)
        [(w, true)]) (linkedNames IO O u) [(u, false)]
    have r := X.recipeSum_ownerRest C b 8 (unlinkedPart O u) (linkedPart O u ++ rest) rest (unlinkedNames IO O u)
      [(w, true)]
    have split : recipeSum (linkedPart O u) + recipeSum (unlinkedPart O u) = recipeSum O := by
      rw [← recipeSum_append]
      exact recipeSum_perm (List.filter_append_perm _ _)
    have c₁ := diskCube_mono (O := O) (O' := linkedPart O u) (IO := IO) (IO' := linkedNames IO O u)
      List.filter_sublist (List.length_filter_le _ IO)
    have c₂ := diskCube_mono (O := O) (O' := unlinkedPart O u) (IO := IO) (IO' := unlinkedNames IO O u)
      List.filter_sublist (List.length_filter_le _ IO)
    omega

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The bundle junctions have ten recipe objects. -/
theorem recipeSum_bundleJunctions (m : Macro) (links : List StripLink) (B B' e₀ : ℕ) :
    recipeSum (bundleJunctions m links B B' e₀) = 10 := rfl

/-- **The recipes of the old nodes after the clearing, the gather and the bundling of a white
bigon** (Section 14): those of the other old nodes, those of the interior, twice its cube and twenty-two. -/
theorem tag3Gathered_old_recipes (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) :
    recipeSum (T.tag3Gathered X M D₀ d b e₀ rest).old ≤ recipeSum rest + recipeSum (T.tag3Interior M D₀ d b e₀) +
      1212 * diskCube (T.tag3Interior M D₀ d b e₀)
        (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)) + 22 := by
  have h := X.recipeSum_chordGatherPre M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))
  show recipeSum ((T.tag3GatherPre X M D₀ d b e₀ rest).1.old ++ bundleJunctions _ _ _ _ _) ≤ _
  rw [recipeSum_append, recipeSum_bundleJunctions]
  unfold tag3GatherPre
  omega

/-- **The recipes of a written drawing are those of its old nodes**: the corners, the COPY nodes and the physical
material are coupons. -/
theorem WrittenData.recipeSum_eq {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) : recipeSum m.2.2 = recipeSum old := by
  unfold recipeSum
  rw [nodeSum_perm _ W.nodes]
  simp only [nodeSum_append, List.map_nil, nodeSum_nil, Nat.add_zero]
  have hc : nodeSum MacroVertex.recipeCount (M.corners T.L hostIn) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    rfl
  have hk : nodeSum MacroVertex.recipeCount (M.copies T.L legs) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    rfl
  have hp : nodeSum MacroVertex.recipeCount physical = 0 := by
    rw [nodeSum_perm _ W.phys]
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨k, -, hv⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hv with hv | hv
    · exact recipeCount_inl (linkNodes_fst_inl _ _ _ v hv)
    · have := T.recipeSum_flatMap_nodes (fringe k)
      unfold recipeSum at this
      have le := nodeSum_sublist_le MacroVertex.recipeCount (List.singleton_sublist.mpr hv)
      simp only [nodeSum_cons, nodeSum_nil] at le
      omega
  omega

end ReplayTable

end SymPlGH.Record.Direct
