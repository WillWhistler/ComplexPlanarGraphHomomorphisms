module

public import SymPlGH.Even.Direct.White.WhitePetalState
public import SymPlGH.Even.Direct.Tag3.Tag3Budget
public import SymPlGH.Even.Direct.Tag1Counts
public import SymPlGH.Even.Direct.Tag3.Tag3Grow
public import SymPlGH.Even.Direct.Tag1Grows
public import SymPlGH.Even.Direct.Tag3.Tag3Recipes

/-!
# The counts of the move of a white petal

Lemmas 14.11 and 14.23 (the count). The macro size of a written
drawing is four per corner, one plus the legs per COPY node, and the sizes of its physical and old nodes
(`WrittenData.macroSize_eq`); the legs of the COPY nodes are the black darts (`WrittenData.legs_sum_le`) and the
physical nodes have at most five times the strips and the weights of the fringe leaves (`WrittenData.physical_size_le`).
After the cut of a white petal the black darts are the black darts other than `pair d` and `rot d`; the stems grow by at
most one strip per dart (`stemTotal_stem4_le`), and the fringe leaves are those before with the leaves `ext`
(`leafTotal_fringe4_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## Sums over lists -/

/-- The counts of the elements of a list with each value of a map, over a list of distinct values, are at most its
length. -/
theorem sum_filter_eq_le {α : Type} (g : α → ℕ) {L : List ℕ} (hL : L.Nodup) :
    ∀ l : List α, (L.map fun v => (l.filter fun i => decide (g i = v)).length).sum ≤ l.length
  | [] => by simp
  | i :: l => by
    have ih := sum_filter_eq_le g hL l
    have e : (L.map fun v => ((i :: l).filter fun i => decide (g i = v)).length) =
        (L.map fun v => (l.filter fun i => decide (g i = v)).length + if v = g i then 1 else 0) := by
      refine List.map_congr_left fun v _ => ?_
      by_cases h : g i = v
      · subst h
        simp
      · have h' : ¬v = g i := fun e => h e.symm
        simp [h, h']
    rw [e, List.sum_map_add]
    have hc : (L.map fun v => if v = g i then 1 else 0).sum ≤ 1 := sum_map_ite_le hL
    simp only [List.length_cons]
    omega

/-! ## The macro size of a written drawing -/

/-- The size of the strips of a chain: five per strip. -/
theorem nodeSum_linkNodes (label : ℕ) :
    ∀ (prev : ℕ) (links : List StripLink), nodeSum (fun v => 1 + v.2.length) (linkNodes label prev links) =
      5 * links.length
  | _, [] => rfl
  | prev, (y₁, y₂, next, fr) :: rest => by
    have ih := nodeSum_linkNodes label next rest
    simp only [linkNodes, nodeSum_cons, List.length_cons, ih]
    split <;> simp [stripNode] <;> omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The size of the nodes of a fringe leaf: five per strip and seven for the decoder and the corner. -/
theorem nodeSum_leafNodes (f : FringeLeaf) :
    nodeSum (fun v => 1 + v.2.length) (FringeLeaf.nodes T f) = 5 * f.links.length + 7 := by
  simp only [FringeLeaf.nodes, nodeSum_cons, nodeSum_append, nodeSum_linkNodes]
  simp [decoderNode, cornerNode]
  omega

/-- The size of the corners: four per black dart. -/
theorem nodeSum_corners (M : LiveMap) (hostIn : ℕ → ℕ) :
    nodeSum (fun v => 1 + v.2.length) (M.corners T.L hostIn) = 4 * M.blackDarts.length := by
  unfold LiveMap.corners
  rw [nodeSum, List.map_map]
  have : ∀ i ∈ M.blackDarts, ((fun v : MacroVertex => 1 + v.2.length) ∘ fun i =>
      cornerNode (M.cornerLabel T.L i) (legName (M.name i)) (hostIn i) (hostName (M.name i))) i = 4 :=
    fun i _ => rfl
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

/-- The size of the COPY nodes: one plus the legs per vertex. -/
theorem nodeSum_copies (M : LiveMap) (legs : ℕ → List ℕ) :
    nodeSum (fun v => 1 + v.2.length) (M.copies T.L legs) =
      M.vertexReps.length + (M.vertexReps.map fun v => (legs v).length).sum := by
  unfold LiveMap.copies
  rw [nodeSum, List.map_map]
  have : ∀ v ∈ M.vertexReps, ((fun v : MacroVertex => 1 + v.2.length) ∘ fun v => copyNode T.L (legs v)) v =
      1 + (legs v).length := fun v _ => by simp [copyNode]
  rw [List.map_congr_left this, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

/-- **The macro size of a written drawing**: four per corner, one plus the legs per COPY node, and the sizes of the
physical and the old nodes. -/
theorem WrittenData.macroSize_eq {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    m.macroSize = 4 * M.blackDarts.length + M.vertexReps.length + (M.vertexReps.map fun v => (legs v).length).sum +
      nodeSum (fun v => 1 + v.2.length) physical + nodeSum (fun v => 1 + v.2.length) old := by
  rw [Macro.macroSize_eq, nodeSum_perm _ W.nodes]
  simp only [nodeSum_append, List.map_nil, nodeSum_nil, Nat.add_zero, T.nodeSum_corners, T.nodeSum_copies]
  omega

/-- **The legs of the COPY nodes of a written drawing are at most the black darts.** -/
theorem WrittenData.legs_sum_le {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    (M.vertexReps.map fun v => (legs v).length).sum ≤ M.blackDarts.length := by
  have e : (M.vertexReps.map fun v => (legs v).length) =
      (M.vertexReps.map fun v => (M.blackDarts.filter fun i => decide (M.vertex i = v)).length) :=
    List.map_congr_left fun v hv => by rw [(W.copyLegs v hv).length_eq, List.length_map]
  rw [e]
  exact sum_filter_eq_le M.vertex (List.nodup_range.filter _) M.blackDarts

/-- **The physical nodes of a written drawing** have at most five times its strips and the weights of its fringe
leaves. -/
theorem WrittenData.physical_size_le {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    nodeSum (fun v => 1 + v.2.length) physical ≤ 5 * (stemTotal M stem + leafTotal M fringe (· + 2)) := by
  rw [nodeSum_perm _ W.phys, nodeSum_flatMap]
  unfold stemTotal leafTotal
  have h : ∀ i ∈ M.blackDarts, nodeSum (fun v => 1 + v.2.length)
      (linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ≤
      5 * (stem i).length + 5 * ((fringe i).map fun f => f.links.length + 2).sum := by
    intro i _
    rw [nodeSum_append, nodeSum_linkNodes, nodeSum_flatMap]
    have hf : ((fringe i).map fun f => nodeSum (fun v => 1 + v.2.length) (FringeLeaf.nodes T f)).sum ≤
        5 * ((fringe i).map fun f => f.links.length + 2).sum := by
      rw [← List.sum_map_mul_left]
      exact List.sum_le_sum fun f _ => by rw [T.nodeSum_leafNodes]; omega
    omega
  refine (List.sum_le_sum h).trans (le_of_eq ?_)
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, Nat.mul_add]

end ReplayTable

/-! ## The data after the cut of a white petal -/

section Petal

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ)

/-- **The passed leaves after the move** carry the chains of the fringe leaves of `pair d` and of the corner of the
leaf. -/
theorem sum_shifted4 (g : ℕ → ℕ) :
    ((shifted4 M hostIn stem fringe d base).map fun f => g f.links.length).sum =
      ((fringe (M.pair d)).map fun f => g f.links.length).sum +
        ((fringe (M.rot d)).map fun f => g f.links.length).sum := by
  unfold shifted4
  split_ifs with h
  · unfold tag4Leaves at h
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.mp h
    rw [List.map_eq_nil_iff.mp h₂, h₁]
    rfl
  · rw [sum_shiftPath, sum_renameLeaf]
    unfold tag4Leaves
    rw [List.map_append, List.sum_append, sum_map_renameAll]

end Petal

variable {M M' : LiveMap} {d : ℕ}

/-- **The sum over the black darts after the cut of a white petal**, read back: over the black darts other than
`pair d` and `rot d`. -/
theorem whitePetal_sum (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (F : ℕ → ℕ) :
    (M'.blackDarts.map fun k => F (srcA M d k)).sum =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.pair d, M.rot d])).map F).sum := by
  rw [← whitePetal_survivors_src col sh w step, List.map_map]
  rfl

/-- At most one dart of a list of distinct darts has a given face successor. -/
theorem sum_face_ite_le (col : M.Coloured) {l : List ℕ} (nd : l.Nodup) (hl : ∀ i ∈ l, i < M.count) (a X : ℕ) :
    (l.map fun i => if M.face i = a then X else 0).sum ≤ X := by
  by_cases hp : ∃ p ∈ l, M.face p = a
  · obtain ⟨p, hp, fp⟩ := hp
    have e : (l.map fun i => if M.face i = a then X else 0) = l.map fun i => if i = p then X else 0 := by
      refine List.map_congr_left fun i hi => ?_
      by_cases h : i = p
      · rw [h, fp]
        simp
      · have h' : M.face i ≠ a := fun e => h (col.face_inj i (hl i hi) p (hl p hp) (e.trans fp.symm))
        simp [h, h']
    rw [e]
    exact sum_map_ite_le nd
  · have e : (l.map fun i => if M.face i = a then X else 0) = l.map fun _ => 0 := by
      refine List.map_congr_left fun i hi => ?_
      have h' : M.face i ≠ a := fun e => hp ⟨i, hi, e⟩
      simp [h']
    rw [e]
    simp

/-- **The black darts after the cut of a white petal** are at most those before. -/
theorem whitePetal_blackDarts_le (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.blackDarts.length ≤ M.blackDarts.length := by
  have e := congrArg List.length (whitePetal_survivors_src col sh w step)
  rw [List.length_map] at e
  rw [e]
  exact List.length_filter_le _ _

/-- **The fringe leaves after the move of a white petal**: those before and the leaves `ext`. -/
theorem leafTotal_fringe4_le (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (base : ℕ) (ext : List FringeLeaf)
    (g : ℕ → ℕ) :
    leafTotal M' (fringe4 M hostIn stem fringe d base ext) g ≤
      leafTotal M fringe g + (ext.map fun f => g f.links.length).sum := by
  obtain ⟨alt, dvlt, -, ab, dvb, -, -, -, -, -, -, -, -, -, va, -, -⟩ := w.facts col sh
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt, ab⟩
  have vB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt, dvb⟩
  have hav : M.pair d ≠ M.rot d := fun e => va (by rw [e, col.vertex_rot d w.lt])
  set Fr : ℕ → ℕ := fun i => ((fringe i).map fun f => g f.links.length).sum with hFr
  set X : ℕ := ((shifted4 M hostIn stem fringe d base).map fun f => g f.links.length).sum +
    (ext.map fun f => g f.links.length).sum with hX
  have e₁ : leafTotal M' (fringe4 M hostIn stem fringe d base ext) g =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.pair d, M.rot d])).map fun i =>
        Fr i + if M.face i = M.pair d then X else 0).sum := by
    unfold leafTotal
    rw [← whitePetal_sum col sh w step (fun i => Fr i + if M.face i = M.pair d then X else 0)]
    refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
    unfold fringe4
    split_ifs <;> simp [hFr, hX, List.map_append, List.sum_append]
  have nd := M.blackDarts_nodup.filter fun i => decide (i ∉ [M.pair d, M.rot d])
  have hl : ∀ i ∈ M.blackDarts.filter (fun i => decide (i ∉ [M.pair d, M.rot d])), i < M.count :=
    fun i hi => ((M.mem_blackDarts i).mp (List.mem_of_mem_filter hi)).1
  have s₁ := sum_face_ite_le col nd hl (M.pair d) X
  have s₂ := sum_filter_pair Fr M.blackDarts_nodup aB vB hav
  have s₃ := sum_shifted4 M hostIn stem fringe d base g
  rw [e₁, List.sum_map_add]
  unfold leafTotal
  simp only [hFr] at s₂ ⊢
  omega

/-- **The stems after the move of a white petal** have at most one more strip per black dart. -/
theorem stemTotal_stem4_le (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (base : ℕ) :
    stemTotal M' (stem4 M legs root stem d base) ≤ stemTotal M stem + M.blackDarts.length := by
  set G : ℕ → ℕ := fun i => (if i = M.face (M.rot d) then ([] : List StripLink)
    else if M.vertex i = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [] then
      ((clearLinks (sweepName base 2 0) (revChain (tag4Chain M legs root d base))).lookup (root i)).toList ++ stem i
    else stem i).length with hG
  have e₁ : stemTotal M' (stem4 M legs root stem d base) =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.pair d, M.rot d])).map G).sum := by
    unfold stemTotal
    rw [← whitePetal_sum col sh w step G]
    rfl
  have hle : ∀ i, G i ≤ (stem i).length + 1 := by
    intro i
    simp only [hG]
    split_ifs
    · simp
    · rw [List.length_append]
      have : (((clearLinks (sweepName base 2 0) (revChain (tag4Chain M legs root d base))).lookup
        (root i))).toList.length ≤ 1 := Option.length_toList_le
      omega
    · omega
  rw [e₁]
  refine (List.sum_le_sum fun i _ => hle i).trans ?_
  refine (sum_filter_le (fun i => (stem i).length + 1) _ _).trans ?_
  rw [SymPlGH.Core.sum_map_add_const (fun i => (stem i).length) 1]
  unfold stemTotal
  omega

/-! ## The old nodes after the move -/

/-- Renaming keeps the weighted node sum. -/
theorem nodeSum_renameNode (σ : ℕ → ℕ) (l : List MacroVertex) :
    nodeSum (fun v => 1 + v.2.length) (l.map (renameNode σ)) = nodeSum (fun v => 1 + v.2.length) l :=
  nodeSum_map _ _ (fun v => by simp [renameNode]) l

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The junctions of the move of a white petal** have at most four times the weights of the passed leaves and twice
the strips of the stems of `pair d` and `face (rot d)`, and sixteen more. -/
theorem nodeSum_tag4Junctions_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) :
    nodeSum (fun v => 1 + v.2.length) (T.tag4Junctions M hostIn legs root stem fringe d base m) ≤
      4 * ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum +
        2 * (stem (M.face (M.rot d))).length + 2 * (stem (M.pair d)).length + 16 := by
  have hW : (pathCrossings (tag4Leaves M hostIn stem fringe d)).length ≤
      2 * ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum := by
    rw [length_pathCrossings, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun f _ => by omega
  have hL : (tag4LoopLinks M hostIn legs root stem fringe d base).length ≤ (stem (M.pair d)).length + 2 := by
    unfold tag4LoopLinks petalLoopLinks
    rw [List.length_append]
    have := length_passLinks_le (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (sweepName base 0 0)
      (sweepName base 0 1) (sweepName base 0 2)
    split_ifs <;> simp <;> omega
  unfold tag4Junctions petalJunctions
  split_ifs <;> simp only [nodeSum_cons, nodeSum_nil, bundleNode, unbundleNode, chainCross,
    List.length_cons, List.length_map, List.length_append, List.length_reverse, List.length_nil,
    List.cons_append, List.nil_append] <;> omega

/-- **The counts after the move of a white petal, from written data after the cut**
(Lemmas 14.11 and 14.23): with at most one
leaf `ext` of weight at most two and old nodes of size at most `J` more, at most one decoder more, at most twice the
darts and two physical nodes more, and the macro size grows by at most eleven times the darts, five times the strips
and the weights of the fringe leaves, ten and `J`. -/
theorem tag4_after_counts {M M' : LiveMap} {m m' : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    {d base : ℕ} (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {xb : ℕ} {ext : List FringeLeaf} {old' : List MacroVertex}
    (W' : WrittenData T M' m' (hostIn4 M hostIn d xb) (legs4 M legs root stem d base)
      (T.physical4 M M' hostIn legs root stem fringe d base ext) old' (root4 M legs root stem d base)
      (stem4 M legs root stem d base) (fringe4 M hostIn stem fringe d base ext))
    (oldNP' : ∀ v ∈ old', T.physNode v = false) (hext₁ : ext.length ≤ 1)
    (hext₂ : (ext.map fun f => f.links.length + 2).sum ≤ 2) {J : ℕ}
    (hold : nodeSum (fun v => 1 + v.2.length) old' ≤ nodeSum (fun v => 1 + v.2.length) old + J) {Rc : ℕ}
    (hrec : recipeSum old' ≤ recipeSum old + Rc) :
    T.decoderNodeCount m' ≤ T.decoderNodeCount m + 1 ∧
      T.physNodeCount m' ≤ T.physNodeCount m + 2 * M.count + 2 ∧
      m'.macroSize ≤ m.macroSize + 11 * M.count + 5 * (stemTotal M stem + leafTotal M fringe (· + 2)) + 10 + J ∧
      recipeSum m'.2.2 ≤ recipeSum m.2.2 + Rc ∧ m'.2.1.length ≤ m'.macroSize := by
  have col := W.coloured
  have sh := W.shored
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  have P₁ := WrittenData.physNodeCount_eq T W' oldNP'
  have D₁ := WrittenData.decoderNodeCount_eq T W' oldNP'
  have A₀ := WrittenData.macroSize_eq T W
  have A₁ := WrittenData.macroSize_eq T W'
  have g₁ := WrittenData.legs_sum_le T W'
  have g₂ := WrittenData.physical_size_le T W'
  have L₁ := leafTotal_fringe4_le col sh w step hostIn stem fringe base ext (fun _ => 1)
  have L₂ := leafTotal_fringe4_le col sh w step hostIn stem fringe base ext (· + 2)
  have S := stemTotal_stem4_le col sh w step legs root stem base
  have B := whitePetal_blackDarts_le col sh w step
  have hc : M'.count ≤ M.count := by
    rw [step.count]
    unfold dartCrosswalk
    exact (List.length_filter_le _ _).trans (by simp)
  have hr : M'.vertexReps.length ≤ M'.count := by
    unfold LiveMap.vertexReps LiveMap.darts
    exact (List.length_filter_le _ _).trans (by simp)
  have hb : M.blackDarts.length ≤ M.count := by
    unfold LiveMap.blackDarts LiveMap.darts
    exact (List.length_filter_le _ _).trans (by simp)
  have he : (ext.map fun _ => 1).sum = ext.length := by simp
  rw [he] at L₁
  have R₀ := WrittenData.recipeSum_eq T W
  have R₁ := WrittenData.recipeSum_eq T W'
  have wf₁ := W'.wf.macroSize_eq
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end ReplayTable

end SymPlGH.Record.Direct
