module

public import SymPlGH.Even.Direct.DrawingCounts
public import SymPlGH.Even.Direct.Tag3.Tag3Core

/-!
# The physical material through the move of tag 3

Theorem 14.10 and Lemma 14.23 (the physical additions of a move are `O(n+D+1)`, the white sweep being charged to
the leaves and the stems). In a written state the
physical nodes are the corners, the COPY nodes, a strip for every link of a stem and, for every fringe leaf, its
decoder, the strips of its chain and its corner; the decoders are the fringe leaves (`WrittenData.physNodeCount_eq`,
`WrittenData.decoderNodeCount_eq`). So the counts of the physical graph are read off the stems and the fringe leaves of
the black darts (`stemTotal`, `leafTotal`). Along the clearing and the gather of a white bigon a pass moves the fringe
leaves of a corner, renamed, to the dart before it in its black face, a clearing through a COPY node moves one strip
onto every other leg, an insertion or an exit adds a strip and a bundling replaces a stem by one strip: the fringe
leaves are kept (`tag3Gathered_leafTotal`) and the strips grow by at most twice the black darts and ten
(`tag3Gathered_stemTotal`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## Sums over the black darts -/

/-- The links of the stems of the black darts. -/
def stemTotal (M : LiveMap) (stem : ℕ → List StripLink) : ℕ := (M.blackDarts.map fun k => (stem k).length).sum

/-- A weight of the fringe leaves of the black darts, read off the lengths of their chains. -/
def leafTotal (M : LiveMap) (fringe : ℕ → List FringeLeaf) (g : ℕ → ℕ) : ℕ :=
  (M.blackDarts.map fun k => ((fringe k).map fun f => g f.links.length).sum).sum

/-- If `F'` agrees with `F` on a list with no repeats except at its member `i`, then the sum of
    `F'` plus `F i` is the sum of `F` plus `F' i`. -/
theorem sum_update (l : List ℕ) (nd : l.Nodup) {i : ℕ} (hi : i ∈ l) (F F' : ℕ → ℕ)
    (h : ∀ k ∈ l, k ≠ i → F' k = F k) : (l.map F').sum + F i = (l.map F).sum + F' i := by
  have p := List.perm_cons_erase hi
  rw [(p.map F').sum_eq, (p.map F).sum_eq]
  have e : ((l.erase i).map F') = (l.erase i).map F :=
    List.map_congr_left fun k hk => h k (List.mem_of_mem_erase hk) ((nd.mem_erase_iff.mp hk).1)
  simp only [List.map_cons, List.sum_cons, e]
  omega

/-- If `F'` agrees with `F` on a list with no repeats except at two distinct members `i` and `j`,
    then the sum of `F'` plus `F i` and `F j` is the sum of `F` plus `F' i` and `F' j`. -/
theorem sum_update2 (l : List ℕ) (nd : l.Nodup) {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) (hij : i ≠ j) (F F' : ℕ → ℕ)
    (h : ∀ k ∈ l, k ≠ i → k ≠ j → F' k = F k) :
    (l.map F').sum + F i + F j = (l.map F).sum + F' i + F' j := by
  have p₁ := List.perm_cons_erase hi
  have hj' : j ∈ l.erase i := (nd.mem_erase_iff).mpr ⟨hij.symm, hj⟩
  have p₂ := List.perm_cons_erase hj'
  have p := p₁.trans (p₂.cons i)
  rw [(p.map F').sum_eq, (p.map F).sum_eq]
  have e : ((l.erase i).erase j).map F' = ((l.erase i).erase j).map F := List.map_congr_left fun k hk => by
    have hk1 : k ∈ l.erase i := List.mem_of_mem_erase hk
    have kj : k ≠ j := ((nd.erase i).mem_erase_iff.mp hk).1
    have ki : k ≠ i := (nd.mem_erase_iff.mp hk1).1
    exact h k (List.mem_of_mem_erase hk1) ki kj
  simp only [List.map_cons, List.sum_cons, e]
  omega

/-- Summands each grown by at most `c` grow the sum by at most `c` per entry. -/
theorem sum_le_sum_add (l : List ℕ) (F F' : ℕ → ℕ) (c : ℕ) (h : ∀ k ∈ l, F' k ≤ F k + c) :
    (l.map F').sum ≤ (l.map F).sum + c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
      have := h a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega

/-- There are at most as many black darts as darts. -/
theorem length_blackDarts_le (M : LiveMap) : M.blackDarts.length ≤ M.count := by
  unfold LiveMap.blackDarts LiveMap.darts
  exact (List.length_filter_le _ _).trans (by simp)

/-- There are at most as many vertex representatives as darts. -/
theorem length_vertexReps_le (M : LiveMap) : M.vertexReps.length ≤ M.count := by
  unfold LiveMap.vertexReps LiveMap.darts
  exact (List.length_filter_le _ _).trans (by simp)

/-- A stem replaced at one black dart. -/
theorem stemTotal_update (M : LiveMap) (stem stem' : ℕ → List StripLink) {i : ℕ} (hi : i ∈ M.blackDarts)
    (h : ∀ k, k ≠ i → stem' k = stem k) :
    stemTotal M stem' + (stem i).length = stemTotal M stem + (stem' i).length :=
  sum_update _ M.blackDarts_nodup hi (fun k => (stem k).length) (fun k => (stem' k).length)
    fun k _ ki => by simp only [h k ki]

/-- The weight of a host path is kept when it is shifted. -/
theorem sum_shiftPath (g : ℕ → ℕ) : ∀ (a h : ℕ) (fs : List FringeLeaf),
    ((shiftPath a h fs).map fun f => g f.links.length).sum = (fs.map fun f => g f.links.length).sum
  | _, _, [] => rfl
  | _, _, [_] => rfl
  | a, h, f :: f' :: rest => by
      simp only [shiftPath, List.map_cons, List.sum_cons]
      rw [sum_shiftPath g f'.hostIn h (f' :: rest)]
      simp

/-- Renaming leaves keeps the leaf weight. -/
theorem sum_renameLeaf (g : ℕ → ℕ) (σ : ℕ → ℕ) (fs : List FringeLeaf) :
    ((fs.map (renameLeaf σ)).map fun f => g f.links.length).sum = (fs.map fun f => g f.links.length).sum := by
  simp [List.map_map, Function.comp_def, renameLeaf]

/-! ## The written counts -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A node sum of a constant is the constant times the length. -/
theorem nodeSum_const (f : MacroVertex → ℕ) (c : ℕ) : ∀ l : List MacroVertex, (∀ v ∈ l, f v = c) →
    nodeSum f l = c * l.length
  | [], _ => by simp
  | v :: l, h => by
      rw [nodeSum_cons, h v List.mem_cons_self, nodeSum_const f c l fun w hw => h w (List.mem_cons_of_mem _ hw),
        List.length_cons, Nat.mul_succ]
      omega

/-- There is one link node per link. -/
alias length_linkNodes := SymPlGH.Record.Direct.length_linkNodes

/-- The link nodes are all physical. -/
theorem nodeSum_physNode_linkNodes (s : Bool) (prev : ℕ) (links : List StripLink) :
    nodeSum (indic T.physNode) (linkNodes (T.strip s) prev links) = links.length := by
  rw [nodeSum_const _ 1 _ fun v hv => by simp [indic, T.physNode_linkNodes s prev links v hv], length_linkNodes]
  omega

/-- A fringe leaf with an admissible decoder has one physical node per link plus two. -/
theorem nodeSum_physNode_leaf (f : FringeLeaf) (h : f.decoder ∈ T.decoders f.shore) :
    nodeSum (indic T.physNode) (FringeLeaf.nodes T f) = f.links.length + 2 := by
  rw [nodeSum_const _ 1 _ fun v hv => by simp [indic, T.physNode_leaf f h v hv]]
  simp only [FringeLeaf.nodes, List.length_cons, List.length_append, length_linkNodes, List.length_nil]
  omega

/-- Strip labels are not decoders. -/
theorem strip_not_decoder (s s' : Bool) : T.strip s ∉ T.decoders s' := by
  intro hm
  have := T.decodersApart s' _ hm
  cases s
  · exact this.2.2.2.2.1 rfl
  · exact this.2.2.2.2.2 rfl

/-- Corner labels are not decoders. -/
theorem corner_not_decoder (s s' : Bool) : T.L.corner s ∉ T.decoders s' := by
  intro hm
  have := T.decodersApart s' _ hm
  cases s
  · exact this.2.2.1 (by simp [PhysicalLabels.corner])
  · exact this.2.2.2.1 (by simp [PhysicalLabels.corner])

/-- The copy label is not a decoder. -/
theorem copy_not_decoder (s' : Bool) : T.L.copy ∉ T.decoders s' := fun hm => (T.decodersApart s' _ hm).2.1 rfl

/-- A strip node is not a decoder node. -/
theorem decNode_strip (s : Bool) (a b c e : ℕ) : T.decNode (stripNode (T.strip s) a b c e) = false := by
  simp [decNode, stripNode, T.strip_not_decoder s false, T.strip_not_decoder s true]

/-- A corner node is not a decoder node. -/
theorem decNode_corner (s : Bool) (ℓ a b : ℕ) : T.decNode (cornerNode (T.L.corner s) ℓ a b) = false := by
  simp [decNode, cornerNode, T.corner_not_decoder s false, T.corner_not_decoder s true]

/-- A copy node is not a decoder node. -/
theorem decNode_copy (legs : List ℕ) : T.decNode (copyNode T.L legs) = false := by
  simp [decNode, copyNode, T.copy_not_decoder false, T.copy_not_decoder true]

/-- Link nodes are not decoder nodes. -/
theorem decNode_linkNodes (s : Bool) : ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes (T.strip s) prev links,
    T.decNode v = false
  | _, [], _, h => absurd h List.not_mem_nil
  | prev, (y₁, y₂, next, fr) :: rest, v, h => by
      simp only [linkNodes, List.mem_cons] at h
      rcases h with rfl | h
      · split_ifs <;> exact T.decNode_strip _ _ _ _ _
      · exact decNode_linkNodes s next rest v h

/-- A fringe leaf with an admissible decoder has one decoder node. -/
theorem nodeSum_decNode_leaf (f : FringeLeaf) (h : f.decoder ∈ T.decoders f.shore) :
    nodeSum (indic T.decNode) (FringeLeaf.nodes T f) = 1 := by
  have dec : T.decNode (decoderNode f.decoder f.input f.leg) = true := by
    cases hs : f.shore <;> rw [hs] at h <;> simp [decNode, decoderNode, h]
  have links : nodeSum (indic T.decNode) (linkNodes (T.strip f.shore) f.leg f.links) = 0 :=
    nodeSum_eq_zero _ _ fun v hv => by simp [indic, T.decNode_linkNodes _ _ _ v hv]
  simp only [FringeLeaf.nodes, nodeSum_cons, nodeSum_append, links, indic, dec, ↓reduceIte, nodeSum_nil,
    T.decNode_corner, Bool.false_eq_true]

/-- The corner label of a dart is the corner of its shore. -/
theorem cornerLabel_eq (M : LiveMap) (i : ℕ) : M.cornerLabel T.L i = T.L.corner (M.shore i) := by
  unfold LiveMap.cornerLabel PhysicalLabels.corner
  cases M.shore i <;> rfl

/-- **The physical nodes of a written state**: a corner per black dart, a COPY node per vertex, a strip per link of a
stem and, per fringe leaf, its decoder, its strips and its corner. -/
theorem WrittenData.physNodeCount_eq {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldP : ∀ v ∈ old, T.physNode v = false) :
    T.physNodeCount m = M.blackDarts.length + M.vertexReps.length + stemTotal M stem +
      leafTotal M fringe (· + 2) := by
  rw [T.physNodeCount_eq, nodeSum_perm _ W.nodes]
  simp only [nodeSum_append, List.map_nil, nodeSum_nil, Nat.add_zero]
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
  have hp : nodeSum (indic T.physNode) physical = stemTotal M stem + leafTotal M fringe (· + 2) := by
    rw [nodeSum_perm _ W.phys, nodeSum_flatMap]
    unfold stemTotal leafTotal
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    rw [nodeSum_append, T.nodeSum_physNode_linkNodes, nodeSum_flatMap]
    congr 1
    congr 1
    refine List.map_congr_left fun f hf => ?_
    exact T.nodeSum_physNode_leaf f (W.leaves k hk f hf).1
  have ho : nodeSum (indic T.physNode) old = 0 := nodeSum_eq_zero _ _ fun v hv => by simp [indic, oldP v hv]
  omega

/-- **The decoders of a written state** are its fringe leaves. -/
theorem WrittenData.decoderNodeCount_eq {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldP : ∀ v ∈ old, T.physNode v = false) :
    T.decoderNodeCount m = leafTotal M fringe (fun _ => 1) := by
  rw [T.decoderNodeCount_eq, nodeSum_perm _ W.nodes]
  simp only [nodeSum_append, List.map_nil, nodeSum_nil, Nat.add_zero]
  have hc : nodeSum (indic T.decNode) (M.corners T.L hostIn) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    simp [indic, cornerLabel_eq, T.decNode_corner]
  have hk : nodeSum (indic T.decNode) (M.copies T.L legs) = 0 := by
    refine nodeSum_eq_zero _ _ fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    simp [indic, T.decNode_copy]
  have hp : nodeSum (indic T.decNode) physical = leafTotal M fringe (fun _ => 1) := by
    rw [nodeSum_perm _ W.phys, nodeSum_flatMap]
    unfold leafTotal
    congr 1
    refine List.map_congr_left fun k hk => ?_
    rw [nodeSum_append, nodeSum_eq_zero _ _ fun v hv => by simp [indic, T.decNode_linkNodes _ _ _ v hv],
      nodeSum_flatMap, Nat.zero_add]
    congr 1
    refine List.map_congr_left fun f hf => ?_
    exact T.nodeSum_decNode_leaf f (W.leaves k hk f hf).1
  have ho : nodeSum (indic T.decNode) old = 0 := nodeSum_eq_zero _ _ fun v hv => by
    have := T.indic_decNode_le v
    have h0 : indic T.physNode v = 0 := by simp [indic, oldP v hv]
    omega
  omega

end ReplayTable

/-! ## The stems and the fringe leaves through the steps -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The clearing pass adds at most one stem link. -/
theorem clearPassD_stemTotal (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ) :
    stemTotal M (T.clearPassD M D i b kk e₀).stem ≤ stemTotal M D.stem + 1 := by
  unfold clearPassD
  split_ifs with h
  · omega
  · dsimp only
    have e := stemTotal_update M D.stem (passedStem D.stem i (sweepName b kk 0) (legName (M.name i))
      (sweepName b kk 1) (sweepName b kk 2)) hi fun k ki => by simp [passedStem, ki]
    have l : (passedStem D.stem i (sweepName b kk 0) (legName (M.name i)) (sweepName b kk 1)
        (sweepName b kk 2) i).length = (D.stem i).length + 1 := by simp [passedStem]
    omega

/-- The clearing pass keeps the leaf total. -/
theorem clearPassD_leafTotal (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D : ClearData) {i : ℕ}
    (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ) (g : ℕ → ℕ) :
    leafTotal M (T.clearPassD M D i b kk e₀).fringe g = leafTotal M D.fringe g := by
  unfold clearPassD
  split_ifs with h
  · rfl
  · dsimp only
    obtain ⟨jB, fj⟩ := col.face_prev hi
    have ji : M.pair (M.rotBefore i) ≠ i := by
      intro e
      have := face_pred_ne col sh ((M.mem_blackDarts i).mp hi).1
      rw [← e, fj] at this
      exact this (by rw [e])
    have key := sum_update2 M.blackDarts M.blackDarts_nodup hi jB ji.symm
      (fun k => ((D.fringe k).map fun f => g f.links.length).sum)
      (fun k => ((passedFringe M D.hostIn D.fringe (passName b kk 3 ((D.fringe i).flatMap leafOld)) i k).map
        fun f => g f.links.length).sum)
      (fun k _ ki kj => by simp [passedFringe, ki, kj])
    have Fi : ((passedFringe M D.hostIn D.fringe (passName b kk 3 ((D.fringe i).flatMap leafOld)) i i).map
        fun f => g f.links.length).sum = 0 := by simp [passedFringe]
    have Fj : ((passedFringe M D.hostIn D.fringe (passName b kk 3 ((D.fringe i).flatMap leafOld)) i
        (M.pair (M.rotBefore i))).map fun f => g f.links.length).sum =
        ((D.fringe (M.pair (M.rotBefore i))).map fun f => g f.links.length).sum +
          ((D.fringe i).map fun f => g f.links.length).sum := by
      simp only [passedFringe, ji, ↓reduceIte, List.map_append, List.sum_append]
      rw [sum_shiftPath, sum_renameLeaf]
    unfold leafTotal
    omega

/-- Rotating keeps the stems. -/
theorem rotateD_stem (D : ClearData) (v : ℕ) (l' : List ℕ) : (T.rotateD D v l').stem = D.stem := rfl

/-- Rotating keeps the fringes. -/
theorem rotateD_fringe (D : ClearData) (v : ℕ) (l' : List ℕ) : (T.rotateD D v l').fringe = D.fringe := rfl

/-- Clearing a root adds at most one stem link per black dart. -/
theorem clearRootD_stemTotal (M : LiveMap) (D : ClearData) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ) :
    stemTotal M (T.clearRootD M D i ds b kk e₀).stem ≤ stemTotal M D.stem + M.blackDarts.length := by
  unfold clearRootD
  split_ifs with h
  · omega
  · dsimp only
    have hle : (M.blackDarts.map fun k => (clearedStem D.root D.stem i (sweepName b kk 0)
        (clearChain b kk (ds.map D.root) 0) k).length).sum ≤
        (M.blackDarts.map fun k => (D.stem k).length).sum + 1 * M.blackDarts.length :=
      sum_le_sum_add M.blackDarts _ _ 1 fun k _ => by
        simp only [clearedStem]
        split_ifs
        · simp
        · simp only [List.length_append]
          have key : ∀ o : Option StripLink, o.toList.length ≤ 1 := fun o => by cases o <;> simp
          have := key ((clearLinks (sweepName b kk 0) (revChain (clearChain b kk (ds.map D.root) 0))).lookup
            (D.root k))
          omega
    unfold stemTotal
    omega

/-- Clearing a root keeps the fringes. -/
theorem clearRootD_fringe (M : LiveMap) (D : ClearData) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ) :
    (T.clearRootD M D i ds b kk e₀).fringe = D.fringe := by
  unfold clearRootD
  split_ifs <;> rfl

/-- Inserting a root adds exactly one stem link. -/
theorem insertRootD_stemTotal (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (others : List ℕ)
    (b kk e₀ : ℕ) : stemTotal M (T.insertRootD M D i others b kk e₀).stem = stemTotal M D.stem + 1 := by
  have e := stemTotal_update M D.stem (Function.update D.stem i
    ((sweepName b kk 1, sweepName b kk 2, D.root i, false) :: D.stem i)) hi fun k ki => Function.update_of_ne ki _ _
  simp only [Function.update_self, List.length_cons] at e
  show stemTotal M (Function.update D.stem i ((sweepName b kk 1, sweepName b kk 2, D.root i, false) :: D.stem i)) = _
  omega

/-- Inserting a root keeps the fringes. -/
theorem insertRootD_fringe (M : LiveMap) (D : ClearData) (i : ℕ) (others : List ℕ) (b kk e₀ : ℕ) :
    (T.insertRootD M D i others b kk e₀).fringe = D.fringe := rfl

/-- Bundling a root adds at most one stem link. -/
theorem bundleRootD_stemTotal (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ) :
    stemTotal M (T.bundleRootD M D i b kk e₀).stem ≤ stemTotal M D.stem + 1 := by
  have e := stemTotal_update M D.stem (bundledStem D.stem i (sweepName b kk 3, sweepName b kk 4,
    legName (M.name i), true)) hi fun k ki => by simp [bundledStem, ki]
  simp only [bundledStem, ↓reduceIte, List.length_singleton] at e
  show stemTotal M (bundledStem D.stem i (sweepName b kk 3, sweepName b kk 4, legName (M.name i), true)) ≤ _
  omega

/-- Bundling a root keeps the fringes. -/
theorem bundleRootD_fringe (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    (T.bundleRootD M D i b kk e₀).fringe = D.fringe := rfl

/-- Bundling a corner adds at most one stem link. -/
theorem bundleCornerD_stemTotal (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b kk e₀ : ℕ) :
    stemTotal M (T.bundleCornerD M D i b kk e₀).stem ≤ stemTotal M D.stem + 1 := by
  have e := stemTotal_update M D.stem (bundledStem D.stem i (sweepName b kk 3, sweepName b kk 4,
    legName (M.name i), false)) hi fun k ki => by simp [bundledStem, ki]
  simp only [bundledStem, ↓reduceIte, List.length_singleton] at e
  show stemTotal M (bundledStem D.stem i (sweepName b kk 3, sweepName b kk 4, legName (M.name i), false)) ≤ _
  omega

/-- Bundling a corner keeps the fringes. -/
theorem bundleCornerD_fringe (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    (T.bundleCornerD M D i b kk e₀).fringe = D.fringe := rfl

/-- The exit adds a bounded number of stem links. -/
theorem exitD_stemTotal (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (pre : List StripLink)
    (hpre : pre.length ≤ (D.stem i).length) (y₁ y₂ ω r x r'' : ℕ) :
    stemTotal M (T.exitD M D i pre y₁ y₂ ω r x r'').stem ≤ stemTotal M D.stem + 2 := by
  have e := stemTotal_update M D.stem (Function.update D.stem i (exitStem pre y₁ y₂ x r r'' (legName (M.name i)))) hi
    fun k ki => Function.update_of_ne ki _ _
  have hl : (exitStem pre y₁ y₂ x r r'' (legName (M.name i))).length = pre.length + 2 := by simp [exitStem]
  simp only [Function.update_self, hl] at e
  show stemTotal M (Function.update D.stem i (exitStem pre y₁ y₂ x r r'' (legName (M.name i)))) ≤ _
  omega

end ReplayTable

/-- Ungluing keeps the stems. -/
theorem unglueD_stem (D : ClearData) (v : MacroVertex) (rest : List MacroVertex) (vb J : Expr) (κ ω x y r f : ℕ) :
    (unglueD D v rest vb J κ ω x y r f).stem = D.stem := rfl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## The clearing and the gather -/

/-- The preparation of the clearing of tag 3 adds at most two stem links per black dart plus four. -/
theorem tag3ClearP_stemTotal (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ)
    (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts) :
    stemTotal M (T.tag3ClearP M D₀ d b e₀ dsx dsy).stem ≤ stemTotal M D₀.stem + 2 * M.blackDarts.length + 4 := by
  unfold tag3ClearP
  dsimp only
  generalize hD₁ : T.clearPassD M D₀ (M.bigonP d) b 0 e₀ = D₁
  have h₁ : stemTotal M D₁.stem ≤ stemTotal M D₀.stem + 1 := hD₁ ▸ T.clearPassD_stemTotal M D₀ pDB b 0 e₀
  generalize hD₂ : T.clearPassD M D₁ (M.bigonQ d) b 1 e₀ = D₂
  have h₂ : stemTotal M D₂.stem ≤ stemTotal M D₁.stem + 1 := hD₂ ▸ T.clearPassD_stemTotal M D₁ qDB b 1 e₀
  generalize hD₃ : T.clearRootD M (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d)))
    ((M.face (M.bigonQ d) :: dsx).map D₂.root)) (M.face (M.bigonQ d)) dsx b 2 e₀ = D₃
  have h₃ : stemTotal M D₃.stem ≤ stemTotal M D₂.stem + M.blackDarts.length := hD₃ ▸
    T.clearRootD_stemTotal M (T.rotateD D₂ _ _) _ dsx b 2 e₀
  generalize hD₄ : T.clearRootD M (T.rotateD D₃ (M.vertex (M.face (M.bigonP d)))
    ((M.face (M.bigonP d) :: dsy).map D₃.root)) (M.face (M.bigonP d)) dsy b 3 e₀ = D₄
  have h₄ : stemTotal M D₄.stem ≤ stemTotal M D₃.stem + M.blackDarts.length := hD₄ ▸
    T.clearRootD_stemTotal M (T.rotateD D₃ _ _) _ dsy b 3 e₀
  split_ifs
  · refine (T.bundleRootD_stemTotal M _ pDB b 5 e₀).trans ?_
    rw [T.insertRootD_stemTotal M _ pDB, rotateD_stem]
    omega
  · refine (T.bundleRootD_stemTotal M _ pDB b 5 e₀).trans ?_
    omega

/-- The clearing of tag 3 adds at most two stem links per black dart plus five. -/
theorem tag3ClearD_stemTotal (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ)
    (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts) :
    stemTotal M (T.tag3ClearD M D₀ d b e₀ dsx dsy).stem ≤ stemTotal M D₀.stem + 2 * M.blackDarts.length + 5 := by
  have h := T.tag3ClearP_stemTotal M D₀ d b e₀ dsx dsy pDB qDB
  unfold tag3ClearD
  dsimp only
  split_ifs
  · rw [T.insertRootD_stemTotal M _ qDB, rotateD_stem]
    omega
  · refine (T.bundleCornerD_stemTotal M _ qDB b 7 e₀).trans ?_
    omega

/-- The preparation of the clearing of tag 3 keeps the leaf total. -/
theorem tag3ClearP_leafTotal (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (dsx dsy : List ℕ) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (g : ℕ → ℕ) : leafTotal M (T.tag3ClearP M D₀ d b e₀ dsx dsy).fringe g = leafTotal M D₀.fringe g := by
  unfold tag3ClearP
  dsimp only
  split_ifs <;>
  · simp only [bundleRootD_fringe, insertRootD_fringe, rotateD_fringe, clearRootD_fringe]
    rw [T.clearPassD_leafTotal M col sh _ qDB, T.clearPassD_leafTotal M col sh _ pDB]

/-- The clearing of tag 3 keeps the leaf total. -/
theorem tag3ClearD_leafTotal (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (dsx dsy : List ℕ) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (g : ℕ → ℕ) : leafTotal M (T.tag3ClearD M D₀ d b e₀ dsx dsy).fringe g = leafTotal M D₀.fringe g := by
  have h := T.tag3ClearP_leafTotal M col sh D₀ d b e₀ dsx dsy pDB qDB g
  unfold tag3ClearD
  dsimp only
  split_ifs
  · rw [insertRootD_fringe, rotateD_fringe, h]
  · rw [bundleCornerD_fringe, h]

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- Fusion keeps the stems. -/
theorem fuseD_stem (D : ClearData) (O rest : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    (X.fuseD D O rest IO Bd).stem = D.stem := rfl

/-- The owner gather adds at most two stem links. -/
theorem ownerGatherD_stemTotal (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (qB : M.bigonQ d ∈ M.blackDarts) :
    stemTotal M (X.ownerGatherD M D d b kk O rest IO Bd).1.stem ≤ stemTotal M D.stem + 2 := by
  unfold ownerGatherD
  split
  · dsimp only
    rw [fuseD_stem]
    omega
  · dsimp only
    refine (T.exitD_stemTotal M _ qB _ ?_ _ _ _ _ _ _).trans ?_
    · rw [unglueD_stem, fuseD_stem, List.length_dropLast]
      omega
    · rw [unglueD_stem, fuseD_stem]

/-- The owner gather keeps the fringes. -/
theorem ownerGatherD_fringe (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : (X.ownerGatherD M D d b kk O rest IO Bd).1.fringe = D.fringe := by
  unfold ownerGatherD
  split <;> rfl

/-- The preparation of the chord gather adds at most four stem links. -/
theorem chordGatherPre_stemTotal (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) (qB : M.bigonQ d ∈ M.blackDarts) :
    stemTotal M (X.chordGatherPre M D d b u w O rest IO).1.stem ≤ stemTotal M D.stem + 4 := by
  unfold chordGatherPre
  split_ifs
  · have := X.ownerGatherD_stemTotal M D d b 8 O rest IO [(u, false), (w, true)] qB
    dsimp only
    omega
  · unfold chordGatherTwo
    dsimp only
    refine (X.ownerGatherD_stemTotal M _ d b _ _ _ _ _ qB).trans ?_
    have := X.ownerGatherD_stemTotal M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (unlinkedNames IO O u) [(w, true)] qB
    omega

/-- The preparation of the chord gather keeps the fringes. -/
theorem chordGatherPre_fringe (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) : (X.chordGatherPre M D d b u w O rest IO).1.fringe = D.fringe := by
  unfold chordGatherPre
  split_ifs
  · exact X.ownerGatherD_fringe M D d b 8 O rest IO _
  · unfold chordGatherTwo
    dsimp only
    rw [X.ownerGatherD_fringe, X.ownerGatherD_fringe]

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The strips after the clearing and the gather of a white bigon** grow by at most twice the black darts and ten. -/
theorem tag3Gathered_stemTotal (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts) :
    stemTotal M (T.tag3Gathered X M D₀ d b e₀ rest).stem ≤ stemTotal M D₀.stem + 2 * M.blackDarts.length + 10 := by
  have h₁ : stemTotal M (T.tag3ClearedD M D₀ d b e₀).stem ≤ stemTotal M D₀.stem + 2 * M.blackDarts.length + 5 :=
    T.tag3ClearD_stemTotal M D₀ d b e₀ _ _ pDB qDB
  have h₂ := X.chordGatherPre_stemTotal M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)) qDB
  have h₃ := T.bundleCornerD_stemTotal M (T.tag3GatherPre X M D₀ d b e₀ rest).1 qDB b
    (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 e₀
  unfold tag3Gathered
  unfold tag3GatherPre at h₃ ⊢
  omega

/-- **The fringe leaves after the clearing and the gather of a white bigon** are those before, moved. -/
theorem tag3Gathered_leafTotal (X : T.FoldedExtraction) (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (rest : List MacroVertex) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (g : ℕ → ℕ) : leafTotal M (T.tag3Gathered X M D₀ d b e₀ rest).fringe g = leafTotal M D₀.fringe g := by
  unfold tag3Gathered tag3GatherPre
  rw [bundleCornerD_fringe, FoldedExtraction.chordGatherPre_fringe]
  exact T.tag3ClearD_leafTotal M col sh D₀ d b e₀ _ _ pDB qDB g

end ReplayTable

end SymPlGH.Record.Direct
