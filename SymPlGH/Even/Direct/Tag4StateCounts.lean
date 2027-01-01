module

public import SymPlGH.Even.Direct.Tag4Counts
public import SymPlGH.Even.Direct.White.WhitePetalStateShape
public import SymPlGH.Even.Direct.Tag3.Tag3GrowthAux

/-!
# The counts of the move of a white petal on a route-typed shape

Lemmas 14.11 and 14.23 (the count). At a white petal whose hub
has degree at least four, on a route-typed shape, the drawing after the move is written at the live map after the cut
with the data after the move, in each of the three cases of the move (the bare front, the clear, the fold); its old
nodes are the old nodes, renamed, with the junctions of the move partitioned into the interior and the rest
(`ReplayTable.tag4Interior_split`), the interior being kept at a clear and fused into one owner at a fold. So the move
writes at most one decoder, at most twice the darts and two physical nodes more, and grows the macro size by at most
twenty times the darts, the physical nodes and two (`ReplayTable.Shape.tag4State_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The old nodes outside the interior and the interior** add up, for any count kept by renaming, to the old nodes
and the junctions. -/
theorem tag4OldOut_interior_nodeSum (f : MacroVertex → ℕ) (hf : ∀ (σ : ℕ → ℕ) v, f (renameNode σ v) = f v)
    (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    nodeSum f (T.tag4OldOut M hostIn legs root stem fringe old d base m) +
        nodeSum f (T.tag4Interior M hostIn legs root stem fringe d base m) =
      nodeSum f old + nodeSum f (T.tag4Junctions M hostIn legs root stem fringe d base m) := by
  have h := T.tag4Interior_split R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb step oldNP
  have e := nodeSum_perm f h
  rw [nodeSum_append, nodeSum_append, nodeSum_map f _ (hf _) old] at e
  omega

/-- Renaming keeps the recipe sum. -/
theorem recipeSum_renameNode (σ : ℕ → ℕ) (l : List MacroVertex) : recipeSum (l.map (renameNode σ)) = recipeSum l :=
  nodeSum_map MacroVertex.recipeCount (renameNode σ) (fun _ => rfl) l

/-- The junctions of the move carry five constructors each. -/
theorem recipeSum_tag4Junctions_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) :
    recipeSum (T.tag4Junctions M hostIn legs root stem fringe d base m) ≤ 30 := by
  unfold tag4Junctions petalJunctions recipeSum
  split_ifs <;> simp [nodeSum_cons, recipeCount_junction, recipeCount_unjunction]

/-- The owner of the gathered interior has twelve constructors and those of the map of the fused node. -/
theorem recipeCount_tag4FoldOwner (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (ω : ℕ) :
    (T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω).recipeCount ≤
      12 + (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1, false)]).2.map.nodeCount := by
  unfold tag4FoldOwner FoldedExtraction.gatherOwner
  cases M.shore (M.pair d) <;>
    simp only [MacroVertex.recipeCount, unglueFirst, unglueLast, cupSnake, Expr.nodeCount, X.nodeCount_vexprE] <;>
    omega

/-- The owner of the gathered interior reads two ribbons. -/
theorem nodeSum_tag4FoldOwner (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (ω : ℕ)
    (σ : ℕ → ℕ) :
    nodeSum (fun v => 1 + v.2.length) ([T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω].map
      (renameNode σ)) = 3 := by
  rw [nodeSum_renameNode]
  unfold tag4FoldOwner FoldedExtraction.gatherOwner
  cases M.shore (M.pair d) <;> rfl

/-- **The counts of the move of a white petal** (Lemmas 14.11 and 14.23): at a white petal whose hub
has degree at least four
of a route-typed shape, the move writes at most one decoder, at most twice the darts and two physical nodes more, grows
the macro size by at most twenty times the darts, the physical nodes and two, and the constructors of its recipes by at
most forty-two and six hundred times the cube of twice the macro size, eight times the physical nodes and forty; its
ribbons are at most its macro size. -/
theorem Shape.tag4State_counts [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word), [(X.vacLetter ω, true), (T.L.strand s', false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    T.decoderNodeCount (T.tag4State X M hostIn legs root stem fringe d s).1 ≤ T.decoderNodeCount s.1 + 1 ∧
      T.physNodeCount (T.tag4State X M hostIn legs root stem fringe d s).1 ≤
        T.physNodeCount s.1 + 2 * M.count + 2 ∧
      (T.tag4State X M hostIn legs root stem fringe d s).1.macroSize ≤
        s.1.macroSize + 20 * (M.count + T.physNodeCount s.1 + 2) ∧
      recipeSum (T.tag4State X M hostIn legs root stem fringe d s).1.2.2 ≤
        recipeSum s.1.2.2 + 42 + 600 * (2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40) ^ 3 ∧
      (T.tag4State X M hostIn legs root stem fringe d s).1.2.1.length ≤
        (T.tag4State X M hostIn legs root stem fringe d s).1.macroSize ∧
      (¬Tag4Bare M stem fringe d →
        nodeSum (fun v => v.2.length) (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) +
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).length +
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1).length + 1 ≤
          2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40) := by
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
    ⟨shape.oldNodes v hv, shape.oldNatural v hv, shape.normalForm v hv, shape.oldPorts v hv⟩
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have typedAll := nodeTypedAt_of_routeTyped T R s typed
  obtain ⟨alt, dvlt, blt, ab, dvb, bb, -, -, -, -, -, -, -, -, -, -, -⟩ := w.facts col sh
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt, ab⟩
  have vB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt, dvb⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt, bb⟩
  obtain ⟨ds, cB, dsMem, -⟩ := W.chainAt bB s.freshBase 2
  obtain ⟨Ob₁, order⟩ := W.tag4_order w hub
  have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed vacPorts cupsOld
  -- the junctions and the old nodes
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have A₀ := WrittenData.macroSize_eq T W
  have hJ := T.nodeSum_tag4Junctions_le M hostIn legs root stem fringe d s.freshBase s.1
  have hJr := T.recipeSum_tag4Junctions_le M hostIn legs root stem fringe d s.freshBase s.1
  have hav : M.pair d ≠ M.rot d := fun e => (w.facts col sh).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
    rw [e, col.vertex_rot d w.lt])
  have hab : M.pair d ≠ M.face (M.rot d) := fun e => hub e.symm
  have lv := sum_filter_pair (fun i => ((fringe i).map fun f => f.links.length + 2).sum) M.blackDarts_nodup aB vB hav
  have sb := sum_filter_pair (fun i => (stem i).length) M.blackDarts_nodup aB bB hab
  have hW : ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum ≤
      leafTotal M fringe (· + 2) := by
    have e := sum_map_renameAll (fun x => x + 2)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))) (fringe (M.rot d))
    unfold tag4Leaves leafTotal
    rw [List.map_append, List.sum_append]
    simp only at e lv ⊢
    omega
  have hS : (stem (M.face (M.rot d))).length + (stem (M.pair d)).length ≤ stemTotal M stem := by
    unfold stemTotal
    omega
  have finish : ∀ {m' : Macro} {J Rc : ℕ}, J ≤ nodeSum (fun v => 1 + v.2.length)
      (T.tag4Junctions M hostIn legs root stem fringe d s.freshBase s.1) + 3 →
      Rc ≤ 42 + 600 * (2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40) ^ 3 →
      T.decoderNodeCount m' ≤ T.decoderNodeCount s.1 + 1 ∧ T.physNodeCount m' ≤ T.physNodeCount s.1 + 2 * M.count + 2 ∧
        m'.macroSize ≤ s.1.macroSize + 11 * M.count + 5 * (stemTotal M stem + leafTotal M fringe (· + 2)) + 10 + J ∧
        recipeSum m'.2.2 ≤ recipeSum s.1.2.2 + Rc ∧ m'.2.1.length ≤ m'.macroSize →
      T.decoderNodeCount m' ≤ T.decoderNodeCount s.1 + 1 ∧ T.physNodeCount m' ≤ T.physNodeCount s.1 + 2 * M.count + 2 ∧
        m'.macroSize ≤ s.1.macroSize + 20 * (M.count + T.physNodeCount s.1 + 2) ∧
        recipeSum m'.2.2 ≤ recipeSum s.1.2.2 + 42 + 600 * (2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40) ^ 3 ∧
        m'.2.1.length ≤ m'.macroSize := by
    intro m' J Rc hJ' hR ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₁, h₂, h₃.trans (by omega), h₄.trans (by omega), h₅⟩
  by_cases hb : Tag4Bare M stem fringe d
  · obtain ⟨-, -, -, W', -, -, -, gD⟩ := T.tag4Bare_facts R P M M' s.1 hostIn legs physical old root stem fringe W d w
      hub mates s.freshBase hbase Ob₁ order hb col' sh' step gOld shape.opposite shape.oldBased shape.plane.planar
    have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
        T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1 := by
      unfold tag4State
      rw [T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb]
      rfl
    rw [e]
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := finish (J := 0) (Rc := 0) (Nat.zero_le _) (Nat.zero_le _)
      (T.tag4_after_counts W oldNP w step W' (fun v hv => T.physNode_of_recordNode (gD v hv).1) (by simp) (by simp)
        (by rw [nodeSum_renameNode]; omega) (by rw [recipeSum_renameNode]; omega))
    exact ⟨c₁, c₂, c₃, c₄, c₅, fun h => absurd hb h⟩
  · have nb := nb_of_not_bare hb
    have splitS := T.tag4OldOut_interior_nodeSum (fun v => 1 + v.2.length) (fun σ v => by simp [renameNode]) R P M M'
      s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase hbase Ob₁ order nb step oldNP
    have splitR := T.tag4OldOut_interior_nodeSum MacroVertex.recipeCount (fun σ v => rfl) R P M M'
      s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase hbase Ob₁ order nb step oldNP
    have hio := length_bigonIO_le (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
      (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 1)
    have hsz : nodeSum (fun v => 1 + v.2.length) (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) =
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).length +
          nodeSum (fun v => v.2.length) (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) := by
      unfold nodeSum
      rw [List.sum_map_add]
      simp
    have hint : nodeSum (fun v => v.2.length) (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) +
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).length +
        (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1).length + 1 ≤
        2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40 := by
      unfold tag4IO
      omega
    cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
      obtain ⟨-, -, -, W', -, -, -, gD⟩ := T.tag4Clear_facts R P X FR M M' s.1 hostIn legs physical old root stem
        fringe W d w hub mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite
        shape.oldBased shape.plane.planar kindsOld typedAll hf
      have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
          T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
            (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1 := by
        unfold tag4State
        rw [T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
        rfl
      rw [e]
      have r₁ : nodeSum (fun v => 1 + v.2.length) (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1 ++
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).map
            (renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0)))) ≤
          nodeSum (fun v => 1 + v.2.length) old + nodeSum (fun v => 1 + v.2.length)
            (T.tag4Junctions M hostIn legs root stem fringe d s.freshBase s.1) := by
        rw [nodeSum_append, nodeSum_renameNode]
        omega
      have r₂ : recipeSum (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1 ++
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).map
            (renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0)))) ≤
          recipeSum old + 30 := by
        have := recipeSum_renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0))
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        unfold recipeSum at hJr this ⊢
        rw [nodeSum_append, this]
        omega
      obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := finish (J := nodeSum (fun v => 1 + v.2.length)
        (T.tag4Junctions M hostIn legs root stem fringe d s.freshBase s.1)) (Rc := 30) (by omega) (by omega)
        (T.tag4_after_counts W oldNP w step W' (fun v hv => T.physNode_of_recordNode (gD v hv).1) (by simp)
          (by simp) r₁ r₂)
      exact ⟨c₁, c₂, c₃, c₄, c₅, fun _ => hint⟩
    | some ω =>
      obtain ⟨-, -, -, -, W', -, -, -, gD⟩ := T.tag4Fold_facts R P X FR M M' s.1 hostIn legs physical old root stem
        fringe W d w hub mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite
        shape.oldBased shape.plane.planar kindsOld typedAll decTyped hf
      have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
          T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω := by
        unfold tag4State
        rw [T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
        rfl
      rw [e]
      have ho := T.nodeSum_tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω
        (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0))
      have hr := T.recipeCount_tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω
      have hmap := X.fusedNode_size (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) [(sweepName s.freshBase 4 1, false)]
      have hcube : (nodeSum (fun v => v.2.length) (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) +
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).length +
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1).length + 1) ^ 3 ≤
          (2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40) ^ 3 := by
        exact Nat.pow_le_pow_left hint 3
      have r₁ : nodeSum (fun v => 1 + v.2.length) (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1 ++
          [T.tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω].map
            (renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0)))) ≤
          nodeSum (fun v => 1 + v.2.length) old + (nodeSum (fun v => 1 + v.2.length)
            (T.tag4Junctions M hostIn legs root stem fringe d s.freshBase s.1) + 3) := by
        rw [nodeSum_append, ho]
        omega
      have r₂ : recipeSum (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1 ++
          [T.tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω].map
            (renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0)))) ≤
          recipeSum old + (42 + 600 * (2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40) ^ 3) := by
        have := recipeSum_renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0))
          [T.tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω]
        unfold recipeSum at hJr hmap this ⊢
        rw [nodeSum_append, this, nodeSum_cons, nodeSum_nil]
        have h600 := Nat.mul_le_mul_left 600 hcube
        omega
      obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := finish (J := nodeSum (fun v => 1 + v.2.length)
        (T.tag4Junctions M hostIn legs root stem fringe d s.freshBase s.1) + 3)
        (Rc := 42 + 600 * (2 * s.1.macroSize + 8 * T.physNodeCount s.1 + 40) ^ 3) le_rfl le_rfl
        (T.tag4_after_counts W oldNP w step W' (fun v hv => T.physNode_of_recordNode (gD v hv).1) (by simp)
          (by simp [vacLeaf]) r₁ r₂)
      exact ⟨c₁, c₂, c₃, c₄, c₅, fun _ => hint⟩

end ReplayTable

end SymPlGH.Record.Direct
