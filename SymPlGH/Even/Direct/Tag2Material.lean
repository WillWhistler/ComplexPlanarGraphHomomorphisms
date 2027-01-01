module

public import SymPlGH.Even.Direct.Tag2NamesRun

/-!
# The material of the move of tag 2

Lemmas 14.9 and 14.23 (the count). In a written state the
interval of the black leaf petal at `d` holds the fringe leaves of `d` and of `e = face d`, two distinct black darts, so
it has at most the decoders and its weight is at most the physical nodes. The preparation reads the leaves of `d`, the
legs of the COPY node of the hub but two and the stems of `d`, `e` and `rot (rot e)`: at most four times the physical
nodes, the darts and twenty (`ReplayTable.tag2_material_le`). So the bound on the growth of the move is at most a square
of the darts, the physical nodes and the decoders (`ReplayTable.tag2GrowBound_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The material of the black leaf petal is bounded by the counts of the drawing** (Lemma 14.23):
the interval has at most
the decoders, its weight is at most the physical nodes, and the preparation reads at most four times the physical
nodes, the darts and twenty. -/
theorem tag2_material_le (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (bl : M.BlackLeafAt d) (b : ℕ) :
    (tag1Interval M hostIn fringe d b).length ≤ T.decoderNodeCount m ∧
      ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum ≤ T.physNodeCount m ∧
      tag2PrepCount M legs root stem fringe d ≤ 4 * T.physNodeCount m + M.count + 20 := by
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  have col := W.coloured
  obtain ⟨-, -, -, -, ed, -⟩ := bl.facts col W.shored
  have inB := bl.readDarts col W.shored
  have hd : d ∈ M.blackDarts := inB d (by simp)
  have he : M.face d ∈ M.blackDarts := inB _ (by simp)
  have hay : M.rot (M.rot (M.face d)) ∈ M.blackDarts := inB _ (by simp)
  have hde : d ≠ M.face d := fun h => ed h.symm
  have D₂ := sum_filter_pair (fun o => ((fringe o).map fun _ => 1).sum) M.blackDarts_nodup hd he hde
  have L₂ := sum_filter_pair (fun o => ((fringe o).map fun f => f.links.length + 2).sum) M.blackDarts_nodup hd he
    hde
  have il := tag1Interval_length M hostIn fringe d b
  have is₂ := tag1Interval_sum M hostIn fringe d b (· + 2)
  have sd := stem_le_stemTotal M stem hd
  have se := stem_le_stemTotal M stem he
  have say := stem_le_stemTotal M stem hay
  have oy : (tag1OthersY M legs root d).length ≤ M.blackDarts.length := by
    have := W.legs_vertex_le (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp he).1)
    have e := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).length_eq
    simp only [tag1OthersY, List.length_drop]
    omega
  have bM := length_blackDarts_le M
  have hLT1 : leafTotal M fringe (fun _ => 1) = (M.blackDarts.map fun o => (fringe o).length).sum := by
    unfold leafTotal
    simp only [sum_map_one]
  have hLT2 : leafTotal M fringe (· + 2) =
      (M.blackDarts.map fun o => ((fringe o).map fun f => f.links.length + 2).sum).sum := rfl
  simp only [sum_map_one] at D₂
  refine ⟨by omega, by omega, ?_⟩
  unfold tag2PrepCount
  omega

/-- **The bound on the growth of the black leaf petal** is at most a square of the darts, the physical nodes and the
decoders. -/
theorem tag2GrowBound_le (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (bl : M.BlackLeafAt d) (b : ℕ) :
    tag2GrowBound M hostIn legs root stem fringe d b ≤
      440 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) ^ 2 := by
  obtain ⟨hN, hL, hY⟩ := T.tag2_material_le M m hostIn legs physical old root stem fringe W oldNP d bl b
  have hN' : (tag1Interval M hostIn fringe d b).length + 4 ≤
      4 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) := by omega
  have hX : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d + 30 ≤
      110 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) := by omega
  calc tag2GrowBound M hostIn legs root stem fringe d b ≤
        (4 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1)) *
          (110 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1)) := Nat.mul_le_mul hN' hX
    _ = 440 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) ^ 2 := by ring

end ReplayTable

end SymPlGH.Record.Direct
