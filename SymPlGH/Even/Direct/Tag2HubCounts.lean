module

public import SymPlGH.Even.Direct.Tag2Counts
public import SymPlGH.Even.Direct.Leaf.LeafNextData
public import SymPlGH.Even.Direct.Tag0ACounts

/-!
# The counts after the black leaf petal at a hub of degree at least three

Lemmas 14.9 and 14.23 (the count). After the black leaf
petal at a hub of degree at least three the state writes the live map after the vertex cut with the detached COPY node
of the leaf and its grafted decoders (`WrittenGrafts`, at the data `hostInPetal`, …, `fringePetal`). The black darts
after the cut are those before other than `d` and `e = face d` (`blackLeaf_sum`). A dart keeps its fringe leaves, the
dart before `ay` receives the leaves slid to the hub (`tag2Fringe_sum`), and a stem receives at most the three strips of
the clearings at the hub (`tag2Stem_length_le`). Every leaf of the interval either slides to the hub with one more strip
(`sweepSlidU2_counts`) or is grafted onto the COPY node of the leaf with at most three more strips
(`sweepGraftsV_counts`, `clearGraft_links_le`). So the move writes no new decoder and adds at most five physical nodes
per dart, two per decoder and one (`ReplayTable.tag2Hub_counts`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The leaves slid to the hub by the sweep** are at most the leaves of the shore of the hub, each with one more
strip. -/
theorem sweepSlidU2_counts (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide),
    (sweepSlidU2 s base n k fs U V).length ≤ (fs.map fun f => if f.shore = s then 1 else 0).sum ∧
      ((sweepSlidU2 s base n k fs U V).map fun f => f.links.length + 2).sum ≤
        (fs.map fun f => if f.shore = s then f.links.length + 3 else 0).sum
  | 0, _, _, _, _ => by simp [sweepSlidU2]
  | _ + 1, _, [], _, _ => by simp [sweepSlidU2]
  | n + 1, k, f :: rest, U, V => by
      by_cases hf : f.shore = s
      · obtain ⟨h₁, h₂⟩ := sweepSlidU2_counts s base n (k + 1) rest { U with y₁ := sweepName base k 0 } V
        simp only [sweepSlidU2, hf, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons,
          length_renameAll_links, slideLeafBefore, List.length_append, List.length_nil]
        omega
      · obtain ⟨h₁, h₂⟩ := sweepSlidU2_counts s base n (k + 2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k + 1) 0, others := V.others ++ [sweepName base (k + 1) 1] }
        have e₁ : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => if f.shore = s then 1 else 0).sum = (rest.map fun f => if f.shore = s then 1 else 0).sum :=
          sum_shiftRename (fun t _ => if t = s then 1 else 0) _ _ _ rest
        have e₂ : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => if f.shore = s then f.links.length + 3 else 0).sum =
            (rest.map fun f => if f.shore = s then f.links.length + 3 else 0).sum :=
          sum_shiftRename (fun t l => if t = s then l + 3 else 0) _ _ _ rest
        simp only [sweepSlidU2, hf, ↓reduceIte, List.map_cons, List.sum_cons]
        omega

/-- The sums over the black darts after the cut of a black leaf petal are the sums over the black darts before other
than `d` and `face d`. -/
theorem blackLeaf_sum {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (bl : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (F : ℕ → ℕ) :
    (M'.blackDarts.map fun k => F (srcA M d k)).sum =
      ((M.blackDarts.filter fun i => decide (i ∉ [d, M.face d])).map F).sum := by
  rw [← blackLeaf_survivors col sh bl step, List.map_map]
  rfl

section Data

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- **A stem after the black leaf petal** has at most the three strips of the clearings at the hub more. -/
theorem tag2Stem_length_le (o : ℕ) :
    (tag2Stem M hostIn legs root stem fringe d b o).length ≤ (stem o).length + 3 := by
  unfold tag2Stem
  split_ifs
  · exact Option.length_toList_le.trans (by omega)
  · exact length_three_toList_le _ _ _ _
  · omega

/-- The fringe leaves of a dart after the black leaf petal: its leaves and, at the dart before `ay`, the leaves slid to
the hub. -/
theorem tag2Fringe_sum (g : ℕ → ℕ) (o : ℕ) :
    ((tag2Fringe M hostIn legs root stem fringe d b o).map fun f => g f.links.length).sum =
      ((fringe o).map fun f => g f.links.length).sum +
        (if o = M.pair (M.rot (M.face d)) then
          ((tag2SlidU M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum else 0) := by
  unfold tag2Fringe
  split_ifs <;> simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil, sum_map_renameAll]

/-- The detached COPY node after the black leaf petal at a hub of degree at least three is at most one. -/
theorem detachedPetal_length : (detachedPetal M hostIn legs root stem fringe d b).length ≤ 1 := by
  unfold detachedPetal
  split_ifs <;> simp

end Data

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The black leaf petal at a hub of degree at least three writes no decoder and adds at most five physical nodes per
dart, two per decoder and one** (Lemmas 14.9 and 14.23). -/
theorem tag2Hub_counts (M M' : LiveMap) (m m' : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (bl : M.BlackLeafAt d) (b : ℕ) {physical' old' : List MacroVertex}
    (W' : WrittenGrafts T M' m' (hostInPetal M hostIn legs root stem fringe d b)
      (legsPetal M hostIn legs root stem fringe d b) (detachedPetal M hostIn legs root stem fringe d b)
      (graftsPetal M hostIn legs root stem fringe d b) physical' old' (rootPetal M hostIn legs root stem fringe d b)
      (stemPetal M hostIn legs root stem fringe d b) (fringePetal M hostIn legs root stem fringe d b))
    (oldNP' : ∀ v ∈ old', T.physNode v = false)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    T.decoderNodeCount m' ≤ T.decoderNodeCount m ∧
      T.physNodeCount m' ≤ T.physNodeCount m + 5 * M.count + 2 * T.decoderNodeCount m + 1 := by
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  have P₁ := WrittenGrafts.physNodeCount_eq T W' oldNP'
  have D₁ := WrittenGrafts.decoderNodeCount_eq T W' oldNP'
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-, -, -, -, ed, -⟩ := bl.facts col sh
  have inB := bl.readDarts col sh
  have hd : d ∈ M.blackDarts := inB d (by simp)
  have he : M.face d ∈ M.blackDarts := inB _ (by simp)
  have hde : d ≠ M.face d := fun h => ed h.symm
  have ndF := M.blackDarts_nodup.filter fun i => decide (i ∉ [d, M.face d])
  -- the leaves after the move
  have hLeaf : ∀ g : ℕ → ℕ, leafTotal M' (fringePetal M hostIn legs root stem fringe d b) g +
      ((fringe d).map fun f => g f.links.length).sum + ((fringe (M.face d)).map fun f => g f.links.length).sum ≤
      leafTotal M fringe g + ((tag2SlidU M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum := by
    intro g
    have e₁ : leafTotal M' (fringePetal M hostIn legs root stem fringe d b) g =
        ((M.blackDarts.filter fun i => decide (i ∉ [d, M.face d])).map fun o =>
          ((tag2Fringe M hostIn legs root stem fringe d b o).map fun f => g f.links.length).sum).sum :=
      blackLeaf_sum col sh bl step (fun o => ((tag2Fringe M hostIn legs root stem fringe d b o).map
        fun (f : FringeLeaf) => g f.links.length).sum)
    have e₂ := sum_filter_pair (fun o => ((fringe o).map fun f => g f.links.length).sum) M.blackDarts_nodup hd he hde
    have s₁ := sum_map_ite_le (a := M.pair (M.rot (M.face d)))
      (X := ((tag2SlidU M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum) ndF
    rw [e₁]
    simp only [tag2Fringe_sum, List.sum_map_add]
    unfold leafTotal
    omega
  have L₁ := hLeaf fun _ => 1
  have L₂ := hLeaf (· + 2)
  -- the stems after the move
  have hS : stemTotal M' (stemPetal M hostIn legs root stem fringe d b) ≤
      stemTotal M stem + 3 * M.blackDarts.length := by
    have e₁ : stemTotal M' (stemPetal M hostIn legs root stem fringe d b) =
        ((M.blackDarts.filter fun i => decide (i ∉ [d, M.face d])).map fun o =>
          (tag2Stem M hostIn legs root stem fringe d b o).length).sum :=
      blackLeaf_sum col sh bl step (fun o => (tag2Stem M hostIn legs root stem fringe d b o).length)
    rw [e₁]
    refine (List.sum_le_sum fun o _ => tag2Stem_length_le M hostIn legs root stem fringe d b o).trans ?_
    refine (sum_filter_le (fun o => (stem o).length + 3) _ _).trans ?_
    rw [SymPlGH.Core.sum_map_add_const (fun o => (stem o).length) 3]
    unfold stemTotal
    omega
  -- the leaves of the interval: slid to the hub or grafted
  obtain ⟨u₁, u₂⟩ := sweepSlidU2_counts (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
  obtain ⟨v₁, v₂⟩ := sweepGraftsV_counts (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have c₁ := sum_shore_split (M.shore (M.face d)) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)
    (fun _ => le_rfl) (tag1Interval M hostIn fringe d b)
  have c₂ := sum_shore_split (M.shore (M.face d)) (fun f => f.links.length + 3) (fun f => f.links.length + 3)
    (fun f => f.links.length + 3) (fun _ => le_rfl) (fun _ => le_rfl) (tag1Interval M hostIn fringe d b)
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
      (petalLegsV M hostIn legs root stem fringe d b) 0))
    (sweepGraftsV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
      (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d))))
  have hG₁ : (graftsPetal M hostIn legs root stem fringe d b).length ≤
      ((tag1Interval M hostIn fringe d b).map fun f => if f.shore = M.shore (M.face d) then 0 else 1).sum := by
    unfold graftsPetal
    rw [List.length_map]
    exact v₁
  have hG₂ : ((graftsPetal M hostIn legs root stem fringe d b).map fun g => g.links.length + 1).sum ≤
      ((tag1Interval M hostIn fringe d b).map fun f => if f.shore = M.shore (M.face d) then 0 else
        f.links.length + 3).sum +
      ((tag1Interval M hostIn fringe d b).map fun f => if f.shore = M.shore (M.face d) then 0 else 1).sum := by
    unfold graftsPetal
    omega
  have hU₁ : (tag2SlidU M hostIn legs root stem fringe d b).length ≤
      ((tag1Interval M hostIn fringe d b).map fun f => if f.shore = M.shore (M.face d) then 1 else 0).sum := u₁
  have hU₂ : ((tag2SlidU M hostIn legs root stem fringe d b).map fun f => f.links.length + 2).sum ≤
      ((tag1Interval M hostIn fringe d b).map fun f => if f.shore = M.shore (M.face d) then f.links.length + 3
        else 0).sum := u₂
  have il := tag1Interval_length M hostIn fringe d b
  have is₂ := tag1Interval_sum M hostIn fringe d b (· + 2)
  have is₁ := tag1Interval_sum M hostIn fringe d b (fun _ => 1)
  have hdet := detachedPetal_length M hostIn legs root stem fringe d b
  -- the darts and the vertices
  have c' := count_le_of_vertexCut step
  have b' := length_blackDarts_le M'
  have v' := length_vertexReps_le M'
  have bM := length_blackDarts_le M
  have D₂ := sum_filter_pair (fun o => ((fringe o).map fun _ => 1).sum) M.blackDarts_nodup hd he hde
  have hLT1 : leafTotal M fringe (fun _ => 1) = (M.blackDarts.map fun o => (fringe o).length).sum := by
    unfold leafTotal
    simp only [sum_map_one]
  simp only [sum_map_one] at L₁ D₂ is₁ c₁
  constructor
  · omega
  · omega

end ReplayTable

end SymPlGH.Record.Direct
