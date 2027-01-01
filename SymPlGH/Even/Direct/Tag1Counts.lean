module

public import SymPlGH.Even.Direct.Tag1Grows
public import SymPlGH.Even.Direct.Bigon.BigonWriteWritten
public import SymPlGH.Core.ListSumAffine

/-!
# The physical counts of the black bigon move

Lemmas 14.9 and 14.23 (the count). The state after the
black bigon move is written (`tag1Write_written`), so its decoders are its fringe leaves and its physical nodes are its
corners, its COPY nodes, the strips of its stems and the leaves (`WrittenData.decoderNodeCount_eq`,
`WrittenData.physNodeCount_eq`). The black darts after the cut are those before other than `d` and `e = face d`
(`blackBigon_survivors`). A dart keeps its fringe leaves, the bare corner `bx` receives the leaves slid to `V` and the
dart before `ay` those slid to `U`; the sweep slides every leaf of the interval once, with at most two more strips
(`sweepSlid_length`, `sweepSlid_weight`), and the interval holds the leaves of `d` and `e`. A stem receives at most one
strip from each of the three clearings at its vertex (`tag1Stem_length_le`). So the move writes no decoder and adds at
most five physical nodes per dart and two per decoder (`tag1Write_counts`); its interval and the material of its
preparation are bounded by the decoders, the physical nodes and the darts (`tag1GrowBound_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## Sums over lists -/

/-- Summing over a filtered list gives at most the full sum. -/
theorem sum_filter_le (F : ℕ → ℕ) (p : ℕ → Bool) : ∀ l : List ℕ, ((l.filter p).map F).sum ≤ (l.map F).sum
  | [] => le_rfl
  | a :: l => by
      have ih := sum_filter_le F p l
      rw [List.filter_cons]
      split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- Over a list with no repeats, the indicator sum at `a` is at most `X`. -/
theorem sum_map_ite_le {a X : ℕ} : ∀ {l : List ℕ}, l.Nodup → (l.map fun o => if o = a then X else 0).sum ≤ X
  | [], _ => by simp
  | o :: l, nd => by
      rw [List.nodup_cons] at nd
      simp only [List.map_cons, List.sum_cons]
      by_cases h : o = a
      · subst h
        have z : (l.map fun o' => if o' = o then X else 0).sum = 0 := List.sum_eq_zero fun x hx => by
          obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hx
          have : o' ≠ o := fun e => nd.1 (e ▸ ho')
          simp [this]
        simp [z]
      · simp only [h, ↓reduceIte, zero_add]
        exact sum_map_ite_le nd.2

/-- **The sum over a list without repetition** is the sum over the list without two of its members, and these two. -/
theorem sum_filter_pair (F : ℕ → ℕ) {l : List ℕ} (nd : l.Nodup) {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) (hij : i ≠ j) :
    ((l.filter fun k => decide (k ∉ [i, j])).map F).sum + F i + F j = (l.map F).sum := by
  have hj' : j ∈ l.erase i := (nd.mem_erase_iff).mpr ⟨hij.symm, hj⟩
  have e : l.filter (fun k => decide (k ∉ [i, j])) = (l.erase i).erase j := by
    rw [(nd.erase i).erase_eq_filter j, nd.erase_eq_filter i, List.filter_filter]
    refine List.filter_congr fun k _ => ?_
    by_cases h₁ : k = i <;> by_cases h₂ : k = j <;> simp [h₁, h₂]
  have p₁ := ((List.perm_cons_erase hi).map F).sum_eq
  have p₂ := ((List.perm_cons_erase hj').map F).sum_eq
  simp only [List.map_cons, List.sum_cons] at p₁ p₂
  rw [e]
  omega

/-- The sums over the black darts after the cut of a black bigon are the sums over the black darts before other than
`d` and `face d`. -/
theorem blackBigon_sum {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (bb : M.BlackBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (F : ℕ → ℕ) :
    (M'.blackDarts.map fun k => F (srcBigon M d k)).sum =
      ((M.blackDarts.filter fun i => decide (i ∉ [d, M.face d])).map F).sum := by
  rw [← blackBigon_survivors col bb step, List.map_map]
  rfl

/-! ## The leaves slid by the sweep -/

/-- Renaming a leaf keeps its number of links. -/
theorem length_renameAll_links (ρ : ℕ → ℕ) (f : FringeLeaf) : (f.renameAll ρ).links.length = f.links.length := by
  simp [FringeLeaf.renameAll]

/-- Renaming leaves keeps the leaf weight. -/
theorem sum_map_renameAll (g : ℕ → ℕ) (ρ : ℕ → ℕ) (l : List FringeLeaf) :
    ((l.map (FringeLeaf.renameAll ρ)).map fun f => g f.links.length).sum = (l.map fun f => g f.links.length).sum := by
  simp [List.map_map, Function.comp_def, length_renameAll_links]

/-- The sweep slides every leaf of the interval at most once. -/
theorem sweepSlid_length (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (vIn : ℕ),
    (sweepSlidU s base n k fs U V).length + (sweepSlidV s base n k fs U V vIn).length ≤ fs.length := by
  intro n
  induction n with
  | zero => intro k fs U V vIn; simp [sweepSlidU, sweepSlidV]
  | succ n ih =>
      intro k fs U V vIn
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepSlidU, sweepSlidV]
      by_cases hf : f.shore = s
      · simp only [sweepSlidU, sweepSlidV, hf, ↓reduceIte, List.length_cons]
        have := ih (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
        omega
      · simp only [sweepSlidU, sweepSlidV, hf, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
        have := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0 }
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
        rw [shiftPath_length, List.length_map] at this
        omega

/-- Every leaf slid by the sweep carries at most two more strips. -/
theorem sweepSlid_weight (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (vIn : ℕ),
    ((sweepSlidU s base n k fs U V).map fun f => f.links.length + 2).sum +
      ((sweepSlidV s base n k fs U V vIn).map fun f => f.links.length + 2).sum ≤
      (fs.map fun f => f.links.length + 2).sum + 2 * fs.length := by
  intro n
  induction n with
  | zero => intro k fs U V vIn; simp [sweepSlidU, sweepSlidV]
  | succ n ih =>
      intro k fs U V vIn
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepSlidU, sweepSlidV]
      by_cases hf : f.shore = s
      · simp only [sweepSlidU, sweepSlidV, hf, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons,
          length_renameAll_links, slideLeafBefore, List.length_append, List.length_nil]
        have := ih (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
        omega
      · simp only [sweepSlidU, sweepSlidV, hf, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons,
          List.map_append, List.sum_append, length_renameAll_links, slideLeaf, List.length_append, List.length_nil,
          List.map_nil, List.sum_nil]
        have := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0 }
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
        rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2), shiftPath_length,
          List.length_map] at this
        have hp := length_passLinks_le rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        have e : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).links =
            passLinks rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) := rfl
        rw [e]
        omega

/-! ## The data after the move -/

section Data

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The interval of tag 1 has the leaves of the two fringes. -/
theorem tag1Interval_length :
    (tag1Interval M hostIn fringe d b).length = (fringe (M.face d)).length + (fringe d).length := by
  simp [tag1Interval, shiftPath_length]

/-- The leaf weight of the interval of tag 1 is the sum of the weights of the two fringes. -/
theorem tag1Interval_sum (g : ℕ → ℕ) :
    ((tag1Interval M hostIn fringe d b).map fun f => g f.links.length).sum =
      ((fringe (M.face d)).map fun f => g f.links.length).sum + ((fringe d).map fun f => g f.links.length).sum := by
  simp only [tag1Interval, List.map_append, List.sum_append, sum_shiftPath, sum_renameLeaf]

/-- Adding three optional entries adds at most three to the length. -/
theorem length_three_toList_le {α : Type} (a b c : Option α) (l : List α) :
    (a.toList ++ b.toList ++ c.toList ++ l).length ≤ l.length + 3 := by
  simp only [List.length_append]
  have := @Option.length_toList_le α a
  have := @Option.length_toList_le α b
  have := @Option.length_toList_le α c
  omega

/-- **A stem after the move** has at most the three strips of the clearings at its vertex more. -/
theorem tag1Stem_length_le (o : ℕ) :
    (tag1Stem M hostIn legs root stem fringe d b o).length ≤ (stem o).length + 3 := by
  unfold tag1Stem
  split_ifs
  · exact Option.length_toList_le.trans (by omega)
  · exact Option.length_toList_le.trans (by omega)
  · exact length_three_toList_le _ _ _ _
  · exact length_three_toList_le _ _ _ _
  · omega

/-- The fringe leaves of a dart after the move: the slid leaves at `bx` and before `ay`, and the leaves it had. -/
theorem tag1Fringe_sum (g : ℕ → ℕ) (o : ℕ) :
    ((tag1Fringe M hostIn legs root stem fringe d b o).map fun f => g f.links.length).sum =
      (if o = M.rotBefore (M.pair (M.face d)) then
        ((tag1SlidV M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum else 0) +
      ((fringe o).map fun f => g f.links.length).sum +
      (if o = M.pair (M.rot (M.face d)) then
        ((tag1SlidU M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum else 0) := by
  have key : ∀ (ρ : ℕ → ℕ) (l : List FringeLeaf),
      ((l.map (FringeLeaf.renameAll ρ)).map fun f => g f.links.length).sum = (l.map fun f => g f.links.length).sum :=
    fun ρ l => sum_map_renameAll g ρ l
  unfold tag1Fringe
  split_ifs <;> simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil, key]

end Data

/-- Summing ones gives the length. -/
theorem sum_map_one {α : Type} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- The bigon cut does not increase the dart count. -/
theorem count_le_of_bigonCut {M M' : LiveMap} {d : ℕ}
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    M'.count ≤ M.count := by
  rw [step.count]
  unfold dartCrosswalk
  exact (List.length_filter_le _ _).trans (by simp)

/-- The legs of the COPY node of the vertex of a black dart are at most the black darts. -/
theorem WrittenData.legs_vertex_le {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {v : ℕ} (hv : v ∈ M.vertexReps) :
    (legs v).length ≤ M.blackDarts.length := by
  rw [(W.copyLegs v hv).length_eq, List.length_map]
  exact List.length_filter_le _ _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaves after the black bigon move** are those before, the slid leaves carrying their new strips. -/
theorem tag1_leafTotal {M M' : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) {d : ℕ} (bb : M.BlackBigonAt d) (b : ℕ)
    (nd : [d, M.face d].Nodup) (hd : d ∈ M.blackDarts) (he : M.face d ∈ M.blackDarts)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (g : ℕ → ℕ) :
    leafTotal M' (fringeBigon M hostIn legs root stem fringe d b) g + ((fringe d).map fun f => g f.links.length).sum +
        ((fringe (M.face d)).map fun f => g f.links.length).sum ≤
      leafTotal M fringe g + ((tag1SlidV M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum +
        ((tag1SlidU M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum := by
  have hde : d ≠ M.face d := fun h => (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr h)
  have ndF := M.blackDarts_nodup.filter fun i => decide (i ∉ [d, M.face d])
  have e₁ : leafTotal M' (fringeBigon M hostIn legs root stem fringe d b) g =
      ((M.blackDarts.filter fun i => decide (i ∉ [d, M.face d])).map fun o =>
        ((tag1Fringe M hostIn legs root stem fringe d b o).map fun f => g f.links.length).sum).sum :=
    blackBigon_sum col bb step (fun o => ((tag1Fringe M hostIn legs root stem fringe d b o).map
      fun (f : FringeLeaf) => g f.links.length).sum)
  have e₂ := sum_filter_pair (fun o => ((fringe o).map fun f => g f.links.length).sum) M.blackDarts_nodup hd he hde
  have s₁ := sum_map_ite_le (a := M.rotBefore (M.pair (M.face d)))
    (X := ((tag1SlidV M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum) ndF
  have s₂ := sum_map_ite_le (a := M.pair (M.rot (M.face d)))
    (X := ((tag1SlidU M hostIn legs root stem fringe d b).map fun f => g f.links.length).sum) ndF
  rw [e₁]
  simp only [tag1Fringe_sum, List.sum_map_add]
  unfold leafTotal
  omega

/-- **The stems after the black bigon move** have at most three strips more per dart. -/
theorem tag1_stemTotal {M M' : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) {d : ℕ} (bb : M.BlackBigonAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    stemTotal M' (stemBigon M hostIn legs root stem fringe d b) ≤ stemTotal M stem + 3 * M.blackDarts.length := by
  have e₁ : stemTotal M' (stemBigon M hostIn legs root stem fringe d b) =
      ((M.blackDarts.filter fun i => decide (i ∉ [d, M.face d])).map fun o =>
        (tag1Stem M hostIn legs root stem fringe d b o).length).sum :=
    blackBigon_sum col bb step (fun o => (tag1Stem M hostIn legs root stem fringe d b o).length)
  rw [e₁]
  refine (List.sum_le_sum fun o _ => tag1Stem_length_le M hostIn legs root stem fringe d b o).trans ?_
  refine (sum_filter_le (fun o => (stem o).length + 3) _ _).trans ?_
  rw [SymPlGH.Core.sum_map_add_const (fun o => (stem o).length) 3]
  unfold stemTotal
  omega


/-- **The black bigon move writes no decoder and adds at most five physical nodes per dart and two per decoder**
(Lemmas 14.9 and 14.23). -/
theorem tag1Write_counts (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    T.decoderNodeCount (T.tag1Write M hostIn legs root stem fringe d b m) ≤ T.decoderNodeCount m ∧
      T.physNodeCount (T.tag1Write M hostIn legs root stem fringe d b m) ≤
        T.physNodeCount m + 5 * M.count + 2 * T.decoderNodeCount m := by
  have W' := T.tag1Write_written M M' m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP
    col' sh' step
  have np : ∀ v ∈ T.nonPhys (T.tag1Write M hostIn legs root stem fringe d b m).2.2, T.physNode v = false :=
    fun v hv => by simpa [nonPhys] using (List.mem_filter.mp hv).2
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  have P₁ := WrittenData.physNodeCount_eq T W' np
  have D₁ := WrittenData.decoderNodeCount_eq T W' np
  obtain ⟨nd4, inB, -, -, -, -, -, -, -, -, -⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have hd : d ∈ M.blackDarts := inB d (by simp)
  have he : M.face d ∈ M.blackDarts := inB _ (by simp)
  have nd2 : [d, M.face d].Nodup := (List.Sublist.nodup (by simp) nd4)
  have hde : d ≠ M.face d := fun h => (List.nodup_cons.mp nd2).1 (List.mem_singleton.mpr h)
  have col := W.coloured
  have L1 := tag1_leafTotal col hostIn legs root stem fringe bb b nd2 hd he step (fun _ => 1)
  have L2 := tag1_leafTotal col hostIn legs root stem fringe bb b nd2 hd he step (· + 2)
  have S := tag1_stemTotal col hostIn legs root stem fringe bb b step
  have sl₁ := sweepSlid_length (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have sl₂ := sweepSlid_weight (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have il := tag1Interval_length M hostIn fringe d b
  have is₂ := tag1Interval_sum M hostIn fringe d b (· + 2)
  have D₂ := sum_filter_pair (fun o => ((fringe o).map fun _ => 1).sum) M.blackDarts_nodup hd he hde
  have c' := count_le_of_bigonCut step
  have b' := length_blackDarts_le M'
  have v' := length_vertexReps_le M'
  have bM := length_blackDarts_le M
  have hLT1 : leafTotal M fringe (fun _ => 1) = (M.blackDarts.map fun o => (fringe o).length).sum := by
    unfold leafTotal
    simp only [sum_map_one]
  unfold tag1SlidU tag1SlidV at L1 L2
  simp only [sum_map_one] at L1 D₂
  constructor
  · omega
  · omega

/-- **The material of the black bigon move is bounded by the counts of the drawing** (Lemma 14.23): the interval has at
most the decoders, its weight is at most the physical nodes, and the preparation reads at most five times the physical
nodes, twice the darts and twenty. -/
theorem tag1_material_le (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ) :
    (tag1Interval M hostIn fringe d b).length ≤ T.decoderNodeCount m ∧
      ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum ≤ T.physNodeCount m ∧
      tag1PrepCount M legs root stem fringe d ≤ 5 * T.physNodeCount m + 2 * M.count + 20 := by
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  obtain ⟨nd4, inB, -, -, -, -, -, -, -, vd, ve⟩ :=
    blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have hd : d ∈ M.blackDarts := inB d (by simp)
  have he : M.face d ∈ M.blackDarts := inB _ (by simp)
  have hbx : M.rotBefore (M.pair (M.face d)) ∈ M.blackDarts := inB _ (by simp)
  have hay : M.rot (M.rot (M.face d)) ∈ M.blackDarts := inB _ (by simp)
  have nd2 : [d, M.face d].Nodup := (List.Sublist.nodup (by simp) nd4)
  have hde : d ≠ M.face d := fun h => (List.nodup_cons.mp nd2).1 (List.mem_singleton.mpr h)
  have D₂ := sum_filter_pair (fun o => ((fringe o).map fun _ => 1).sum) M.blackDarts_nodup hd he hde
  have L₂ := sum_filter_pair (fun o => ((fringe o).map fun f => f.links.length + 2).sum) M.blackDarts_nodup hd he
    hde
  have il := tag1Interval_length M hostIn fringe d b
  have is₂ := tag1Interval_sum M hostIn fringe d b (· + 2)
  have sd := stem_le_stemTotal M stem hd
  have se := stem_le_stemTotal M stem he
  have sbx := stem_le_stemTotal M stem hbx
  have say := stem_le_stemTotal M stem hay
  have ox : (tag1OthersX M legs root d).length ≤ M.blackDarts.length := by
    have := W.legs_vertex_le vd
    have e := (rotateAt_perm (root d) (legs (M.vertex d))).length_eq
    simp only [tag1OthersX, List.length_dropLast, List.length_tail]
    omega
  have oy : (tag1OthersY M legs root d).length ≤ M.blackDarts.length := by
    have := W.legs_vertex_le ve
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
  unfold tag1PrepCount
  omega

/-- **The bound on the growth of the black bigon move** is at most a square of the darts, the physical nodes and the
decoders. -/
theorem tag1GrowBound_le (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ) :
    tag1GrowBound M hostIn legs root stem fringe d b ≤
      440 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) ^ 2 := by
  obtain ⟨hN, hL, hY⟩ := T.tag1_material_le M m hostIn legs physical old root stem fringe W oldNP d bb b
  have hN' : (tag1Interval M hostIn fringe d b).length + 4 ≤
      4 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) := by omega
  have hX : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d + 30 ≤
      110 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) := by omega
  calc tag1GrowBound M hostIn legs root stem fringe d b ≤
        (4 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1)) *
          (110 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1)) := Nat.mul_le_mul hN' hX
    _ = 440 * (M.count + T.physNodeCount m + T.decoderNodeCount m + 1) ^ 2 := by ring

end ReplayTable

end SymPlGH.Record.Direct
