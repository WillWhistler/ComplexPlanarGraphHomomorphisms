module

public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesA
public import SymPlGH.Even.Direct.Tag1Counts

/-!
# The physical counts of the degree-two move of case A

Lemmas 14.8 and 14.23 (the count). The state after the
move of case A is written (`tag0WriteASwept_written`), so its decoders are its fringe leaves and its physical nodes are
its corners, its COPY nodes, the strips of its stems and the leaves (`WrittenData.decoderNodeCount_eq`,
`WrittenData.physNodeCount_eq`). The black darts after the cut are those before other than `dz` and `dx`
(`degreeTwo_sum`), so a sum over them whose summand at one dart receives the summands of `dz` and `dx` is at most the
sum before (`degreeTwo_sum_le`, also for the cases B and C). A dart keeps its fringe leaves and the dart before `dx` in
the black face receives the passed leaves of `dx` and `dz` (`tag0A_leafTotal`); a stem receives at most the strip
moved by the clearing at its vertex
(`stemA_length_le`, `tag0A_stemTotal`). So the move writes no decoder and adds at most three physical nodes per dart
(`tag0WriteASwept_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The sums over the black darts after a degree-two cut are the sums over the black darts before other than `dz` and
`dx`. -/
theorem degreeTwo_sum {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (F : ℕ → ℕ) :
    (M'.blackDarts.map fun k => F (srcA M d k)).sum =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))])).map
        F).sum := by
  rw [← tagB_survivors col z step,List.map_map]
  rfl

/-- **A sum over the black darts after a degree-two cut** is at most the sum over the black darts before when the
summand of a dart `p` is at most its own and those of `dz` and `dx`, and the summand of every other dart at most its
own. -/
theorem degreeTwo_sum_le {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (F G : ℕ → ℕ) (p : ℕ) (hG : ∀ o ∈ M.blackDarts, o ≠ p → G o ≤ F o)
    (hp : G p ≤ F p + F (M.degreeTwoBlack d) + F (M.pair (M.rot (M.degreeTwoBlack d)))) :
    (M'.blackDarts.map fun k => G ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)).sum ≤
      (M.blackDarts.map F).sum := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-⟩ := D
  have dzx : M.degreeTwoBlack d ≠ M.pair (M.rot (M.degreeTwoBlack d)) := fun e => vzx (congrArg M.vertex e)
  set X := F (M.degreeTwoBlack d) + F (M.pair (M.rot (M.degreeTwoBlack d))) with hX
  have nd := M.blackDarts_nodup.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))])
  refine (degreeTwo_sum col z step G).trans_le ?_
  have h₁ := List.sum_le_sum (l := M.blackDarts.filter fun i =>
      decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))])) (f := G)
    (g := fun o => F o + if o = p then X else 0) fun o ho => by
      by_cases h : o = p
      · rw [ite_eq_left h,h]
        omega
      · rw [ite_eq_right h]
        exact (hG o (List.mem_filter.mp ho).1 h).trans (Nat.le_add_right _ _)
  rw [List.sum_map_add] at h₁
  have h₂ := sum_map_ite_le (a := p) (X := X) nd
  have h₃ := sum_filter_pair F M.blackDarts_nodup dzB dxB dzx
  omega

/-- The vertex cut does not increase the dart count. -/
theorem count_le_of_vertexCut {M M' : LiveMap} {d : ℕ}
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.count ≤ M.count := by
  rw [step.count]
  unfold dartCrosswalk
  exact (List.length_filter_le _ _).trans (by simp)

/-- **A stem after the move of case A** has at most one strip more than the stem of its dart before the move. -/
theorem stemA_length_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b k : ℕ) :
    (stemA M hostIn legs root stem fringe d b k).length ≤ (stem (srcA M d k)).length + 1 := by
  have opt : ∀ (o : Option StripLink) (l : List StripLink), (o.toList ++ l).length ≤ l.length + 1 := by
    intro o l
    cases o <;> simp
  unfold stemA
  split_ifs
  · simp
  · exact opt _ _
  · exact opt _ _
  · omega

/-- The leaf weight of `l` followed by `l'` when `P` holds is the leaf weight of `l` plus, when `P`
    holds, that of `l'`. -/
theorem leafWeight_ite (P : Prop) [Decidable P] (g : ℕ → ℕ) (l l' : List FringeLeaf) :
    ((l ++ if P then l' else []).map fun f => g f.links.length).sum =
      (l.map fun f => g f.links.length).sum + if P then (l'.map fun f => g f.links.length).sum else 0 := by
  split_ifs <;> simp [List.map_append,List.sum_append]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaves after the move of case A** are at most those before: the dart before `dx` in the black face receives
the passed leaves of `dx` and `dz`, renamed and shifted. -/
theorem tag0A_leafTotal {M M' : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) {d : ℕ} (z : M.DegreeTwoAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (g : ℕ → ℕ) : leafTotal M' (fringeA M hostIn stem fringe d b) g ≤ leafTotal M fringe g := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,-⟩ := D
  obtain ⟨dxlt,-⟩ := (M.mem_blackDarts _).mp dxB
  -- the dart before `dx` in the black face receives the passed leaves
  obtain ⟨p,plt,hp⟩ := col.face_surj _ dxlt
  -- the passed leaves are the leaves of `dx` and `dz`
  have hX : ((shiftedA M hostIn stem fringe d b).map fun f => g f.links.length).sum =
      ((fringe (M.pair (M.rot (M.degreeTwoBlack d)))).map fun f => g f.links.length).sum +
        ((fringe (M.degreeTwoBlack d)).map fun f => g f.links.length).sum := by
    unfold shiftedA
    split_ifs with hfs
    · unfold tag0PathA at hfs
      rw [List.append_eq_nil_iff,List.map_eq_nil_iff] at hfs
      rw [hfs.1,hfs.2]
      rfl
    · rw [sum_shiftPath,sum_renameLeaf]
      unfold tag0PathA
      rw [List.map_append,List.sum_append,sum_map_renameAll]
  refine Eq.trans_le ?_ (degreeTwo_sum_le col z step (fun o => ((fringe o).map fun f => g f.links.length).sum)
    (fun o => ((fringe o ++ if M.face o = M.pair (M.rot (M.degreeTwoBlack d)) then shiftedA M hostIn stem fringe d b
      else []).map fun f => g f.links.length).sum) p (fun o ho hop => ?_) ?_)
  · rfl
  · have olt := ((M.mem_blackDarts o).mp ho).1
    have h : M.face o ≠ M.pair (M.rot (M.degreeTwoBlack d)) := fun e => hop (col.faceInj o p olt plt (e.trans hp.symm))
    rw [leafWeight_ite,ite_eq_right h]
    omega
  · rw [leafWeight_ite,ite_eq_left hp]
    omega

/-- **The stems after the move of case A** have at most one strip more per dart. -/
theorem tag0A_stemTotal {M M' : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) {d : ℕ} (z : M.DegreeTwoAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    stemTotal M' (stemA M hostIn legs root stem fringe d b) ≤ stemTotal M stem + M.blackDarts.length := by
  have e₁ : stemTotal M' (stemA M hostIn legs root stem fringe d b) =
      (M'.blackDarts.map fun k => (stemA M hostIn legs root stem fringe d b k).length).sum := rfl
  refine e₁.trans_le ((List.sum_le_sum fun k _ => stemA_length_le M hostIn legs root stem fringe d b k).trans ?_)
  rw [degreeTwo_sum col z step (fun o => (stem o).length + 1)]
  refine (sum_filter_le (fun o => (stem o).length + 1) _ _).trans ?_
  rw [SymPlGH.Core.sum_map_add_const (fun o => (stem o).length) 1]
  unfold stemTotal
  omega

/-- **The move of case A writes no decoder and adds at most three physical nodes per dart** (for Lemma 14.13). -/
theorem tag0WriteASwept_counts (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (z : M.DegreeTwoAt d) (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (oldNP' : ∀ v ∈ T.oldA M hostIn legs root stem fringe old d b m, T.physNode v = false) :
    T.decoderNodeCount (T.tag0WriteASwept M hostIn legs root stem fringe d b m) ≤ T.decoderNodeCount m ∧
      T.physNodeCount (T.tag0WriteASwept M hostIn legs root stem fringe d b m) ≤ T.physNodeCount m + 3 * M.count := by
  have W' := T.tag0WriteASwept_written M M' m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb col'
    sh' step
  have col := W.coloured
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  have P₁ := WrittenData.physNodeCount_eq T W' oldNP'
  have D₁ := WrittenData.decoderNodeCount_eq T W' oldNP'
  have L1 := tag0A_leafTotal col hostIn stem fringe z b step (fun _ => 1)
  have L2 := tag0A_leafTotal col hostIn stem fringe z b step (· + 2)
  have S := tag0A_stemTotal col hostIn legs root stem fringe z b step
  have c' := count_le_of_vertexCut step
  have b' := length_blackDarts_le M'
  have v' := length_vertexReps_le M'
  have bM := length_blackDarts_le M
  constructor
  · omega
  · omega

/-- The bound on the growth of the drawing by the move of case A: the weight of the path, the other legs of the two
cleared COPY nodes and the two cleared stems. -/
def tag0AGrowBound (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : ℕ :=
  4 * ((tag0PathA M hostIn stem fringe d).map fun f => f.links.length + 2).sum +
    2 * ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail.length +
      (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length +
      (stem (M.pair (M.rot (M.degreeTwoBlack d)))).length + (stem (M.face (M.degreeTwoBlack d))).length) + 40

/-- **The move of case A grows the drawing by at most `tag0AGrowBound`** in nodes, ribbons, words and constructors. -/
theorem tag0WriteASwept_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag0WriteASwept M hostIn legs root stem fringe d b m) (tag0AGrowBound M hostIn legs root stem fringe d)
      (tag0AGrowBound M hostIn legs root stem fringe d) (tag0AGrowBound M hostIn legs root stem fringe d)
      (tag0AGrowBound M hostIn legs root stem fringe d) := by
  have rc : ∀ (v : MacroVertex) (l : ℕ), v.1 = .inl l → recipeSum [v] = 0 := fun v l h => by
    simp [recipeSum,nodeSum,recipeCount_inl h]
  have rc₂ : ∀ (v w : MacroVertex) (l l' : ℕ), v.1 = .inl l → w.1 = .inl l' → recipeSum [v,w] = 0 :=
    fun v w l l' h h' => by simp [recipeSum,nodeSum,recipeCount_inl h,recipeCount_inl h']
  dsimp only [tag0WriteASwept,tag0WriteA,degreeTwoWrite,connectWrite,clearFuse]
  refine ((((((((((Grows.extendWords m [.empty]).trans (Grows.replaceRegion _ _ _ _ _)).trans
    (Grows.replaceRegion _ _ _ _ _)).trans (Grows.mergeRegion _ _ _ _)).trans
    (T.passOpt_grows _ _ _ _ _ _ _ _ _ _ _ _)).trans
    (T.clearOpt_grows _ _ _ _ _ _ _ _)).trans (T.clearOpt_grows _ _ _ _ _ _ _ _)).trans
    (Grows.replaceRegion _ _ _ _ _)).trans (T.permCopy_grows _ _ _)).trans (Grows.rename _ _)).mono ?_ ?_ ?_ ?_ <;>
    simp only [List.length_cons,List.length_nil,length_clearChain,
      rc _ _ (show (copyNode T.L _).1 = .inl T.L.copy from rfl),
      rc₂ _ _ _ _ (show (copyNode T.L _).1 = .inl T.L.copy from rfl)
        (show (cornerNode _ _ _ _).1 = .inl _ from rfl)] <;>
    unfold tag0AGrowBound tag0PathA <;>
    have := length_passLinks_le (fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++
      (fringe (M.degreeTwoBlack d)).map (FringeLeaf.renameAll (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d))
        (hostName (M.name (M.degreeTwoBlack d))) (stem (M.degreeTwoBlack d))))))
      (stem (M.pair (M.rot (M.degreeTwoBlack d)))) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) <;>
    omega

/-- **The growth bound of the move of case A is bounded by the counts of the drawing**
(Lemma 14.23): the path has at most
the weight of the leaves, the other legs are at most the darts, and the two cleared stems at most the strips. -/
theorem tag0AGrowBound_le (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (z : M.DegreeTwoAt d) :
    tag0AGrowBound M hostIn legs root stem fringe d ≤ 8 * T.physNodeCount m + 4 * M.count + 40 := by
  have col := W.coloured
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,-,vxx',-⟩ := D
  have dzx : M.degreeTwoBlack d ≠ M.pair (M.rot (M.degreeTwoBlack d)) := fun e => vzx (congrArg M.vertex e)
  have dxx' : M.pair (M.rot (M.degreeTwoBlack d)) ≠ M.face (M.degreeTwoBlack d) := fun e => vxx' (congrArg M.vertex e)
  have L₂ := sum_filter_pair (fun o => ((fringe o).map fun f => f.links.length + 2).sum) M.blackDarts_nodup dzB dxB dzx
  have S₂ := sum_filter_pair (fun o => (stem o).length) M.blackDarts_nodup dxB dx'B dxx'
  have vrep : ∀ i ∈ M.blackDarts, M.vertex i ∈ M.vertexReps := fun i hi =>
    col.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  have ox : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot
      (M.degreeTwoBlack d)))))).tail.length ≤ M.blackDarts.length := by
    have := W.legs_vertex_le (vrep _ dxB)
    have e := (rotateAt_perm (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).length_eq
    simp only [List.length_tail]
    omega
  have ox' : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face
      (M.degreeTwoBlack d))))).tail.length ≤ M.blackDarts.length := by
    have := W.legs_vertex_le (vrep _ dx'B)
    have e := (rotateAt_perm (root (M.face (M.degreeTwoBlack d)))
      (legs (M.vertex (M.face (M.degreeTwoBlack d))))).length_eq
    simp only [List.length_tail]
    omega
  have bM := length_blackDarts_le M
  have hP : ((tag0PathA M hostIn stem fringe d).map fun f => f.links.length + 2).sum =
      ((fringe (M.pair (M.rot (M.degreeTwoBlack d)))).map fun f => f.links.length + 2).sum +
        ((fringe (M.degreeTwoBlack d)).map fun f => f.links.length + 2).sum := by
    unfold tag0PathA
    rw [List.map_append,List.sum_append,sum_map_renameAll (· + 2)]
  have hLT2 : leafTotal M fringe (· + 2) =
      (M.blackDarts.map fun o => ((fringe o).map fun f => f.links.length + 2).sum).sum := rfl
  unfold tag0AGrowBound stemTotal at *
  omega

end ReplayTable

end SymPlGH.Record.Direct
