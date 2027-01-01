module

public import SymPlGH.Even.Direct.Tag0ACounts
public import SymPlGH.Even.Direct.Tag1MoveGrowth
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCWritten

/-!
# The growth of the degree-two moves of cases B and C

Lemmas 14.8 and 14.23 (the count). The moves of cases B and
C contract the stems of two neighbours of `z` and move to a subdrawing, so they write no decoder, add at most two
physical nodes per dart (`tag0WriteB_counts`, `tag0WriteC_counts`), grow the drawing by one empty word only and keep the
names and the ledger (`tag0B_moveGrowth`, `tag0C_moveGrowth`). The leaves of `dx` and `dz` go to one surviving dart:
in case B the dart before `dx` in the black face, in case C the dart `dx'` (`tag0B_leafTotal`, `tag0C_leafTotal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **A move to a subdrawing whose ribbon names are at most the bound on the names of the state** keeps that bound. -/
theorem MacroState.nameBound_withSubdrawing_le (s : MacroState) (d : Macro) (h : NamesLe s.nameBound d) :
    (s.withSubdrawing d).nameBound ≤ s.nameBound :=
  nameBound_le_of h fun _ he => mem_le_foldr_max (List.mem_append_right _ he)

/-- A transposition of names at most `X` keeps a name at most `X`. -/
theorem names_swap_le {X a b : ℕ} (ha : a ≤ X) (hb : b ≤ X) {e : ℕ} (he : e ≤ X) : Equiv.swap a b e ≤ X := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The stems after the move of case B are stems before. -/
theorem tag0B_stemTotal {M M' : LiveMap} (col : M.Coloured) (stem : ℕ → List StripLink) {d : ℕ}
    (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    stemTotal M' (fun k => stem ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)) ≤ stemTotal M stem :=
  degreeTwo_sum_le col z step (fun o => (stem o).length) (fun o => (stem o).length) (M.degreeTwoBlack d)
    (fun _ _ _ => le_rfl) (by omega)

/-- **The leaves after the move of case B** are those before: the dart before `dx` in the black face receives the
leaves of `dx` and `dz`. -/
theorem tag0B_leafTotal {M M' : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (g : ℕ → ℕ) : leafTotal M' (fringeB M hostIn stem fringe d) g ≤ leafTotal M fringe g := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,-⟩ := D
  obtain ⟨dxlt,-⟩ := (M.mem_blackDarts _).mp dxB
  obtain ⟨p,plt,hp⟩ := col.face_surj _ dxlt
  refine Eq.trans_le ?_ (degreeTwo_sum_le col z step (fun o => ((fringe o).map fun f => g f.links.length).sum)
    (fun o => ((fringe o ++ if M.face o = M.pair (M.rot (M.degreeTwoBlack d)) then
      fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++ fringe (M.degreeTwoBlack d) else []).map
        fun f => g f.links.length).sum) p (fun o ho hop => ?_) ?_)
  · unfold leafTotal fringeB
    simp only [sum_map_renameAll]
  · have olt := ((M.mem_blackDarts o).mp ho).1
    have h : M.face o ≠ M.pair (M.rot (M.degreeTwoBlack d)) := fun e => hop (col.faceInj o p olt plt (e.trans hp.symm))
    rw [leafWeight_ite,ite_eq_right h]
    omega
  · rw [leafWeight_ite,ite_eq_left hp,List.map_append,List.sum_append]
    omega

/-- The stems after the move of case C are stems before: `dx'` carries the stem of `dx`. -/
theorem tag0C_stemTotal {M M' : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) {d : ℕ}
    (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    stemTotal M' (stemC M hostIn stem d) ≤ stemTotal M stem := by
  refine Eq.trans_le ?_ (degreeTwo_sum_le col z step (fun o => (stem o).length) (fun o => (stem (physC M d o)).length)
    (M.face (M.degreeTwoBlack d)) (fun o _ hop => ?_) ?_)
  · unfold stemTotal stemC srcC
    simp only [List.length_map]
  · unfold physC
    rw [ite_eq_right hop]
  · unfold physC
    rw [ite_eq_left rfl]
    omega

/-- **The leaves after the move of case C** are those before: the dart `dx'` receives the leaves of `dx` and `dz`
before its own. -/
theorem tag0C_leafTotal {M M' : LiveMap} (col : M.Coloured) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (g : ℕ → ℕ) : leafTotal M' (fringeC M hostIn stem fringe d) g ≤ leafTotal M fringe g := by
  refine Eq.trans_le ?_ (degreeTwo_sum_le col z step (fun o => ((fringe o).map fun f => g f.links.length).sum)
    (fun o => ((if o = M.face (M.degreeTwoBlack d) then fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++
      fringe (M.degreeTwoBlack d) ++ fringe (M.face (M.degreeTwoBlack d)) else fringe o).map
        fun f => g f.links.length).sum) (M.face (M.degreeTwoBlack d)) (fun o _ hop => ?_) ?_)
  · unfold leafTotal fringeC
    simp only [sum_map_renameAll]
  · rw [ite_eq_right hop]
  · rw [ite_eq_left rfl,List.map_append,List.map_append,List.sum_append,List.sum_append]
    omega

/-- The objects of a state after a move to a subdrawing that grows by one word, with the same ledger. -/
theorem stateMeasure_withSubdrawing_le {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    {s u : DirectState MacroState G kG} {d : Macro} (wf : s.1.1.WellFormed) (wf' : d.WellFormed)
    (g : Grows s.1.1 d 0 0 1 0) (hu : u.1 = s.1.withSubdrawing d) (hf : u.2 = s.2) :
    stateMeasure u ≤ stateMeasure s + 1 := by
  have O₁ := objectCount_parts u.1
  have O₀ := objectCount_parts s.1
  have A₀ := wf.macroSize_eq
  have A₁ := wf'.macroSize_eq
  have e₁ : u.1.1 = d := by rw [hu]; rfl
  have e₂ : u.1.wiring = s.1.wiring := by rw [hu]; rfl
  have e₃ : u.1.strands = s.1.strands := by rw [hu]; rfl
  have e₄ : u.1.probes = s.1.probes := by rw [hu]; rfl
  rw [e₁,e₂,e₃,e₄,A₁] at O₁
  rw [A₀] at O₀
  unfold stateMeasure
  rw [hf]
  have := g.words
  have := g.ribbons
  have := g.nodes
  have := g.recipes
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of case B writes no decoder and adds at most two physical nodes per dart** (for Lemma 14.13). -/
theorem tag0WriteB_counts (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    T.decoderNodeCount (T.tag0WriteB M hostIn root stem d m) ≤ T.decoderNodeCount m ∧
      T.physNodeCount (T.tag0WriteB M hostIn root stem d m) ≤ T.physNodeCount m + 2 * M.count := by
  have W' := T.tag0WriteB_written M M' m hostIn legs physical old root stem fringe W d z one col' sh' step
  have oldNP' : ∀ v ∈ old.map (renameNode (renameB M hostIn stem d)), T.physNode v = false := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    rw [T.physNode_rename]
    exact oldNP w hw
  have col := W.coloured
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  have P₁ := WrittenData.physNodeCount_eq T W' oldNP'
  have D₁ := WrittenData.decoderNodeCount_eq T W' oldNP'
  have L1 := tag0B_leafTotal col hostIn stem fringe z step (fun _ => 1)
  have L2 := tag0B_leafTotal col hostIn stem fringe z step (· + 2)
  have S := tag0B_stemTotal col stem z step
  have c' := count_le_of_vertexCut step
  have b' := length_blackDarts_le M'
  have v' := length_vertexReps_le M'
  constructor
  · omega
  · omega

/-- **The move of case C writes no decoder and adds at most two physical nodes per dart** (for Lemma 14.13). -/
theorem tag0WriteC_counts (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (d : ℕ) (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    T.decoderNodeCount (T.tag0WriteC M hostIn root stem d m) ≤ T.decoderNodeCount m ∧
      T.physNodeCount (T.tag0WriteC M hostIn root stem d m) ≤ T.physNodeCount m + 2 * M.count := by
  have W' := T.tag0WriteC_written M M' m hostIn legs physical old root stem fringe W d z one col' sh' step
  have oldNP' : ∀ v ∈ old.map (renameNode (renameC M hostIn stem d)), T.physNode v = false := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    rw [T.physNode_rename]
    exact oldNP w hw
  have col := W.coloured
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have D₀ := WrittenData.decoderNodeCount_eq T W oldNP
  have P₁ := WrittenData.physNodeCount_eq T W' oldNP'
  have D₁ := WrittenData.decoderNodeCount_eq T W' oldNP'
  have L1 := tag0C_leafTotal col hostIn stem fringe z step (fun _ => 1)
  have L2 := tag0C_leafTotal col hostIn stem fringe z step (· + 2)
  have S := tag0C_stemTotal col hostIn stem z step
  have c' := count_le_of_vertexCut step
  have b' := length_blackDarts_le M'
  have v' := length_vertexReps_le M'
  constructor
  · omega
  · omega

/-- The move of case B grows the drawing by one word. -/
theorem tag0WriteB_grows (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro) :
    Grows m (T.tag0WriteB M hostIn root stem d m) 0 0 1 0 := by
  dsimp only [tag0WriteB,degreeTwoWriteLeaf]
  exact (((Grows.extendWords _ _).trans (Grows.mergeRegion _ _ _ _)).trans (Grows.mergeRegion _ _ _ _)).mono
    (by omega) (by omega) (by simp) (by omega)

/-- The move of case C grows the drawing by one word. -/
theorem tag0WriteC_grows (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro) :
    Grows m (T.tag0WriteC M hostIn root stem d m) 0 0 1 0 := by
  dsimp only [tag0WriteC,degreeTwoWriteLeaf]
  exact ((((Grows.extendWords _ _).trans (Grows.mergeRegion _ _ _ _)).trans (Grows.mergeRegion _ _ _ _)).trans
    (Grows.rename _ _)).mono (by omega) (by omega) (by simp) (by omega)

/-- The ribbon names after the move of case B are names before. -/
theorem tag0WriteB_names (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro)
    {X : ℕ} (hm : NamesLe X m) : NamesLe X (T.tag0WriteB M hostIn root stem d m) := by
  dsimp only [tag0WriteB,degreeTwoWriteLeaf]
  exact names_mergeRegion_le (names_mergeRegion_le (names_extendWords_le hm))

/-- The ribbon names after the move of case C are names before: the corner of `x` takes the names of the corner of
`x'`. -/
theorem tag0WriteC_names (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro)
    {X : ℕ} (hm : NamesLe X m) (hx : legName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))) ≤ X ∧
      hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))) ≤ X)
    (hx' : legName (M.name (M.face (M.degreeTwoBlack d))) ≤ X ∧ hostName (M.name (M.face (M.degreeTwoBlack d))) ≤ X) :
    NamesLe X (T.tag0WriteC M hostIn root stem d m) := by
  dsimp only [tag0WriteC,degreeTwoWriteLeaf]
  refine names_rename_le (names_mergeRegion_le (names_mergeRegion_le (names_extendWords_le hm))) fun e he => ?_
  rw [Equiv.trans_apply]
  exact names_swap_le hx.2 hx'.2 (names_swap_le hx.1 hx'.1 he)

/-- **The growth of a move to a subdrawing** (Lemma 14.23): a state whose drawing is a subdrawing
with at most one more word,
whose physical nodes and decoders grow as the move of a degree-two vertex, whose names are names before and whose
ledger is the ledger before grows as `MoveGrowth` asks with the constant `25000`. -/
theorem withSubdrawing_moveGrowth {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    {s u : DirectState MacroState G kG} {d : Macro} {n c : ℕ} (wf : s.1.1.WellFormed) (wf' : d.WellFormed)
    (g : Grows s.1.1 d 0 0 1 0) (hD : T.decoderNodeCount d ≤ T.decoderNodeCount s.1.1)
    (hP : T.physNodeCount d ≤ T.physNodeCount s.1.1 + 2 * c) (hc : c ≤ n) (names : NamesLe s.1.nameBound d)
    (hu : u.1 = s.1.withSubdrawing d) (hf : u.2 = s.2) : MoveGrowth T 25000 n s u := by
  have e₁ : u.1.1 = d := by rw [hu]; rfl
  have hS := stateMeasure_withSubdrawing_le wf wf' g hu hf
  have hN : u.1.nameBound ≤ s.1.nameBound := by
    rw [hu]
    exact MacroState.nameBound_withSubdrawing_le s.1 d names
  have A₀ := wf.macroSize_eq
  have A₁ := wf'.macroSize_eq
  have z₃ : 1 ≤ (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) ^ 3 :=
    Nat.one_le_pow _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e₁]
    omega
  · rw [e₁]
    omega
  · rw [e₁,A₁,A₀]
    have := g.nodes
    have := g.ribbons
    omega
  · omega
  · omega

/-- **The growth of the move of case B** (Lemma 14.23): at the drawing data of a written state of a
live map with at most
`n` darts, a state whose drawing is the state the move writes and whose ledger is the ledger before grows as
`MoveGrowth` asks with the constant `25000`. -/
theorem tag0B_moveGrowth {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (M M' : LiveMap) (s u : DirectState MacroState G kG) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    {d : ℕ} (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {n : ℕ} (hn : M.count ≤ n) (hu : u.1 = T.tag0StateB M hostIn root stem d s.1) (hf : u.2 = s.2) :
    MoveGrowth T 25000 n s u := by
  obtain ⟨hD,hP⟩ := T.tag0WriteB_counts M M' s.1.1 hostIn legs physical old root stem fringe W oldNP d z one col' sh'
    step
  exact T.withSubdrawing_moveGrowth W.wf (T.tag0WriteB_value M s.1.1 hostIn legs physical old root stem fringe W d z
    one).2 (T.tag0WriteB_grows M hostIn root stem d s.1.1) hD hP hn
    (T.tag0WriteB_names M hostIn root stem d s.1.1 fun _ he => mem_le_foldr_max (List.mem_append_left _ he)) hu hf

/-- **The growth of the move of case C** (Lemma 14.23): at the drawing data of a written state of a
live map with at most
`n` darts, a state whose drawing is the state the move writes and whose ledger is the ledger before grows as
`MoveGrowth` asks with the constant `25000`. -/
theorem tag0C_moveGrowth {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (M M' : LiveMap) (s u : DirectState MacroState G kG) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false)
    {d : ℕ} (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {n : ℕ} (hn : M.count ≤ n) (hu : u.1 = T.tag0StateC M hostIn root stem d s.1) (hf : u.2 = s.2) :
    MoveGrowth T 25000 n s u := by
  obtain ⟨hD,hP⟩ := T.tag0WriteC_counts M M' s.1.1 hostIn legs physical old root stem fringe W oldNP d z one col' sh'
    step
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  have low : NamesLe s.1.nameBound s.1.1 := fun _ he => mem_le_foldr_max (List.mem_append_left _ he)
  exact T.withSubdrawing_moveGrowth W.wf (T.tag0WriteC_value M s.1.1 hostIn legs physical old root stem fringe W d z
    one).2 (T.tag0WriteC_grows M hostIn root stem d s.1.1) hD hP hn
    (T.tag0WriteC_names M hostIn root stem d s.1.1 low ⟨low _ (W.names_of_black T dxB).1,
      low _ (W.names_of_black T dxB).2⟩ ⟨low _ (W.names_of_black T dx'B).1,low _ (W.names_of_black T dx'B).2⟩) hu hf

end ReplayTable

end SymPlGH.Record.Direct
