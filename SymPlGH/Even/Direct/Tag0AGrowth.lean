module

public import SymPlGH.Even.Direct.Tag0ACounts
public import SymPlGH.Even.Direct.Tag1MoveGrowth
public import SymPlGH.Even.Direct.Degree.DegreeTwoNamesA

/-!
# The growth of the degree-two move of case A

Lemmas 14.8 and 14.23 (the count). At the drawing data
of a written shape the move of case A grows the replay state as `MoveGrowth` asks (`Shape.tag0A_moveGrowth`): it writes
no decoder and adds at most three physical nodes per dart (`tag0WriteASwept_counts`); its drawing grows by at most
`tag0AGrowBound` (`tag0WriteASwept_grows`), which the counts of the drawing bound (`tag0AGrowBound_le`), and its record
by at most five times that (`evSize_tag0EventsA`); its names stay below the base of the state and the slots of the move
(`tag0StateA_nameBound`); its ledger is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The record of the move of case A grows by at most five times the bound on the growth of its drawing.** -/
theorem evSize_tag0EventsA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag0EventsA M hostIn legs root stem fringe d b m) ≤
      5 * tag0AGrowBound M hostIn legs root stem fringe d := by
  unfold tag0EventsA
  dsimp only
  rw [evSize_append,evSize_append]
  have h₁ : evSize (if tag0PathA M hostIn stem fringe d = [] then [] else passEvents (fun e => (macroWord m e).length)
      (fun j => sweepName b 1 (3 + j)) (tag0Rename M hostIn stem fringe d b) (tag0PathA M hostIn stem fringe d)
      (sweepName b 0 1) (sweepName b 0 2)) ≤
        20 * ((tag0PathA M hostIn stem fringe d).map fun f => f.links.length + 2).sum + 6 := by
    split_ifs
    · simp [evSize]
    · exact evSize_passEvents _ _ _ _ _ _
  have h₂ := evSize_clearStepEvents (T.tag0PassA M hostIn legs root stem fringe d b m) b 2
    ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot
      (M.degreeTwoBlack d)))))).tail)
    (passLinks (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d)))) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2))
  have h₃ := evSize_clearStepEvents m b 3
    ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail)
    (stem (M.face (M.degreeTwoBlack d)))
  have hL := length_passLinks_le (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d))))
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  unfold tag0AGrowBound
  omega

/-- The material of the move of case A whose size bounds its slots: the passed old ribbons, the other legs of the two
cleared COPY nodes and the two cleared stems. -/
def tag0ASlots (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : ℕ :=
  ((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
    (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot
      (M.degreeTwoBlack d)))))).tail.length +
    (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length +
    (stem (M.pair (M.rot (M.degreeTwoBlack d)))).length + (stem (M.face (M.degreeTwoBlack d))).length

/-- **The names after the move of case A** are below the base of the state and the slots of the move, at most
`b + 3 (2N + 10)²` with `N` the material of `tag0ASlots`. -/
theorem tag0StateA_nameBound (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1) :
    (T.tag0StateA M hostIn legs root stem fringe d s).nameBound ≤
      s.freshBase + 3 * (2 * tag0ASlots M hostIn legs root stem fringe d + 10) ^ 2 := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-⟩ := D
  have hb : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun _ he => s.drawingName_lt_freshBase he
  obtain ⟨N,hN⟩ : ∃ N, N = tag0ASlots M hostIn legs root stem fringe d := ⟨_,rfl⟩
  rw [← hN]
  obtain ⟨X,hX⟩ : ∃ X, X = s.freshBase + 3 * (2 * N + 10) ^ 2 := ⟨_,rfl⟩
  rw [← hX]
  have slot : ∀ k j, k ≤ 3 → j ≤ 2 * N + 6 → sweepName s.freshBase k j ≤ X := fun k j hk hj => by
    have h := sweepName_le s.freshBase k j
    have : (k + j + 1) ^ 2 ≤ (2 * N + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have low : ∀ e < s.freshBase, e ≤ X := fun e he => by omega
  have hNB : s.nameBound ≤ X := by
    have : s.freshBase = 3 * (s.nameBound + 1) + 2 := rfl
    omega
  have oldsEq := tag0PathA_leafOld T M s.1 hostIn legs physical old root stem fringe W d z
  have oldLow : ∀ e ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld, e < s.freshBase := by
    intro e he
    rw [oldsEq] at he
    obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp hf with hf | hf
    · exact hb e ((W.stem_in dxB).2 f hf e (leafOld_mem_ribbons f e he'))
    · exact hb e ((W.stem_in dzB).2 f hf e (leafOld_mem_ribbons f e he'))
  have stemLow : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, l.1 < s.freshBase ∧ l.2.1 < s.freshBase := fun j hj l hl =>
    ⟨hb _ ((W.stem_in hj).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))),
      hb _ ((W.stem_in hj).1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))⟩
  have hL := length_passLinks_le (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d))))
    (sweepName s.freshBase 0 0) (sweepName s.freshBase 0 1) (sweepName s.freshBase 0 2)
  have hc := length_pathCrossings (tag0PathA M hostIn stem fringe d)
  have ho : ((tag0PathA M hostIn stem fringe d).map fun f => 2 * f.links.length + 1).sum =
      ((tag0PathA M hostIn stem fringe d).flatMap leafOld).length := (length_flatMap_leafOld _).symm
  -- the ribbons of the drawing
  have hR : ∀ e ∈ (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).2.1.map Prod.fst, e ≤ X := by
    intro e he
    rcases tag0WriteASwept_names_le T M s.1 hostIn legs physical old root stem fringe W d z
      (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) s.freshBase hb
      (by rw [W.ends _ dx'B]; exact hb _ (W.names_of_black T dx'B).1) e he with h | h
    · exact low e h
    · refine h.trans ?_
      have : (2 * (((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
          (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot
            (M.degreeTwoBlack d)))))).tail.length +
          (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length)
            + 7) ^ 2 ≤ (2 * N + 10) ^ 2 := Nat.pow_le_pow_left (by rw [hN]; unfold tag0ASlots; omega) 2
      omega
  -- the events of the move
  have hE : ∀ e ∈ recordNames (T.tag0EventsA M hostIn legs root stem fringe d s.freshBase s.1), e ≤ X := by
    unfold tag0EventsA
    dsimp only
    have hN' : ((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
        (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot
          (M.degreeTwoBlack d)))))).tail.length +
        (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length +
        (stem (M.pair (M.rot (M.degreeTwoBlack d)))).length + (stem (M.face (M.degreeTwoBlack d))).length = N := by
      rw [hN]; rfl
    refine names_le_append (names_le_append ?_ ?_) ?_
    · split_ifs
      · exact names_le_nil
      · refine passEvents_names_le _ _ _ _ _ _ (slot 0 1 (by omega) (by omega)) (slot 0 2 (by omega) (by omega))
          (fun e he => ⟨low e (oldLow e he),?_⟩) (fun j hj => slot 1 _ (by omega) (by omega))
        have := oldIndex_lt he
        exact slot 0 _ (by omega) (by omega)
    · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => slot 2 j (by omega) (by omega))
      unfold passLinks at hl
      split_ifs at hl
      · exact ⟨low _ (stemLow _ dxB l hl).1,low _ (stemLow _ dxB l hl).2⟩
      · rcases List.mem_append.mp hl with hl | hl
        · exact ⟨low _ (stemLow _ dxB l hl).1,low _ (stemLow _ dxB l hl).2⟩
        · rw [List.mem_singleton.mp hl]
          exact ⟨slot 0 1 (by omega) (by omega),slot 0 2 (by omega) (by omega)⟩
    · exact clearStepEvents_names_le _ _ _ _ _ (fun l hl => ⟨low _ (stemLow _ dx'B l hl).1,
        low _ (stemLow _ dx'B l hl).2⟩) (fun j hj => slot 3 j (by omega) (by omega))
  exact nameBound_le_of hR (names_le_append (fun e he' => (mem_le_foldr_max (List.mem_append_right _ he')).trans hNB)
    hE)

/-- **The slots of the move of case A are at most the bound on the growth of its drawing**: the passed old ribbons
are at most twice the weight of the passed leaves. -/
theorem tag0ASlots_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) :
    tag0ASlots M hostIn legs root stem fringe d ≤ tag0AGrowBound M hostIn legs root stem fringe d := by
  have hO := length_leafOld_le_sum (tag0PathA M hostIn stem fringe d)
  unfold tag0ASlots tag0AGrowBound
  omega

open scoped Classical in
/-- **The growth of the move of case A** (Lemma 14.23): at the drawing data of a written shape of a
live map with at most
`n` darts, a state whose drawing is the state the move writes and whose ledger is the ledger before grows as
`MoveGrowth` asks with the constant `25000`. -/
theorem Shape.tag0A_moveGrowth {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (entrance : MacroState) (M M' : LiveMap) (s u : DirectState MacroState G kG) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    {d : ℕ} (z : M.DegreeTwoAt d) (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) {n : ℕ} (hn : M.count ≤ n)
    (hu : u.1 = T.tag0StateA M hostIn legs root stem fringe d s.1) (hf : u.2 = s.2) :
    MoveGrowth T 25000 n s u := by
  have hb : ∀ x ∈ s.1.1.2.1.map Prod.fst, x < s.1.freshBase := fun _ hx => s.1.drawingName_lt_freshBase hx
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have oldNP' : ∀ v ∈ T.oldA M hostIn legs root stem fringe old d s.1.freshBase s.1.1, T.physNode v = false :=
    fun v hv => T.physNode_of_recordNode (T.tag0WriteASwept_oldClauses entrance M M' s.1 hostIn legs physical old root
      stem fringe shape W d z h₁ h₂ col' sh' step v hv).1
  obtain ⟨hD,hP⟩ := T.tag0WriteASwept_counts M M' s.1.1 hostIn legs physical old root stem fringe W oldNP d z h₁ h₂
    T.matesOn_old s.1.freshBase hb col' sh' step oldNP'
  have g := T.tag0WriteASwept_grows M hostIn legs root stem fringe d s.1.freshBase s.1.1
  have hB := T.tag0AGrowBound_le M s.1.1 hostIn legs physical old root stem fringe W oldNP d z
  have hS := tag0ASlots_le M hostIn legs root stem fringe d
  have A₀ := shape.wellFormed.macroSize_eq
  have A₁ := (T.tag0WriteASwept_value M s.1.1 hostIn legs physical old root stem fringe W d z h₁ h₂ T.matesOn_old
    s.1.freshBase hb).2.macroSize_eq
  have hE := T.evSize_tag0EventsA M hostIn legs root stem fringe d s.1.freshBase s.1.1
  have hNm := T.tag0StateA_nameBound M s.1 hostIn legs W z h₁ h₂
  have e₁ : u.1.1 = T.tag0WriteASwept M hostIn legs root stem fringe d s.1.freshBase s.1.1 := by
    rw [hu]; rfl
  have e₂ : u.1.wiring = s.1.wiring ++ T.tag0EventsA M hostIn legs root stem fringe d s.1.freshBase s.1.1 := by
    rw [hu]; rfl
  have e₃ : u.1.strands = s.1.strands := by rw [hu]; rfl
  have e₄ : u.1.probes = s.1.probes := by rw [hu]; rfl
  have e₅ : u.1.nameBound = (T.tag0StateA M hostIn legs root stem fringe d s.1).nameBound := by rw [hu]
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1 := ⟨_,rfl⟩
  have hZ1 : 1 ≤ Z := by omega
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  have hB' : tag0AGrowBound M hostIn legs root stem fringe d ≤ 440 * Z ^ 2 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e₁]
    exact hD.trans (Nat.le_add_right _ _)
  · rw [e₁]
    omega
  · rw [e₁]
    exact arith_tag1_macro A₁ A₀ g.nodes g.ribbons hB' (by omega) (by omega)
  · have O₁ := objectCount_parts u.1
    have O₀ := objectCount_parts s.1
    rw [e₁,e₂,e₃,e₄,evSize_append,A₁] at O₁
    rw [A₀] at O₀
    unfold stateMeasure
    rw [hf]
    have hO : u.1.objectCount ≤ s.1.objectCount + 16 * tag0AGrowBound M hostIn legs root stem fringe d := by
      have := g.words
      have := g.ribbons
      have := g.nodes
      have := g.recipes
      omega
    have := arith_tag1_size (LU := 0) (LS := 0) (t := 0) (q := 0) hO (le_refl 0) hB'
      (Z' := n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) (by omega) (by omega)
    omega
  · rw [e₅]
    have fb : s.1.freshBase = 3 * (s.1.nameBound + 1) + 2 := rfl
    exact arith_tag1_names (S := 2 * tag0ASlots M hostIn legs root stem fringe d + 10) (by omega) (by omega)
      (by omega)

end ReplayTable

end SymPlGH.Record.Direct
