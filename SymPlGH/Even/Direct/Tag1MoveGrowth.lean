module

public import SymPlGH.Even.Direct.Tag1Record
public import SymPlGH.Even.Direct.Core.CoreTag1

/-!
# The growth of the move of tag 1

Lemmas 14.9 and 14.23 (the count). At the drawing data of a
written shape the move of tag 1 grows the replay state as `MoveGrowth` asks (`Shape.tag1_moveGrowth`):

* it writes no decoder and adds at most five physical nodes per dart and two per decoder (`tag1Write_counts`);
* its drawing grows by at most `tag1GrowBound`, a square of the darts, the physical nodes and the decoders, in nodes,
  ribbons, words and constructors (`tag1Write_grows`, `tag1GrowBound_le`), so its macro size by three times that;
* its record grows by at most ten times that (`evSize_tag1Events`);
* its names stay below the base of the state and the slots of the move (`tag1State_nameBound`);
* its ledger, multiplied by the inverse of `q`, grows by the bits of the torsion tags and of the ledger of `q`
  (`ledger_size_step`).

The move at a state and a row of the schedule grows as the move of the state (`tag1Core_moveGrowth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The constant of the growth of the move of tag 1: the counts of the drawing, and the ledger, with the bits `t` of
the torsion tags, its rank `kG` and the bound `Cq` on the exponents of the ledger of `q`. -/
def tag1GrowthConst (t kG Cq : ℕ) : ℕ := 25000 + 2 * t + 2 * (kG * (Cq + 3))

/-- An arithmetic bound used for the size growth of the move of tag 1. -/
theorem arith_tag1_size {OU OS LU LS B t q Z Z' : ℕ} (hO : OU ≤ OS + 16 * B) (hL : LU ≤ LS + 2 * t + 2 * q)
    (hB : B ≤ 440 * Z ^ 2) (hZ : Z ≤ Z') (hZ1 : 1 ≤ Z') : OU + LU ≤ OS + LS + (25000 + 2 * t + 2 * q) * Z' ^ 3 := by
  have z₁ : Z ^ 2 ≤ Z' ^ 2 := Nat.pow_le_pow_left hZ 2
  have z₂ : Z' ^ 2 ≤ Z' ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have z₃ : 1 ≤ Z' ^ 3 := Nat.one_le_pow _ _ hZ1
  have e₁ : t ≤ t * Z' ^ 3 := Nat.le_mul_of_pos_right _ z₃
  have e₂ : q ≤ q * Z' ^ 3 := Nat.le_mul_of_pos_right _ z₃
  have e : (25000 + 2 * t + 2 * q) * Z' ^ 3 = 25000 * Z' ^ 3 + 2 * (t * Z' ^ 3) + 2 * (q * Z' ^ 3) := by ring
  rw [e]
  omega

/-- If `NU ≤ 3 * (NB + 1) + 2 + 3 * S ^ 2`, `S ≤ 91 * Zn` and `24843 ≤ c`, then `NU + 1 ≤ 10 * (NB
    + 1) + c * Zn ^ 2`. -/
theorem arith_tag1_names {NU NB S Zn c : ℕ} (h : NU ≤ 3 * (NB + 1) + 2 + 3 * S ^ 2) (hS : S ≤ 91 * Zn)
    (hc : 24843 ≤ c) : NU + 1 ≤ 10 * (NB + 1) + c * Zn ^ 2 := by
  have h₁ : S ^ 2 ≤ (91 * Zn) ^ 2 := Nat.pow_le_pow_left hS 2
  have h₂ : (91 * Zn) ^ 2 = 8281 * Zn ^ 2 := by ring
  have h₃ : 24843 * Zn ^ 2 ≤ c * Zn ^ 2 := Nat.mul_le_mul_right _ hc
  omega

/-- An arithmetic bound used for the macro growth of the move of tag 1. -/
theorem arith_tag1_macro {AU AS NU NS RU RS B Z Zn c : ℕ} (hAU : AU = NU + 2 * RU) (hAS : AS = NS + 2 * RS)
    (hN : NU ≤ NS + B) (hR : RU ≤ RS + B) (hB : B ≤ 440 * Z ^ 2) (hZ : Z ≤ Zn) (hc : 1320 ≤ c) :
    AU ≤ AS + c * Zn ^ 2 := by
  have h₁ : Z ^ 2 ≤ Zn ^ 2 := Nat.pow_le_pow_left hZ 2
  have h₂ : 1320 * Zn ^ 2 ≤ c * Zn ^ 2 := Nat.mul_le_mul_right _ hc
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names after the black bigon move** are below the base of the state and the slots of the move: at most
ten plus twice the leaves of the interval for the steps, a multiple of the weight of the interval and of the material
read by the preparation for the indices. -/
theorem tag1State_nameBound (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d) :
    (T.tag1State M hostIn legs root stem fringe d s).nameBound ≤ s.freshBase +
      3 * (10 + 2 * (tag1Interval M hostIn fringe d s.freshBase).length +
        (4 * ((tag1Interval M hostIn fringe d s.freshBase).map fun f => f.links.length + 2).sum +
          4 * tag1PrepCount M legs root stem fringe d) + 1) ^ 2 := by
  obtain ⟨Kk, hKk⟩ : ∃ Kk, Kk = 10 + 2 * (tag1Interval M hostIn fringe d s.freshBase).length := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 4 * ((tag1Interval M hostIn fringe d s.freshBase).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d := ⟨_, rfl⟩
  rw [← hKk, ← hJ]
  obtain ⟨X, hX⟩ : ∃ X, X = s.freshBase + 3 * (Kk + J + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  have hs : ∀ k ≤ Kk, ∀ j ≤ J, sweepName s.freshBase k j ≤ X := fun k hk j hj => by
    have h₁ := sweepName_le s.freshBase k j
    have h₂ : (k + j + 1) ^ 2 ≤ (Kk + J + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hNB : s.nameBound ≤ X := by
    have : s.freshBase = 3 * (s.nameBound + 1) + 2 := rfl
    omega
  have hm : NamesLe X s.1 := fun e he => (mem_le_foldr_max (List.mem_append_left _ he)).trans hNB
  have NB : NamesBelow M X ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  obtain ⟨-, inB, -, -, -, -, -, -, -, -, -⟩ := blackBigon_darts T s.1 hostIn legs physical old root stem fringe W d bb
  have hd := inB d (by simp)
  have he := inB (M.face d) (by simp)
  have hbx := inB (M.rotBefore (M.pair (M.face d))) (by simp)
  have hst : ∀ o ∈ [d, M.face d, M.rotBefore (M.pair (M.face d)), M.rot (M.rot (M.face d))],
      root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X :=
    fun o ho => ⟨NB.root o (inB o ho), fun l hl => NB.stem o (inB o ho) l hl⟩
  have hfd : ∀ f ∈ fringe d, LeafNamesLe X f := fun f hf => NB.fringe d hd f hf
  have hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f := fun f hf => NB.fringe _ he f hf
  have hR := T.names_tag1Write_le M hostIn legs root stem fringe d s.freshBase s.1 hm (NB.hostIn d hd)
    (NB.names d hd).2 (NB.names _ hbx).2 hfd hfe (fun o ho => ⟨(hst o ho).1, fun l hl => ((hst o ho).2 l hl).2.2⟩)
    hs (by omega) (by omega)
  have hE := T.names_tag1Events_le M hostIn legs root stem fringe d s.freshBase s.1 (NB.hostIn d hd)
    (NB.names d hd).2 hfd hfe hst hs (by omega) (by omega)
  exact nameBound_le_of hR (names_le_append (fun e he' => (mem_le_foldr_max (List.mem_append_right _ he')).trans hNB)
    hE)

open scoped Classical in
/-- **The growth of the move of tag 1** (Lemma 14.23): at the drawing data of a written shape of a
live map with at most `n`
darts, a state whose drawing is the state the move writes and whose faithful ledger is the ledger before times the
inverse of `q` grows as `MoveGrowth` asks with the constant `tag1GrowthConst`, when `q` is the value of a ledger whose
exponents are at most `Cq`. -/
theorem Shape.tag1_moveGrowth {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (entrance : MacroState) (M M' : LiveMap) (s u : DirectState MacroState G kG) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    {d : ℕ} (bb : M.BlackBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (val : ScalarLedger G kG →* K)
    (inj : Function.Injective val) {Cq : ℕ} (hq : LedgerRep val Cq (T.q : K)) {n : ℕ} (hn : M.count ≤ n)
    (hu : u.1 = T.tag1State M hostIn legs root stem fringe d s.1) (hf : val u.2 = val s.2 * (T.q : K)⁻¹) :
    MoveGrowth T (tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t)
      kG Cq) n s u := by
  have hb : ∀ x ∈ s.1.1.2.1.map Prod.fst, x < s.1.freshBase := fun _ hx => s.1.drawingName_lt_freshBase hx
  have hrx := W.tag1_hrx bb
  have hry := W.tag1_hry bb
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨hD, hP⟩ := T.tag1Write_counts M M' s.1.1 hostIn legs physical old root stem fringe W oldNP d bb
    s.1.freshBase hb T.matesOn_old hrx hry col' sh' step
  have g := T.tag1Write_grows M hostIn legs root stem fringe d s.1.freshBase s.1.1
  have hB := T.tag1GrowBound_le M s.1.1 hostIn legs physical old root stem fringe W oldNP d bb s.1.freshBase
  obtain ⟨hN, hL, hY⟩ := T.tag1_material_le M s.1.1 hostIn legs physical old root stem fringe W oldNP d bb
    s.1.freshBase
  have A₀ := shape.wellFormed.macroSize_eq
  have A₁ := (T.tag1Write_value M s.1.1 hostIn legs physical old root stem fringe W d bb s.1.freshBase hb
    T.matesOn_old hrx hry).2.1.macroSize_eq
  have hE := T.evSize_tag1Events M hostIn legs root stem fringe d s.1.freshBase s.1.1
  have hNm := T.tag1State_nameBound M s.1 hostIn legs W bb
  have hled := ledger_size_step inj (ledgerRep_one (val := val)) hq (u := u.2) (a := s.2) (by rw [hf, mul_one])
  rw [Nat.zero_add] at hled
  have e₁ : u.1.1 = T.tag1Write M hostIn legs root stem fringe d s.1.freshBase s.1.1 := by
    rw [hu]
    simp only [ReplayTable.tag1State, MacroState.afterMove]
  have e₂ : u.1.wiring = s.1.wiring ++ T.tag1Events M hostIn legs root stem fringe d s.1.freshBase s.1.1 := by
    rw [hu]
    simp only [ReplayTable.tag1State, MacroState.afterMove]
  have e₃ : u.1.strands = s.1.strands := by
    rw [hu]
    simp only [ReplayTable.tag1State, MacroState.afterMove]
  have e₄ : u.1.probes = s.1.probes := by
    rw [hu]
    simp only [ReplayTable.tag1State, MacroState.afterMove]
  have e₅ : u.1.nameBound = (T.tag1State M hostIn legs root stem fringe d s.1).nameBound := by rw [hu]
  unfold tag1GrowthConst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁]
    exact hD.trans (Nat.le_add_right _ _)
  · rw [e₁]
    have : 5 * (n + T.decoderNodeCount s.1.1 + 1) ≤ (25000 + 2 * ∑ t : CommGroup.torsion G,
        (finiteTypeBitEncoding (CommGroup.torsion G)).size t + 2 * (kG * (Cq + 3))) *
        (n + T.decoderNodeCount s.1.1 + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [e₁]
    exact arith_tag1_macro A₁ A₀ g.nodes g.ribbons hB (by omega) (by omega)
  · have O₁ := objectCount_parts u.1
    have O₀ := objectCount_parts s.1
    rw [e₁, e₂, e₃, e₄, evSize_append, A₁] at O₁
    rw [A₀] at O₀
    unfold stateMeasure
    have hO : u.1.objectCount ≤ s.1.objectCount +
        16 * tag1GrowBound M hostIn legs root stem fringe d s.1.freshBase := by
      have := g.words
      have := g.ribbons
      have := g.nodes
      have := g.recipes
      omega
    exact arith_tag1_size hO (by omega) hB (Z' := n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 +
      s.1.1.macroSize + 1) (by omega) (by omega)
  · rw [e₅]
    have fb : s.1.freshBase = 3 * (s.1.nameBound + 1) + 2 := rfl
    exact arith_tag1_names (S := 10 + 2 * (tag1Interval M hostIn fringe d s.1.freshBase).length +
      (4 * ((tag1Interval M hostIn fringe d s.1.freshBase).map fun f => f.links.length + 2).sum +
        4 * tag1PrepCount M legs root stem fringe d) + 1) (by omega) (by omega) (by omega)

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

variable {T}

open scoped Classical in
/-- **The move of tag 1 at a state and a row grows the state as `MoveGrowth` asks** (Lemma 14.23):
at a written shape whose
corner-labelled nodes on the live legs are the corners, at a row whose map is the live map and whose dart is a black
bigon, when the ledger of `q` has the value `q` and exponents at most `Cq`. -/
theorem tag1Core_moveGrowth (val : ScalarLedger G k →* K) (inj : Function.Injective val)
    (hq : (T.q : K) = val lt.q) {Cq : ℕ} (hqr : LedgerRep val Cq (T.q : K)) (entrance : MacroState)
    (M M' : LiveMap) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (bb : M.BlackBigonAt (stepDart step)) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.bigonErased (stepDart step)))
      (fun o => M.bigonSplice (stepDart step) (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) {n : ℕ} (hn : M.count ≤ n) :
    MoveGrowth T (tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t)
      k Cq) n s (tag1Core T lt s step) := by
  rw [tag1Core_eq lt s hM W hcn bb]
  exact ReplayTable.Shape.tag1_moveGrowth T entrance M M' s
    (T.tag1State M hostIn legs root stem fringe (stepDart step) s.1, s.2 * lt.q⁻¹) hostIn legs physical old shape bb
    col' sh' cut W val inj hqr hn rfl (by show val (s.2 * lt.q⁻¹) = _; rw [map_mul, map_inv, ← hq])

end CoreProg

end SymPlGH.Record.Direct
