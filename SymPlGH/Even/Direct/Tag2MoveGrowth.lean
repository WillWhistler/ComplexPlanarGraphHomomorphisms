module

public import SymPlGH.Even.Direct.Tag2HubCounts
public import SymPlGH.Even.Direct.Tag1MoveGrowth
public import SymPlGH.Even.Direct.Core.CoreTag2

/-!
# The growth of the move of tag 2

Lemmas 14.9 and 14.23 (the count). At the drawing data of a
written shape the move of tag 2 grows the replay state as `MoveGrowth` asks:

* its drawing grows by at most `tag2GrowBound`, a square of the darts, the physical nodes and the decoders, in nodes,
  ribbons, words and constructors, its record by at most ten times that, and it keeps the strand starts and the probes
  (`ReplayTable.tag2State_parts`, `ReplayTable.tag2GrowBound_le`), so its macro size grows by three times that;
* its names stay below the base of the state and the slots of the move (`ReplayTable.tag2State_nameBound`);
* its ledger is multiplied by `q` to the power `-1`, `0` or `1` (`tag2Exp_cases`), so it grows by the bits of the
  torsion tags and of three times the ledger of `q` (`ledger_size_zpow`).

So the macro size, the size and the names grow as `MoveGrowth` asks (`ReplayTable.Shape.tag2_growthParts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- The constant of the growth of the move of tag 2: the counts of the drawing, and the ledger, with the bits `t` of
the torsion tags, its rank `kG` and the bound `Cq` on the exponents of the ledger of `q`. -/
def tag2GrowthConst (t kG Cq : ℕ) : ℕ := 25000 + 2 * t + 2 * (kG * (3 * Cq + 3))

/-- The exponent of `q` in the factor of a black leaf petal is `-1`, `0` or `1`. -/
theorem tag2Exp_cases (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    tag2Exp M hostIn fringe d b = -1 ∨ tag2Exp M hostIn fringe d b = 0 ∨ tag2Exp M hostIn fringe d b = 1 := by
  unfold tag2Exp tag2DigonExp
  split_ifs <;> simp

section Ledger

open scoped Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **A faithful ledger multiplied by `q` to the power `-1`, `0` or `1`** grows by at most the bits of the torsion tags
and `2k` times three times the bound on the exponents of the ledger of `q`, and three. -/
theorem ledger_size_zpow {K : Type} [Field K] {val : ScalarLedger G k →* K} (inj : Function.Injective val)
    {a u : ScalarLedger G k} {q : K} {Cq : ℕ} (hq : LedgerRep val Cq q) (q0 : q ≠ 0) {e : ℤ}
    (he : e = -1 ∨ e = 0 ∨ e = 1) (hu : val u = val a * q ^ e) :
    (scalarLedgerBits G k).size u ≤ (scalarLedgerBits G k).size a +
      2 * (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) +
        2 * (k * (3 * Cq + 3)) := by
  rcases he with rfl | rfl | rfl
  · have h := ledger_size_step inj (ledgerRep_one val) hq (u := u) (a := a) (by rw [hu, zpow_neg_one, mul_one])
    have : k * (0 + Cq + 3) ≤ k * (3 * Cq + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h := ledger_size_step inj hq hq (u := u) (a := a)
      (by rw [hu, zpow_zero, mul_one, mul_assoc, mul_inv_cancel₀ q0, mul_one])
    have : k * (Cq + Cq + 3) ≤ k * (3 * Cq + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h := ledger_size_step inj (hq.mul hq) hq (u := u) (a := a)
      (by rw [hu, zpow_one, mul_assoc (val a) (q * q), mul_inv_cancel_right₀ q0])
    have : k * (Cq + Cq + Cq + 3) ≤ k * (3 * Cq + 3) := Nat.mul_le_mul_left _ (by omega)
    omega

end Ledger

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The drawing and the record of the black leaf petal** grow by at most `tag2GrowBound` in nodes, ribbons, words and
constructors, and the record by at most ten times that; the strand starts and the probes are kept. -/
theorem tag2State_parts (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) :
    Grows s.1 (T.tag2State M hostIn legs root stem fringe d s).1
        (tag2GrowBound M hostIn legs root stem fringe d s.freshBase)
        (tag2GrowBound M hostIn legs root stem fringe d s.freshBase)
        (tag2GrowBound M hostIn legs root stem fringe d s.freshBase)
        (tag2GrowBound M hostIn legs root stem fringe d s.freshBase) ∧
      ∃ E, (T.tag2State M hostIn legs root stem fringe d s).wiring = s.wiring ++ E ∧
        evSize E ≤ 10 * tag2GrowBound M hostIn legs root stem fringe d s.freshBase ∧
        (T.tag2State M hostIn legs root stem fringe d s).strands = s.strands ∧
        (T.tag2State M hostIn legs root stem fringe d s).probes = s.probes := by
  unfold tag2State
  split_ifs
  · exact ⟨T.tag2WriteDigon_grows M hostIn legs root stem fringe d s.freshBase s.1, _, rfl,
      T.evSize_tag2EventsDigon M hostIn legs root stem fringe d s.freshBase s.1, rfl, rfl⟩
  · exact ⟨T.tag2WriteHub_grows M hostIn legs root stem fringe d s.freshBase s.1, _, rfl,
      T.evSize_tag2EventsHub M hostIn legs root stem fringe d s.freshBase s.1, rfl, rfl⟩

open scoped Classical in
/-- **The growth of the move of tag 2 in macro size, size and names** (Lemma 14.23): at the drawing
data of a written shape
of a live map with at most `n` darts, a state whose drawing is the state the move writes and whose faithful ledger is
the ledger before times `q` to the power `tag2Exp` grows in macro size, in size and in names as `MoveGrowth` asks with
the constant `tag2GrowthConst`, when `q` is the value of a ledger whose exponents are at most `Cq`. -/
theorem Shape.tag2_growthParts {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (entrance : MacroState) (M : LiveMap) (s u : DirectState MacroState G kG) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    {d : ℕ} (bl : M.BlackLeafAt d) {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (val : ScalarLedger G kG →* K)
    (inj : Function.Injective val) {Cq : ℕ} (hq : LedgerRep val Cq (T.q : K)) {n : ℕ} (hn : M.count ≤ n)
    (hu : u.1 = T.tag2State M hostIn legs root stem fringe d s.1)
    (hf : val u.2 = val s.2 * (T.q : K) ^ tag2Exp M hostIn fringe d s.1.freshBase) :
    u.1.1.macroSize ≤ s.1.1.macroSize +
        tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq *
          (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2 ∧
      stateMeasure u ≤ stateMeasure s +
        tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq *
          (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) ^ 3 ∧
      u.1.nameBound + 1 ≤ 10 * (s.1.nameBound + 1) +
        tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq *
          (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) ^ 2 := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨g, E, e₂, hE, e₃, e₄⟩ := T.tag2State_parts M s.1 hostIn legs root stem fringe d
  have hB := T.tag2GrowBound_le M s.1.1 hostIn legs physical old root stem fringe W oldNP d bl s.1.freshBase
  obtain ⟨hN, hL, hY⟩ := T.tag2_material_le M s.1.1 hostIn legs physical old root stem fringe W oldNP d bl
    s.1.freshBase
  have A₀ := shape.wellFormed.macroSize_eq
  have A₁ := (T.tag2State_value M s.1 hostIn legs physical old root stem fringe W d bl T.matesOn_old).2.1.macroSize_eq
  have hNm := T.tag2State_nameBound M s.1 hostIn legs W bl
  have hled := ledger_size_zpow inj hq T.q_nonzero (tag2Exp_cases M hostIn fringe d s.1.freshBase) hf
  rw [← hu] at g e₂ e₃ e₄ A₁ hNm
  unfold tag2GrowthConst
  refine ⟨?_, ?_, ?_⟩
  · exact arith_tag1_macro A₁ A₀ g.nodes g.ribbons hB (by omega) (by omega)
  · have O₁ := objectCount_parts u.1
    have O₀ := objectCount_parts s.1
    rw [e₂, e₃, e₄, evSize_append, A₁] at O₁
    rw [A₀] at O₀
    unfold stateMeasure
    have hO : u.1.objectCount ≤ s.1.objectCount +
        16 * tag2GrowBound M hostIn legs root stem fringe d s.1.freshBase := by
      have := g.words
      have := g.ribbons
      have := g.nodes
      have := g.recipes
      omega
    exact arith_tag1_size hO (by omega) hB (Z' := n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 +
      s.1.1.macroSize + 1) (by omega) (by omega)
  · have fb : s.1.freshBase = 3 * (s.1.nameBound + 1) + 2 := rfl
    exact arith_tag1_names (S := 10 + 2 * (tag1Interval M hostIn fringe d s.1.freshBase).length +
      (4 * ((tag1Interval M hostIn fringe d s.1.freshBase).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d) + 1) (by omega) (by omega) (by omega)

open scoped Classical in
/-- **The growth of the move of tag 2** (Lemma 14.23): at the drawing data of a written shape of a
live map with at most `n`
darts, whose data after the cut are written (at the data of the petal at a hub of degree at least three, with no live
map after the cut at a hub of degree two), a state whose drawing is the state the move writes and whose faithful
ledger is the ledger before times `q` to the power `tag2Exp` grows as `MoveGrowth` asks with the constant
`tag2GrowthConst`, when `q` is the value of a ledger whose exponents are at most `Cq`. -/
theorem Shape.tag2_moveGrowth_of_written {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (entrance : MacroState) (M M' : LiveMap) (s u : DirectState MacroState G kG) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    {d : ℕ} (bl : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (last : M.rot (M.rot (M.face d)) = M.face d → M'.count = 0)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (hWh : M.rot (M.rot (M.face d)) ≠ M.face d →
      WrittenGrafts T M' (T.tag2WriteHub M hostIn legs root stem fringe d s.1.freshBase s.1.1)
        (hostInPetal M hostIn legs root stem fringe d s.1.freshBase)
        (legsPetal M hostIn legs root stem fringe d s.1.freshBase)
        (detachedPetal M hostIn legs root stem fringe d s.1.freshBase)
        (graftsPetal M hostIn legs root stem fringe d s.1.freshBase)
        (T.physicalPetal M M' hostIn legs root stem fringe d s.1.freshBase)
        (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d s.1.freshBase s.1.1).2.2)
        (rootPetal M hostIn legs root stem fringe d s.1.freshBase)
        (stemPetal M hostIn legs root stem fringe d s.1.freshBase)
        (fringePetal M hostIn legs root stem fringe d s.1.freshBase))
    (hWd : M.rot (M.rot (M.face d)) = M.face d →
      WrittenGrafts T M' (T.tag2WriteDigon M hostIn root stem fringe d s.1.freshBase s.1.1) (fun _ => 0) (fun _ => [])
        (detachedDigon M hostIn root stem fringe d s.1.freshBase)
        (graftsDigon M hostIn root stem fringe d s.1.freshBase)
        ((graftsDigon M hostIn root stem fringe d s.1.freshBase).flatMap (GraftedDecoder.nodes T))
        (T.nonPhys (T.tag2WriteDigon M hostIn root stem fringe d s.1.freshBase s.1.1).2.2) (fun _ => 0) (fun _ => [])
        (fun _ => []))
    (val : ScalarLedger G kG →* K) (inj : Function.Injective val) {Cq : ℕ} (hq : LedgerRep val Cq (T.q : K)) {n : ℕ}
    (hn : M.count ≤ n) (hu : u.1 = T.tag2State M hostIn legs root stem fringe d s.1)
    (hf : val u.2 = val s.2 * (T.q : K) ^ tag2Exp M hostIn fringe d s.1.freshBase) :
    MoveGrowth T (tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t)
      kG Cq) n s u := by
  obtain ⟨A, B, C⟩ := Shape.tag2_growthParts T entrance M s u hostIn legs physical old shape bl W val inj hq hn hu hf
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have np : ∀ L : List MacroVertex, ∀ v ∈ T.nonPhys L, T.physNode v = false :=
    fun L v hv => by simpa [nonPhys] using (List.mem_filter.mp hv).2
  have counts : T.decoderNodeCount u.1.1 ≤ T.decoderNodeCount s.1.1 ∧
      T.physNodeCount u.1.1 ≤ T.physNodeCount s.1.1 + 5 * (n + T.decoderNodeCount s.1.1 + 1) := by
    rw [hu]
    unfold ReplayTable.tag2State
    split_ifs with rr
    · obtain ⟨h₁, h₂⟩ := T.tag2Digon_counts M M' s.1.1 hostIn legs physical old root stem fringe W oldNP d bl
        s.1.freshBase _ (hWd rr) (np _) (last rr)
      exact ⟨h₁, h₂.trans (by omega)⟩
    · obtain ⟨h₁, h₂⟩ := T.tag2Hub_counts M M' s.1.1 _ hostIn legs physical old root stem fringe W oldNP d bl
        s.1.freshBase (hWh rr) (np _) step
      exact ⟨h₁, h₂.trans (by omega)⟩
  have c5 : 5 ≤ tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t)
      kG Cq := by
    unfold tag2GrowthConst
    omega
  have hm : 5 * (n + T.decoderNodeCount s.1.1 + 1) ≤
      tag2GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq *
        (n + T.decoderNodeCount s.1.1 + 1) := Nat.mul_le_mul_right _ c5
  exact ⟨counts.1.trans (Nat.le_add_right _ _), counts.2.trans (Nat.add_le_add_left hm _), A, B, C⟩

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

end CoreProg

end SymPlGH.Record.Direct
