module

public import SymPlGH.Even.Direct.Tag3.Tag3Objects
public import SymPlGH.Even.Direct.Tag3.Tag3Scale
public import SymPlGH.Even.Direct.Tag3.Tag3Disk
public import SymPlGH.Even.Direct.Tag3.Tag3NamesRun

/-!
# The growth of the move of tag 3

Lemma 14.23 (the count). At the drawing data of a route-typed shape, the move of
tag 3 grows the replay state as `MoveGrowth` asks (`Shape.tag3_moveGrowth`): it writes no decoder; its physical nodes,
macro size and names grow by the counts of the drawing (`Shape.tag3State_counts`, `tag3State_names`); its objects by a
cube of the darts, the physical nodes, the decoders and the macro size (`Shape.tag3State_objectCount`); and its ledger,
multiplied by the scale of the gather and the inverse of `q`, by the bits of the torsion tags and a square of the
interior of the chord (`ledger_size_step`, `FactorsRep.chordGatherScale_rep`, `Shape.tag3Interior_le`). The ledger
of `q` and of the scale factors of the extraction, with a bound `C` on their exponents, and the faithful value of the
ledger are hypotheses; so is the ledger of the move. The strand starts grow by those of the wires born in the gather,
at most four (`tag3State_strands_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The constant of the growth of the move of tag 3: the counts of the drawing, with the square of the vacuum letters
`V`, and the ledger, with the bits `t` of the torsion tags, its rank `kG` and the bounds `C`, `Cq` on the exponents
of the scale factors and of `q`. -/
def tag3GrowthConst (V t kG C Cq : ℕ) : ℕ :=
  17000000 * (V + 1) ^ 2 + 80000131316 + 2 * t + 2 * (kG * (6496360 * C + Cq + 3))

/-- If `D + 3 ≤ 403 * Z`, then `2 * (C * (20 * (D + 1) ^ 2)) ≤ 6496360 * C * Z ^ 2`. -/
theorem arith_scale {D Z C : ℕ} (hD : D + 3 ≤ 403 * Z) :
    2 * (C * (20 * (D + 1) ^ 2)) ≤ 6496360 * C * Z ^ 2 := by
  have h₁ : D + 1 ≤ 403 * Z := by omega
  have h₂ : (D + 1) ^ 2 ≤ 162409 * Z ^ 2 := by
    calc (D + 1) ^ 2 ≤ (403 * Z) ^ 2 := Nat.pow_le_pow_left h₁ 2
      _ = 162409 * Z ^ 2 := by ring
  calc 2 * (C * (20 * (D + 1) ^ 2)) = 40 * C * (D + 1) ^ 2 := by ring
    _ ≤ 40 * C * (162409 * Z ^ 2) := Nat.mul_le_mul_left _ h₂
    _ = 6496360 * C * Z ^ 2 := by ring

/-- An arithmetic bound used for the ledger of the move of tag 3. -/
theorem arith_ledger {LU LS t kG n C Cq Z : ℕ} (h : LU ≤ LS + 2 * t + 2 * (kG * (n + Cq + 3)))
    (hn : n ≤ 6496360 * C * Z ^ 2) (hZ : 1 ≤ Z) :
    LU ≤ LS + (2 * t + 2 * (kG * (6496360 * C + Cq + 3))) * Z ^ 3 := by
  have z₂ : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have z₁ : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  have e₁ : kG * (n + Cq + 3) ≤ kG * ((6496360 * C + Cq + 3) * Z ^ 3) := by
    refine Nat.mul_le_mul_left _ ?_
    have : 6496360 * C * Z ^ 2 ≤ 6496360 * C * Z ^ 3 := Nat.mul_le_mul_left _ z₂
    have e : (6496360 * C + Cq + 3) * Z ^ 3 = 6496360 * C * Z ^ 3 + Cq * Z ^ 3 + 3 * Z ^ 3 := by ring
    have : Cq ≤ Cq * Z ^ 3 := Nat.le_mul_of_pos_right _ z₁
    omega
  have e₂ : t ≤ t * Z ^ 3 := Nat.le_mul_of_pos_right _ z₁
  have e : (2 * t + 2 * (kG * (6496360 * C + Cq + 3))) * Z ^ 3 =
      2 * (t * Z ^ 3) + 2 * (kG * ((6496360 * C + Cq + 3) * Z ^ 3)) := by ring
  omega

/-- An arithmetic bound used for the size of the move of tag 3. -/
theorem arith_size {OU OS LU LS c₁ c₂ c Z Zn : ℕ} (hO : OU ≤ OS + c₁ * Z ^ 3) (hL : LU ≤ LS + c₂ * Z ^ 3)
    (hc : c₁ + c₂ ≤ c) (hZ : Z ≤ Zn) : OU + LU ≤ OS + LS + c * Zn ^ 3 := by
  have z : Z ^ 3 ≤ Zn ^ 3 := Nat.pow_le_pow_left hZ 3
  have e₁ : c₁ * Z ^ 3 + c₂ * Z ^ 3 ≤ c * Zn ^ 3 := by
    calc c₁ * Z ^ 3 + c₂ * Z ^ 3 = (c₁ + c₂) * Z ^ 3 := by ring
      _ ≤ c * Zn ^ 3 := Nat.mul_le_mul hc z
  omega

/-- An arithmetic bound used for the names of the move of tag 3. -/
theorem arith_names {NU N L S Pn nb nv n m D c : ℕ}
    (h : NU + 1 ≤ 9 * (N + 1) + 130000 * (L + S + m + 1) ^ 2) (hP : Pn = nb + nv + S + L) (hm : m ≤ n)
    (hc : 130000 ≤ c) : NU + 1 ≤ 10 * (N + 1) + c * (n + Pn + D + 1) ^ 2 := by
  have h₁ : (L + S + m + 1) ^ 2 ≤ (n + Pn + D + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h₂ : 130000 * (L + S + m + 1) ^ 2 ≤ c * (n + Pn + D + 1) ^ 2 := Nat.mul_le_mul hc h₁
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

open scoped Classical in
/-- **The growth of the move of tag 3** (Lemma 14.23): at the drawing data of a route-typed shape of
a live map with at most
`n` darts, a state whose drawing is the state the move writes and whose faithful ledger is the ledger before times the
scale of the gather and the inverse of `q` grows as `MoveGrowth` asks
with the constant `tag3GrowthConst`, when the scale factors of the extraction and `q` are values of ledgers whose
exponents are at most `C` and `Cq`. -/
theorem Shape.tag3_moveGrowth [CharZero K] {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap) (s u : DirectState MacroState G kG)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1.1 old stem fringe rf)
    (val : ScalarLedger G kG →* K) (inj : Function.Injective val) {C Cq : ℕ}
    (hX : FoldedExtraction.FactorsRep X val C)
    (hq : LedgerRep val Cq (T.q : K)) {n : ℕ} (hn : M.count ≤ n)
    (hu : u.1 = T.tag3State X M hostIn legs root stem fringe d s.1)
    (hf : val u.2 = val s.2 * T.tag3Scale X M hostIn legs root stem fringe d s.1 * (T.q : K)⁻¹) :
    MoveGrowth T (tag3GrowthConst X.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG C Cq) n s u := by
  obtain ⟨hdec, hphys, hmac, -, -, -⟩ := Shape.tag3State_counts T X entrance M M' s.1 hostIn legs physical old shape
    col sh bg col' sh' step P FR typed vacOne vacTypes vacPorts cupsOld W F
  have hobj := Shape.tag3State_objectCount T X entrance M M' s.1 hostIn legs physical old shape col sh bg col' sh'
    step P FR typed vacOne vacTypes vacPorts cupsOld W F
  have hnames := T.tag3State_names X M s.1 hostIn legs W bg
  have hdisk := Shape.tag3Interior_le T X entrance M s.1 hostIn legs physical old shape col sh bg P FR typed vacOne
    vacTypes vacPorts cupsOld W F
  have hsc := hX.chordGatherScale_rep M
    (T.tag3ClearedD M (clearData₀ s.1 hostIn legs [] root stem fringe fun _ => 0) d s.1.freshBase s.1.1.1.length) d
    s.1.freshBase (sweepName s.1.freshBase 5 4)
    (T.tag3ClearedW M (clearData₀ s.1 hostIn legs [] root stem fringe fun _ => 0) d s.1.freshBase s.1.1.1.length)
    (T.tag3Interior M (clearData₀ s.1 hostIn legs [] root stem fringe fun _ => 0) d s.1.freshBase s.1.1.1.length) []
    (bigonIO (T.tag3Interior M (clearData₀ s.1 hostIn legs [] root stem fringe fun _ => 0) d s.1.freshBase
      s.1.1.1.length) (sweepName s.1.freshBase 5 4)
      (T.tag3ClearedW M (clearData₀ s.1 hostIn legs [] root stem fringe fun _ => 0) d s.1.freshBase s.1.1.1.length))
  have hled := ledger_size_step inj hsc hq hf
  have oldP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have hP := WrittenData.physNodeCount_eq T W oldP
  have hZ : 1 ≤ M.count + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1 := by omega
  have hsq := arith_scale (C := C) hdisk
  have hL := arith_ledger hled hsq hZ
  unfold tag3GrowthConst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact hdec.trans (Nat.le_add_right _ _)
  · rw [hu]
    refine hphys.trans (Nat.add_le_add_left ?_ _)
    exact Nat.mul_le_mul (by omega) (by omega)
  · rw [hu]
    refine hmac.trans (Nat.add_le_add_left ((Nat.mul_le_mul (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))) _)
  · unfold stateMeasure
    rw [hu]
    exact arith_size hobj hL (by omega) (by omega)
  · rw [hu]
    exact arith_names hnames hP hn (by omega)

end ReplayTable

end SymPlGH.Record.Direct
