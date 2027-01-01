module

public import SymPlGH.Even.Direct.Tag4Objects
public import SymPlGH.Even.Direct.Core.CoreTag4Scale
public import SymPlGH.Even.Direct.Tag3.Tag3MoveGrowth

/-!
# The growth of the move of a white petal

Lemmas 14.11 and 14.23 (the count). At a white petal whose hub has degree at least
four of a route-typed shape, the move grows the replay state as `MoveGrowth` asks (`ReplayTable.Shape.tag4_moveGrowth`):
at most one decoder is born; the physical nodes and the macro size grow linearly in the darts and the physical nodes
(`ReplayTable.Shape.tag4State_counts`); the names by a square of the slots of the move
(`ReplayTable.tag4State_nameBound`); the objects by the words of the move and of the fusion of the interior, a square
with the factor of the square of the number of vacuum letters, and the constructors of the fused owner, a cube of the
interior (`ReplayTable.tag4State_wordsLength`); and the ledger, multiplied by the scale of the move, by the bits of the
torsion tags and the exponents of the scales of the fusion and of the vacuum decoder.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The constant of the growth of the move of a white petal: the counts of the drawing, with the square of the vacuum
letters `V`, and the ledger, with the bits `t` of the torsion tags, its rank `kG` and the bounds `C`, `Cv` on the
exponents of the scale factors of the extraction and of the scales of the vacuum decoders. -/
def tag4GrowthConst (V t kG C Cv : ℕ) : ℕ :=
  80000 * (V + 1) ^ 2 + 40000000 + 2 * t + 2 * (kG * (32000 * C + Cv + 3))

/-- An arithmetic bound used for the names of the move of tag 4. -/
theorem arith_tag4_names {NU NB S Zn c : ℕ} (h : NU ≤ 3 * (NB + 1) + 2 + 3 * S ^ 2) (hS : S ≤ 17 * Zn)
    (hc : 870 ≤ c) : NU + 1 ≤ 10 * (NB + 1) + c * Zn ^ 2 := by
  have h₁ : S ^ 2 ≤ (17 * Zn) ^ 2 := Nat.pow_le_pow_left hS 2
  have h₂ : (17 * Zn) ^ 2 = 289 * Zn ^ 2 := by ring
  have h₃ : 870 * Zn ^ 2 ≤ c * Zn ^ 2 := Nat.mul_le_mul_right _ hc
  omega

/-- If `I ≤ 40 * Z`, then `C * (20 * I ^ 2) ≤ 32000 * C * Z ^ 2`. -/
theorem arith_tag4_scale {I Z C : ℕ} (hI : I ≤ 40 * Z) : C * (20 * I ^ 2) ≤ 32000 * C * Z ^ 2 := by
  have h₁ : I ^ 2 ≤ (40 * Z) ^ 2 := Nat.pow_le_pow_left hI 2
  calc C * (20 * I ^ 2) ≤ C * (20 * (40 * Z) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)
    _ = 32000 * C * Z ^ 2 := by ring

/-- An arithmetic bound used for the ledger of the move of tag 4. -/
theorem arith_tag4_ledger {LU LS t kG n C Cv Z : ℕ} (h : LU ≤ LS + 2 * t + 2 * (kG * (n + 0 + 3)))
    (hn : n ≤ 32000 * C * Z ^ 2 + Cv) (hZ : 1 ≤ Z) :
    LU ≤ LS + (2 * t + 2 * (kG * (32000 * C + Cv + 3))) * Z ^ 3 := by
  have z₂ : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have z₁ : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  have e₁ : kG * (n + 0 + 3) ≤ kG * ((32000 * C + Cv + 3) * Z ^ 3) := by
    refine Nat.mul_le_mul_left _ ?_
    have : 32000 * C * Z ^ 2 ≤ 32000 * C * Z ^ 3 := Nat.mul_le_mul_left _ z₂
    have e : (32000 * C + Cv + 3) * Z ^ 3 = 32000 * C * Z ^ 3 + Cv * Z ^ 3 + 3 * Z ^ 3 := by ring
    have : Cv ≤ Cv * Z ^ 3 := Nat.le_mul_of_pos_right _ z₁
    omega
  have e₂ : t ≤ t * Z ^ 3 := Nat.le_mul_of_pos_right _ z₁
  have e : (2 * t + 2 * (kG * (32000 * C + Cv + 3))) * Z ^ 3 =
      2 * (t * Z ^ 3) + 2 * (kG * ((32000 * C + Cv + 3) * Z ^ 3)) := by ring
  omega

/-- An arithmetic bound used for the objects of the move of tag 4. -/
theorem arith_tag4_objects {OU OS V Z F : ℕ} (hO : OU ≤ OS + F + 600 * (40 * Z) ^ 3 + 50 * (V + 1) ^ 2 * (40 * Z) ^ 2)
    (hF : F ≤ 400 * Z) (hZ : 1 ≤ Z) : OU ≤ OS + (80000 * (V + 1) ^ 2 + 40000000) * Z ^ 3 := by
  have z₂ : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have z₁ : Z ≤ Z ^ 3 := by
    have : Z ≤ Z ^ 2 := by nlinarith
    omega
  have e₁ : 600 * (40 * Z) ^ 3 = 38400000 * Z ^ 3 := by ring
  have e₂ : 50 * (V + 1) ^ 2 * (40 * Z) ^ 2 = 80000 * (V + 1) ^ 2 * Z ^ 2 := by ring
  have e₃ : 80000 * (V + 1) ^ 2 * Z ^ 2 ≤ 80000 * (V + 1) ^ 2 * Z ^ 3 := Nat.mul_le_mul_left _ z₂
  have e : (80000 * (V + 1) ^ 2 + 40000000) * Z ^ 3 = 80000 * (V + 1) ^ 2 * Z ^ 3 + 40000000 * Z ^ 3 := by ring
  omega

/-- The growth constant of tag 4 is at least forty million. -/
theorem tag4GrowthConst_ge (V t kG C Cv : ℕ) : 40000000 ≤ tag4GrowthConst V t kG C Cv := by
  unfold tag4GrowthConst
  omega

/-- The growth constant of tag 4 splits into its object and ledger parts. -/
theorem tag4GrowthConst_split (V t kG C Cv Z : ℕ) : tag4GrowthConst V t kG C Cv * Z ^ 3 =
    (80000 * (V + 1) ^ 2 + 40000000) * Z ^ 3 + (2 * t + 2 * (kG * (32000 * C + Cv + 3))) * Z ^ 3 := by
  unfold tag4GrowthConst
  ring

/-- An arithmetic bound used for the physical count of the move of tag 4. -/
theorem arith_tag4_phys {a b m n D c : ℕ} (h : a ≤ b + 2 * m + 2) (hm : m ≤ n) (hc : 2 ≤ c) :
    a ≤ b + c * (n + D + 1) := by
  have : 2 * (n + D + 1) ≤ c * (n + D + 1) := Nat.mul_le_mul_right _ hc
  omega

/-- An arithmetic bound used for the macro size of the move of tag 4. -/
theorem arith_tag4_macro {a b m n P D c : ℕ} (h : a ≤ b + 20 * (m + P + 2)) (hm : m ≤ n) (hc : 40 ≤ c) :
    a ≤ b + c * (n + P + D + 1) ^ 2 := by
  have h₀ : n + P + D + 1 ≤ (n + P + D + 1) ^ 2 := by nlinarith
  have : 40 * (n + P + D + 1) ^ 2 ≤ c * (n + P + D + 1) ^ 2 := Nat.mul_le_mul_right _ hc
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

open scoped Classical in
/-- **The growth of the move of a white petal** (Lemmas 14.11 and 14.23): at a white petal whose hub has degree at least
four of a route-typed shape of a live map with at most `n` darts, whose interior fuses, a state whose drawing is the
state the move writes and whose faithful ledger is the ledger before times the scale of the move grows as `MoveGrowth`
asks with the constant `tag4GrowthConst`, when the scale factors of the extraction are values of ledgers whose exponents
are at most `C` and the scale of the decoder of the vacuum of a fold is the value of a ledger whose exponents are at
most `Cv`. -/
theorem Shape.tag4_moveGrowth [CharZero K] {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG : ℕ}
    (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap) (s u : DirectState MacroState G kG)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.1.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word), [(X.vacLetter ω, true), (T.L.strand s', false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1.1 old stem fringe rf)
    (fuses : T.Tag4Fuses X M hostIn legs root stem fringe d s.1.freshBase s.1.1)
    (val : ScalarLedger G kG →* K) (inj : Function.Injective val) {C Cv : ℕ} (hX : X.FactorsRep val C)
    (hvac : ¬Tag4Bare M stem fringe d →
      ∀ ω, T.tag4Factor X M hostIn legs root stem fringe d s.1.freshBase s.1.1 = some ω →
        LedgerRep val Cv (X.vacScale ω : K))
    {n : ℕ} (hn : M.count ≤ n) (hu : u.1 = T.tag4State X M hostIn legs root stem fringe d s.1)
    (hf : val u.2 = val s.2 * T.tag4Scale X M hostIn legs root stem fringe d s.1.freshBase s.1.1) :
    MoveGrowth T (tag4GrowthConst X.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG C Cv) n s u := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := Shape.tag4State_counts T X entrance M M' s.1 hostIn legs physical old shape w hub
    P FR typed vacOne vacTypes vacPorts cupsOld decTyped col' sh' step W F
  have hNm := T.tag4State_nameBound X M s.1 hostIn legs W w hub fun hb _ e he =>
    (fuses hb).in_names e (List.mem_append_left _ he)
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have P₀ := WrittenData.physNodeCount_eq T W oldNP
  have A₀ := WrittenData.macroSize_eq T W
  obtain ⟨alt, dvlt, blt, ab, dvb, bb, -, -, -, -, -, -, -, -, -, -, -⟩ := w.facts col sh
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt, ab⟩
  have vB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt, dvb⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt, bb⟩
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
  have hWs : ((fringe (M.pair d) ++ fringe (M.rot d)).map fun f => f.links.length + 2).sum ≤
      leafTotal M fringe (· + 2) := by
    unfold leafTotal
    rw [List.map_append, List.sum_append]
    simp only at lv ⊢
    omega
  have hS : (stem (M.face (M.rot d))).length + (stem (M.pair d)).length ≤ stemTotal M stem := by
    unfold stemTotal
    omega
  have hlegs : (legs (M.vertex (M.face (M.rot d)))).length ≤ M.blackDarts.length := by
    rw [(W.copyLegs _ (col.vertex_mem_reps _ blt)).length_eq, List.length_map]
    exact List.length_filter_le _ _
  have hbd : M.blackDarts.length ≤ M.count := by
    unfold LiveMap.blackDarts LiveMap.darts
    exact (List.length_filter_le _ _).trans (by simp)
  have hbn : M.blackDarts.length ≤ n := hbd.trans hn
  -- the name bound
  have hSB : 6 + tag4SlotBound M legs stem fringe d + 1 ≤
      17 * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + 1) := by
    unfold tag4SlotBound
    omega
  have hfb : s.1.freshBase = 3 * (s.1.nameBound + 1) + 2 := rfl
  -- the ledger
  have hsc : ∃ nsc, nsc ≤ 32000 * C * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1) ^ 2
      + Cv ∧ LedgerRep val nsc (T.tag4Scale X M hostIn legs root stem fringe d s.1.freshBase s.1.1) := by
    by_cases hb : Tag4Bare M stem fringe d
    · rw [T.tag4Scale_bare X M hostIn legs root stem fringe d s.1.freshBase s.1.1 hb]
      exact ⟨0, Nat.zero_le _, ledgerRep_one val⟩
    · cases hfac : T.tag4Factor X M hostIn legs root stem fringe d s.1.freshBase s.1.1 with
      | none =>
        rw [T.tag4Scale_clear X M hostIn legs root stem fringe d s.1.freshBase s.1.1 hb hfac]
        exact ⟨0, Nat.zero_le _, ledgerRep_one val⟩
      | some ω =>
        rw [T.tag4Scale_fold X M hostIn legs root stem fringe d s.1.freshBase s.1.1 hb hfac]
        have r := (hX.fusedNode_rep (T.tag4WriteLoop M hostIn legs root stem fringe d s.1.freshBase s.1.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.1.freshBase s.1.1)
          (T.tag4IO M hostIn legs root stem fringe d s.1.freshBase s.1.1)
          [(sweepName s.1.freshBase 4 1, false)]).mul (hvac hb ω hfac)
        refine ⟨_, ?_, r⟩
        have hI := c₆ hb
        exact Nat.add_le_add_right (arith_tag4_scale (by omega)) _
  obtain ⟨nsc, hnsc, rsc⟩ := hsc
  have hled := ledger_size_step inj rsc (ledgerRep_one val) (by rw [inv_one, mul_one]; exact hf)
  -- the words and the events
  have hev := T.evSize_tag4Events_le M hostIn legs root stem fringe d s.1.freshBase s.1.1
  have hB₁ := T.tag4Born_length_le M hostIn legs root stem fringe d s.1.freshBase s.1.1 X
  have hB₂ := length_bornStarts_of_one (T.tag4Born_words M hostIn legs root stem fringe d s.1.freshBase s.1.1 X)
  have hB₃ := evSize_bornEvents (T.tag4Born X M hostIn legs root stem fringe d s.1.freshBase s.1.1)
  have hwords : (T.tag4State X M hostIn legs root stem fringe d s.1).1.1.length ≤ s.1.1.1.length +
      4 * ((tag4Leaves M hostIn stem fringe d).map fun f => f.links.length + 2).sum +
        2 * (stem (M.face (M.rot d))).length + 2 * (stem (M.pair d)).length + 11 +
          50 * (X.vacLetters.length + 1) ^ 2 *
            (40 * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1)) ^ 2 := by
    by_cases hb : Tag4Bare M stem fringe d
    · have e : (T.tag4State X M hostIn legs root stem fringe d s.1).1.1 =
          (T.tag4WriteSwept M hostIn legs root stem fringe d s.1.freshBase s.1.1).1 := by
        unfold tag4State
        rw [T.tag4Write_bare X M hostIn legs root stem fringe d s.1.freshBase s.1.1 hb]
        rfl
      rw [e]
      have := T.tag4WriteSwept_wordsLength M hostIn legs root stem fringe d s.1.freshBase s.1.1
      omega
    · have h₁ := T.tag4State_wordsLength X M hostIn legs root stem fringe d s.1
      have h₂ := X.length_fuseMoreOf (T.tag4WriteLoop M hostIn legs root stem fringe d s.1.freshBase s.1.1)
        (T.tag4Interior M hostIn legs root stem fringe d s.1.freshBase s.1.1)
        (T.tag4IO M hostIn legs root stem fringe d s.1.freshBase s.1.1) [(sweepName s.1.freshBase 4 1, false)]
      have hI := c₆ hb
      have h₃ : 50 * (X.vacLetters.length + 1) ^ 2 *
          (nodeSum (fun v => v.2.length) (T.tag4Interior M hostIn legs root stem fringe d s.1.freshBase s.1.1) +
            (T.tag4Interior M hostIn legs root stem fringe d s.1.freshBase s.1.1).length +
            (T.tag4IO M hostIn legs root stem fringe d s.1.freshBase s.1.1).length +
            [(sweepName s.1.freshBase 4 1, false)].length + 1) ^ 2 ≤
          50 * (X.vacLetters.length + 1) ^ 2 *
            (40 * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_singleton]; omega) 2)
      omega
  have hcube : 600 * (2 * s.1.1.macroSize + 8 * T.physNodeCount s.1.1 + 40) ^ 3 ≤
      600 * (40 * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1)) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  -- the objects
  have O₁ := objectCount_parts u.1
  have O₀ := objectCount_parts s.1
  rw [hu] at O₁
  have hst : (T.tag4State X M hostIn legs root stem fringe d s.1).wiring =
      s.1.wiring ++ T.tag4Events M hostIn legs root stem fringe d s.1.freshBase s.1.1 ++
        bornEvents (T.tag4Born X M hostIn legs root stem fringe d s.1.freshBase s.1.1) := rfl
  have hstr : (T.tag4State X M hostIn legs root stem fringe d s.1).strands =
      s.1.strands ++ bornStarts (T.tag4Born X M hostIn legs root stem fringe d s.1.freshBase s.1.1) := rfl
  have hpr : (T.tag4State X M hostIn legs root stem fringe d s.1).probes = s.1.probes := rfl
  rw [hst, hstr, hpr, evSize_append, evSize_append, List.length_append] at O₁
  have hZ : 1 ≤ n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1 := by omega
  have hO : u.1.objectCount ≤ s.1.objectCount +
      (73 * T.physNodeCount s.1.1 + 43 * n + s.1.1.macroSize + 200) +
      600 * (40 * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1)) ^ 3 +
      50 * (X.vacLetters.length + 1) ^ 2 *
        (40 * (n + T.physNodeCount s.1.1 + T.decoderNodeCount s.1.1 + s.1.1.macroSize + 1)) ^ 2 := by
    rw [hu]
    omega
  have hO' := arith_tag4_objects hO (by omega) hZ
  have hL' := arith_tag4_ledger hled hnsc hZ
  have hc := tag4GrowthConst_ge X.vacLetters.length
    (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG C Cv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    omega
  · rw [hu]
    exact arith_tag4_phys c₂ hn (by omega)
  · rw [hu]
    exact arith_tag4_macro c₃ hn (by omega)
  · unfold stateMeasure
    rw [tag4GrowthConst_split]
    omega
  · rw [hu]
    rw [hfb] at hNm
    exact arith_tag4_names hNm hSB (by omega)

end ReplayTable

end SymPlGH.Record.Direct
