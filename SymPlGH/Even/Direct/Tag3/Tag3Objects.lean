module

public import SymPlGH.Even.Direct.Tag3.Tag3Growth
public import SymPlGH.Even.Direct.Tag3.Tag3Events

/-!
# The record and the probes after the move of tag 3

Lemma 14.23 (the count). The record after the move of tag 3 is the
record before, the events of the clearing and the gather, a continuation of every wire born in the gather onto itself,
and a continuation onto every new `Y` ribbon of the chord; so its entries grow by at most a fixed multiple of the fringe
leaves, the stems and the black darts (`tag3State_evSize`). The strand starts grow by at most four, those of the born
wires (`tag3State_strands_length`). The probes are kept (`tag3State_probes`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The move of tag 3 keeps the probes. -/
theorem tag3State_probes (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) :
    (T.tag3State X M hostIn legs root stem fringe d s).probes = s.probes := by
  unfold tag3State tag3StateFrom tag3StateChord tag3GatherState MacroState.afterBorn
  rfl

/-- **The record after the move of tag 3** (Section 14): its entries grow by at most eighty times the
fringe leaves, the stems and the black darts, six times the corners of the segment of the chord, and twelve for the
continuations of the wires born in the gather onto themselves. -/
theorem tag3State_evSize (X : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (bg : M.WhiteBigonAt d) :
    evSize (T.tag3State X M hostIn legs root stem fringe d s).wiring ≤ evSize s.wiring +
      80 * (leafTotal M fringe (· + 2) + stemTotal M stem + M.blackDarts.length + 4) +
      6 * (M.blackDarts.length + leafTotal M fringe (fun _ => 1)) + 12 := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  have h₁ := T.evSize_tag3GatherEvents X M col sh (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d
    s.freshBase s.1.1.length [] pDB qDB pSB qSB
  have h₂ := evSize_chordContEvents M
    (T.tag3Gathered X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length []).fringe
    (T.tag3GatherState X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s).freshBase d
    (sweepName s.freshBase
      (T.tag3GatherPre X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length []).2.1
      4)
    (macroWord (T.tag3GatherState X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s).1
      (sweepName s.freshBase
        (T.tag3GatherPre X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length
          []).2.1 4)).length
  have h₃ := chordSeg_le col sh bg
    (T.tag3Gathered X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length []).fringe
    (T.tag3GatherState X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s).freshBase
  have h₄ := T.tag3Gathered_leafTotal X M col sh (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d
    s.freshBase s.1.1.length [] pDB qDB (fun _ => 1)
  have hb := (T.tag3Born_size X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
    s.1.1.length []).1
  have e : (T.tag3State X M hostIn legs root stem fringe d s).wiring = s.wiring ++
      T.tag3GatherEvents X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length [] ++
      bornEvents (T.tag3Born X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length
        []) ++
      contEvents (sweepName s.freshBase
        (T.tag3GatherPre X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length
          []).2.1 4)
        (macroWord (T.tag3GatherState X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s).1
          (sweepName s.freshBase
            (T.tag3GatherPre X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length
              []).2.1 4)).length
        (chordNewYs M
          (T.tag3Gathered X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length
            []).fringe
          (T.tag3GatherState X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s).freshBase d) := rfl
  rw [e, evSize_append, evSize_append, evSize_append, evSize_bornEvents]
  have e₁ : (clearData₀ s hostIn legs [] root stem fringe fun _ => 0).fringe = fringe := rfl
  have e₂ : (clearData₀ s hostIn legs [] root stem fringe fun _ => 0).stem = stem := rfl
  rw [e₁, e₂] at h₁
  rw [e₁] at h₄
  omega

/-- The objects of a replay state: its words, ribbons, macro size, recipe constructors, record entries, strand
starts, probes and probe constructors. -/
theorem objectCount_parts (m : MacroState) : m.objectCount = m.1.1.length + m.1.2.1.length + m.1.macroSize +
    recipeSum m.1.2.2 + evSize m.wiring + m.strands.length + m.probes.length + (m.probes.map Expr.nodeCount).sum := by
  unfold MacroState.objectCount Macro.macroSize evSize
  rw [objectCount_recipes]
  omega

/-- An arithmetic bound used for the objects of the move of tag 3. -/
theorem arith_objects {WU WS RU RS AU AS CU CS EU ES SU SS n P D A L S nb nv Lf V2 Z2 Z3 : ℕ}
    (hW : WU ≤ WS + 17000000 * (V2 * Z2)) (hR : RU ≤ RS + 300 * (n + P + D + 1))
    (hA : AU ≤ AS + 300 * (n + P + D + 1)) (hC : CU ≤ CS + 80000000000 * Z3)
    (hE : EU ≤ ES + 80 * (L + S + nb + 4) + 6 * (nb + Lf) + 12) (hS : SU ≤ SS + 4)
    (hP : P = nb + nv + S + L) (hD : D = Lf) (hnb : nb ≤ n) (hVZ : V2 * Z2 ≤ V2 * Z3)
    (hZ : n + P + D + A + 1 ≤ Z3) :
    WU + RU + AU + CU + EU + SU ≤ WS + RS + AS + CS + ES + SS + (17000000 * V2 + 80000001000) * Z3 := by
  have e : (17000000 * V2 + 80000001000) * Z3 = 17000000 * (V2 * Z3) + 80000000000 * Z3 + 1000 * Z3 := by ring
  rw [e]
  have := Nat.mul_le_mul_left 17000000 hVZ
  omega

/-- **The objects of the state after the move of tag 3** (Lemma 14.23): at the drawing data of a route-typed shape, they
grow by at most a cube of the darts of the live map, the physical nodes, the decoders and the macro size, with a
factor of the square of the number of vacuum letters. -/
theorem Shape.tag3State_objectCount [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    (T.tag3State X M hostIn legs root stem fringe d s).objectCount ≤ s.objectCount +
      (17000000 * (X.vacLetters.length + 1) ^ 2 + 80000001000) *
        (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) ^ 3 := by
  obtain ⟨-, -, hA, hR, hW, hC⟩ := Shape.tag3State_counts T X entrance M M' s hostIn legs physical old shape col sh bg
    col' sh' step P FR typed vacOne vacTypes vacPorts cupsOld W F
  have hE := T.tag3State_evSize X M s hostIn legs W bg
  have hstr := T.tag3State_strands_length X M hostIn legs root stem fringe d s
  have hPr := T.tag3State_probes X M hostIn legs root stem fringe d s
  have oldP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have hP := WrittenData.physNodeCount_eq T W oldP
  have hD := WrittenData.decoderNodeCount_eq T W oldP
  have hnb := length_blackDarts_le M
  have hZ2 : (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) ^ 2 ≤
      (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have hZ1 : M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1 ≤
      (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) ^ 3 :=
    lin_le_cube _ (by omega)
  have hVZ := Nat.mul_le_mul_left ((X.vacLetters.length + 1) ^ 2) hZ2
  rw [objectCount_parts, objectCount_parts s, hPr]
  have key := arith_objects hW hR hA hC hE hstr hP hD hnb hVZ hZ1
  omega

end ReplayTable

end SymPlGH.Record.Direct
