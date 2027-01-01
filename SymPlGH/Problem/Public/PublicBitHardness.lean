module

public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Problem.Planar.PlanarHomGraphHardness
public import PlanarHom.FisherExpansionMachines

/-!
# Hardness transport to exact public GH codewords

The binary graph oracle makes one query to the public graph oracle
whose symbols and answer coordinates are encoded with the fixed
three-bit alphabet code. The compiler charges all query and answer
bits and accepts every raw promised graph word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines

abbrev rawGraphCode :=
  BitEncoding.bits.restrict PlanarHom.Complexity.GraphCode.PlanarInput

def preparePublic
    (raw : {bits : Bits // PlanarHom.Complexity.GraphCode.PlanarInput bits}) :
    Bits × List PlaneGraphInput :=
  ([], [PlaneGraphInput.ofPlanarHomGraphRaw raw])

private theorem fp_rawGraphToPublic :
    FP rawGraphCode publicInputBits
      PlaneGraphInput.ofPlanarHomGraphRaw := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    PlaneGraphInput.ofPlanarHomGraphRaw_polytime
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  simpa only [FP, BitEncoding.toFinEncoding, publicInputBits,
    BitEncoding.ofLocal, Function.comp_def, id_eq] using h

theorem fp_preparePublic :
    FP rawGraphCode
      (BitEncoding.bits.prod publicInputBits.list)
      preparePublic := by
  have hsingle : FP rawGraphCode publicInputBits.list
      (fun raw => [PlaneGraphInput.ofPlanarHomGraphRaw raw]) :=
    fp_rawGraphToPublic.comp
      (PlanarHom.FisherCodeMachines.fp_singleton publicInputBits)
  exact ((fp_const rawGraphCode BitEncoding.bits []).pair hsingle).congr
    (fun _ => rfl)

private theorem fp_publicAnswerToField {q : ℕ} (P : Presentation q) :
    FP (publicAnswerBits P)
      (numberFieldEncoding P.field.planarHomBasis)
      (id : P.field.K → P.field.K) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      (encodeValue P.field) (encodeValue_injective P.field)⟩
    P.field.planar_hom_answer_reader
  have hfun : (id ∘ id : P.field.K → P.field.K) = id := rfl
  rw [hfun] at h
  simpa only [FP, BitEncoding.toFinEncoding, publicAnswerBits,
    BitEncoding.ofLocal] using h

def recoverPublic {q : ℕ} (P : Presentation q)
    (pair : Bits × List P.field.K) : P.field.K :=
  pair.2.headD 0

theorem fp_recoverPublic {q : ℕ} (P : Presentation q) :
    FP (BitEncoding.bits.prod (publicAnswerBits P).list)
      (numberFieldEncoding P.field.planarHomBasis)
      (recoverPublic P) := by
  have h := ((fp_snd BitEncoding.bits (publicAnswerBits P).list).comp
      (PlanarHom.ListDecompositionMachines.fp_headD
        (publicAnswerBits P) 0)).comp
      (fp_publicAnswerToField P)
  exact h.congr (fun _ => rfl)

/-- An actual one-query charged reduction converts the binary graph
promise to the exact bitized public GH oracle. -/
noncomputable def graphToPublicBitOracle {q : ℕ} (P : Presentation q) :
    PromisePolyTimeTuringReduction
      (graphOracleProblem P) (publicBitProblem P) := by
  let bound := Classical.choose (publicBitProblem_answer_bound P)
  have hbound := Classical.choose_spec (publicBitProblem_answer_bound P)
  apply nonadaptiveReduction (p := bound)
    rawGraphCode BitEncoding.bits publicInputBits
    (publicAnswerBits P)
    (numberFieldEncoding P.field.planarHomBasis)
    (graphOracleProblem P) (publicBitProblem P)
    preparePublic (value P) (recoverPublic P)
    (Classical.choice fp_preparePublic)
    (Classical.choice (fp_recoverPublic P))
    (fun raw h => (⟨raw, h⟩ :
      {bits : Bits // PlanarHom.Complexity.GraphCode.PlanarInput bits}))
    (fun _ _ => rfl)
  · intro raw h query hquery
    have he : query = PlaneGraphInput.ofPlanarHomGraphRaw ⟨raw, h⟩ := by
      simpa only [preparePublic, List.mem_singleton] using hquery
    subst query
    exact publicBitProblem_valid_encode P _
  · intro query _
    exact publicBitProblem_value_encode P query
  · intro raw h
    simp only [preparePublic, recoverPublic, List.map_singleton,
      List.headD_cons]
    exact (graphOracleValue_raw P ⟨raw, h⟩).symm
  · exact hbound

/-- Source PlanarHom hardness reaches an oracle with the literal public GH
query and answer words after fixed three-bit alphabet encoding. -/
theorem publicBitProblem_promisedSharpPHard_of_mixed
    {q : ℕ} (P : Presentation q)
    (hard : PromisedSharpPHard
      (MixedCode.evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1))) :
    PromisedSharpPHard (publicBitProblem P) :=
  (graphOracle_promisedSharpPHard_of_mixed P hard).trans
    (graphToPublicBitOracle P)

end SymPlGH.GHStatement
