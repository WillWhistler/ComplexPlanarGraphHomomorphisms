module

public import SymPlGH.Problem.ParallelMixedCode
public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import SymPlGH.Problem.Public.PublicBitPromise
public import PlanarHom.MachineOutputTransport

/-!
# Physical public GH parallel-edge query writer

The source's exact unary-count mixed-code compiler replicates each
edge occurrence. The public graph codecs then print the
literal GH graph word; the plane certificate carries no bytes.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

/-- The bitized public GH input has a polynomial-time physical writer for
the one-label mixed code. -/
theorem fp_publicToMixedCode :
    FP SymPlGH.GHStatement.publicInputBits MixedCode.encoding
      (fun input : PlaneGraphInput =>
        input.toPlanarHomMixedInput.val) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      SymPlGH.GHStatement.publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hfirst :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hdecode PlaneGraphInput.toPlanarHomMixedInput_polytime
  have htyped : FP SymPlGH.GHStatement.publicInputBits
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      PlaneGraphInput.toPlanarHomMixedInput := by
    simpa only [FP, BitEncoding.toFinEncoding,
      Function.comp_def, id_eq] using hfirst
  exact htyped.transportOutput (by intro _; rfl)

/-- With a unary copy count and a bitized public graph word, the
physical machine prints the exact official public GH graph word for
the replicated plane input. The bound covers every typed input. -/
theorem PlaneGraphInput.parallel_word_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitEncoding.unaryNat.prod
        SymPlGH.GHStatement.publicInputBits).encode
      encodePlaneGraphInput
      (fun pair : ℕ × PlaneGraphInput => pair.2.parallel pair.1)) := by
  let I := BitEncoding.unaryNat.prod SymPlGH.GHStatement.publicInputBits
  have hcount : FP I BitEncoding.unaryNat Prod.fst :=
    PairProjectionMachines.fp_fst _ _
  have hgraph : FP I SymPlGH.GHStatement.publicInputBits Prod.snd :=
    PairProjectionMachines.fp_snd _ _
  have hsource : FP I (BitEncoding.unaryNat.prod MixedCode.encoding)
      (fun pair : ℕ × PlaneGraphInput =>
        (pair.1, pair.2.toPlanarHomMixedInput.val)) :=
    (hcount.pair (hgraph.comp fp_publicToMixedCode)).congr
      (fun _ => rfl)
  have hparallel : FP I MixedCode.encoding
      (fun pair : ℕ × PlaneGraphInput =>
        pair.2.toPlanarHomMixedInput.val.parallelLabel 0 pair.1) :=
    hsource.comp (PlanarHom.MixedParallelMachines.fp_parallelLabel 0)
  have hraw : FP I GraphCode.encoding
      (fun pair : ℕ × PlaneGraphInput =>
        (pair.2.toPlanarHomMixedInput.val.parallelLabel 0 pair.1).underlying) :=
    hparallel.comp MixedCode.fp_underlying
  have hword :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hraw planarHomGraph_to_public_polytime
  obtain ⟨machine⟩ := hword
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro pair
  have hcode := pair.2.parallel_sourceCode pair.1
  have houtput : GraphCode.ofPlanarHomCode
      (pair.2.val.toPlanarHomCode.parallel pair.1) =
      (pair.2.parallel pair.1).val := by
    calc
      _ = GraphCode.ofPlanarHomCode
            (pair.2.parallel pair.1).val.toPlanarHomCode :=
          congrArg _ (PlaneGraphInput.parallel_toPlanarHomCode
            pair.2 pair.1).symm
      _ = _ := GraphCode.of_toPlanarHomCode _
  simpa [I, BitEncoding.toFinEncoding,
    encodePlaneGraphInput, hcode, houtput] using machine.outputsFun pair

end PlanarCounting.Statement
