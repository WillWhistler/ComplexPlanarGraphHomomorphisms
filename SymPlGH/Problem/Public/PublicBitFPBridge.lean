module

public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import PlanarHom.ArithmeticCircuitPrimitives

/-!
# Exact GH polynomial time and the public promised bit code

The public bit promise accepts precisely the bitized encodings of plane
graphs. On that promise, the answer word is the bitized exact-field
answer. The two physical alphabet converters identify its `InFP`
predicate with the GH challenge's ordinary polynomial-time predicate.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open PlanarCounting.Statement
open PlanarHom.Complexity

private theorem fp_publicAnswerToField {q : ℕ}
    (P : Presentation q) :
    FP (publicAnswerBits P)
      (numberFieldEncoding P.field.planarHomBasis)
      (id : P.field.K → P.field.K) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      (encodeValue P.field) (encodeValue_injective P.field)⟩
    P.field.planar_hom_answer_reader
  simpa [FP, BitEncoding.toFinEncoding, publicAnswerBits,
    BitEncoding.ofLocal, Function.comp_def, id] using h

end

end SymPlGH.GHStatement
