module

public import SymPlGH.Problem.VerifierPairCodecRun

/-!
# Polynomial-time certificate-verifier pair codec

The exact finite TM2 prints the public verifier-pair word from
PlanarHom's binary pair word. Its run length is linear in the source
word. Combined with the one-symbol Boolean answer codec, every public
counting source belongs to PlanarHom's certificate-counting class.
-/

@[expose] public section

namespace PlanarCounting.Statement.VerifierPairCodec

open Turing
open SymPlGH.Complexity.TM2Run

/-- The running time bound `3n + 4` of the pair writer. -/
noncomputable def writerTimePolynomial : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X + 4

/-- The writer time polynomial is `3n + 4`. -/
@[simp] theorem writerTimePolynomial_eval (n : ℕ) :
    writerTimePolynomial.eval n = 3 * n + 4 := by
  simp [writerTimePolynomial]

/-- The polynomial-time witness of the verifier pair writer. -/
noncomputable def writerPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (PlanarHom.Complexity.BitEncoding.bits.prod
        PlanarHom.Complexity.BitEncoding.bits).encode
      encodeBitPair
      (id : (List Bool × List Bool) → (List Bool × List Bool)) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Alphabet
  time := writerTimePolynomial
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    have run := writeRun pair.1 pair.2
    have htime :
        3 * pair.1.length + 2 * pair.2.length + 7 ≤
          writerTimePolynomial.eval
            ((PlanarHom.Complexity.BitEncoding.bits.prod
              PlanarHom.Complexity.BitEncoding.bits).encode pair).length := by
      simp only [writerTimePolynomial_eval,
        PlanarHom.Complexity.BitEncoding.prod_length,
        PlanarHom.Complexity.BitEncoding.bits, id_eq]
      omega
    have bounded := EvalsToInTime.mono run htime
    simpa using bounded

end PlanarCounting.Statement.VerifierPairCodec

namespace PlanarCounting.Statement

/-- Every counting problem's count is a certificate #P function. -/
theorem CountingProblem.planar_hom_certificate_sharp_p
    (problem : CountingProblem) :
    PlanarHom.Complexity.CertificateSharpP problem.count :=
  problem.planarHomCertificateSharpP_of_inputCodec
    ⟨VerifierPairCodec.writerPolytimeWitness⟩

end PlanarCounting.Statement
