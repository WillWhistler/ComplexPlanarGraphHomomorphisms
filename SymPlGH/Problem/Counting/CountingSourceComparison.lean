module

public import SymPlGH.Statement.PlanarCountingCore
public import PlanarHom.Complexity

/-!
# Equality of the two finite witness counts

The public GH counting source sums Boolean acceptance indicators, while
PlanarHom counts the corresponding subtype of accepted witnesses.
For the same witness polynomial and verifier, these are equal. Identifying
the two polynomial-time counting classes also needs a machine conversion
between the verifier code alphabets.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- The count of a counting problem equals the certificate count of its witness relation. -/
theorem CountingProblem.count_eq_planarHomCertificateCount
    (problem : CountingProblem) (input : List Bool) :
    problem.count input =
      PlanarHom.Complexity.certificateCount
        problem.witnessLength
        (fun xy => problem.accepts xy.1 xy.2) input := by
  classical
  unfold CountingProblem.count PlanarHom.Complexity.certificateCount
  rw [Finset.sum_boole
    (fun witness : Fin (problem.witnessLength.eval input.length) → Bool =>
      problem.accepts input (List.ofFn witness) = true)
    Finset.univ]
  simp [Fintype.card_subtype]

/-- Source-counting-class transport once the fixed binary/`Γ′`
verifier codecs are supplied as standard polynomial-time machines. -/
theorem CountingProblem.planarHomCertificateSharpP_of_codecs
    (problem : CountingProblem)
    (inputWriter : Nonempty
      (Turing.TM2ComputableInPolyTime
        (PlanarHom.Complexity.BitEncoding.bits.prod
          PlanarHom.Complexity.BitEncoding.bits).encode
        encodeBitPair
        (id : (List Bool × List Bool) → (List Bool × List Bool))))
    (answerWriter : Nonempty
      (Turing.TM2ComputableInPolyTime
        encodeBool
        PlanarHom.Complexity.BitEncoding.bool.encode
        (id : Bool → Bool))) :
    PlanarHom.Complexity.CertificateSharpP problem.count := by
  have verifierMachine :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      inputWriter problem.verifier
  have binaryVerifier :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      verifierMachine answerWriter
  refine ⟨problem.witnessLength,
    (fun xy => problem.accepts xy.1 xy.2), binaryVerifier, ?_⟩
  intro input
  exact problem.count_eq_planarHomCertificateCount input

end PlanarCounting.Statement
