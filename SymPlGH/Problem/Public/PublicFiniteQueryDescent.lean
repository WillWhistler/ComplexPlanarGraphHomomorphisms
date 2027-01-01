module

public import SymPlGH.Problem.Induction
public import SymPlGH.Problem.Public.PublicFiniteQueryAlgorithmTransfer
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-! Strict descents certified by reciprocal costed reductions. -/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Reduction.Exact (StructuredFiniteQuery)

/-- Exact finite-query reduction between two encoded public GH problems. -/
abbrev PublicFiniteQuery {q m : ℕ} (source : Presentation q)
    (target : Presentation m) :=
  StructuredFiniteQuery publicInputBits.toFinEncoding publicInputBits.toFinEncoding
    (numberFieldEncoding source.field.planarHomBasis).toFinEncoding
    (numberFieldEncoding target.field.planarHomBasis).toFinEncoding
    (value source) (value target)

/-- Transport a branch through a presentation whose measure is at
most the root measure. Every descent remains strict at the root. -/
theorem GHBranchCertificate.transfer
    {source root : GHMember} (branch : GHBranchCertificate source)
    (measure : source.measure ≤ root.measure)
    (fp : HasPolynomialTimeAlgorithm source.2 → HasPolynomialTimeAlgorithm root.2)
    (hard : IsTuringHard source.2 → IsTuringHard root.2) :
    GHBranchCertificate root := by
  cases branch with
  | hard proof => exact .hard (hard proof)
  | fp proof => exact .fp (fp proof)
  | descent children smaller fpOfChildren hardOfChild =>
    exact .descent children (fun child member => (smaller child member).trans_le measure)
      (fun allFP => fp (fpOfChildren allFP))
      (fun child member childHard => hard (hardOfChild child member childHard))

end SymPlGH.GHStatement
