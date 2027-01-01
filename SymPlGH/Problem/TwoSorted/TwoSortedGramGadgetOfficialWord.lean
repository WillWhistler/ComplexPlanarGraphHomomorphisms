module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficial

/-!
# Public word of the official two-centre query

The query bytes depend only on the checked source code. The fixed field,
the two coefficient tables and the chosen proof of planarity do not
appear in the serialized instance.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Problem.GraphMatrix

/-- Raw official CSP code before adding its field and plane promises. -/
def gramTwoCentreOfficialRaw (source : Code) :
    BinaryPlanarCSP.Statement.RawCode :=
  labelledBlockCSPRaw (gramTwoCentreGraphCode source)
    (gramTwoCentreGraphCode_valid source)
    (typedEdgeLabels (gramTwoCentreTypedEdges source))

/-- The exact target bytes of a source-paid query printer. -/
def encodeGramTwoCentreOfficialRaw (source : Code) :
    List Alphabet :=
  BinaryPlanarCSP.Statement.encodeRawCode
    (gramTwoCentreOfficialRaw source)

/-- The official query word is the raw code word, independently of the
tables and of the geometric witness. -/
theorem gramTwoCentreOfficialInput_encode
    {l r : ℕ} (field : ExactFieldPresentation)
    (B C : Fin l → Fin r → field.K)
    (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    BinaryPlanarCSP.Statement.encodePlaneInput
        (twoBlockPresentation field B C)
        (gramTwoCentreOfficialBinaryCSPInput field B C source hsource) =
      encodeGramTwoCentreOfficialRaw source := by
  rfl

end SymPlGH.TwoSorted
