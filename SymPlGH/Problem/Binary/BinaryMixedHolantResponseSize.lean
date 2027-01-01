module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCSP
public import SymPlGH.Problem.Graph.GraphEncodingSize
public import SymPlGH.Problem.Planar.PlanarHomAnswerReverse
public import SymPlGH.Complexity.PolynomialBound

/-!
# Answer size of a fixed mixed Boolean Holant roster

The exact CSP identity supplies a common denominator and coordinate
height bound. The public graph word pays for all edge assignments and
vertex factors, including zero-degree vertices. The roster is fixed.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge SymPlGH.Complexity
open PlanarHom.Complexity

/-- An unused two-state palette carries exactly the source field and
rational-coordinate answer convention. -/
abbrev binaryMixedHolantValueCodec
    (E : ExactFieldPresentation) : SymPlGH.Statement.Presentation 2 where
  K := E.K
  field := E.field
  algebra := E.algebra
  dimension := E.dimension
  coordinates := E.coordinates
  intoQbar := E.intoQbar
  palette := ⟨[], []⟩

/-- The fixed-field output representation used by the regular GH
source is reachable from the statement's Boolean coordinate word by
a paid reader. -/
theorem binaryMixedHolant_valueToFieldPolytime
    (E : ExactFieldPresentation) :
    PolytimeComputable
      (valueBitEncoding (binaryMixedHolantValueCodec E))
      (numberFieldEncoding E.planarHomBasis).toFinEncoding
      (id : E.K → E.K) := by
  have hraw := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      (encodeValue E) (encodeValue_injective E)⟩
    E.planar_hom_answer_reader
  change Nonempty (Turing.TM2ComputableInPolyTime
    (bitizedEncoding (encodeValue E) (encodeValue_injective E)).encode
    (numberFieldEncoding E.planarHomBasis).encode
    (id : E.K → E.K))
  exact hraw

end SymPlGH.GHStatement
