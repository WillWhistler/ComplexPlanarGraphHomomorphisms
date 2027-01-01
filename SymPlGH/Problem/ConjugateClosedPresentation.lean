module

public import SymPlGH.Statement.GHDefs
public import SymPlGH.Statement.QbarConjugation
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Conjugation-closed exact fields for finite GH interactions

Every finite algebraic interaction can be presented in a number field
stable under the chosen complex conjugation. The presentation keeps a
fixed rational-coordinate basis, so it has the same exact output format
as other GH presentations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open scoped Classical
open PlanarCounting.Statement
open SymPlGH.Statement
  (conjugateClosedQbarField conjugateClosedQbarField_closed
    conjugateClosedQbarField_mem qbarConj qbarConj_embed)
open SymPlGH.Bridge

/-- A fixed rational-coordinate presentation of the number field generated
by a finite set and its conjugates. -/
def conjugateClosedExactField (constants : Finset Qbar) :
    ExactFieldPresentation where
  K := conjugateClosedQbarField constants
  dimension := Module.finrank ℚ (conjugateClosedQbarField constants)
  coordinates := (Module.finBasis ℚ
    (conjugateClosedQbarField constants)).equivFun
  intoQbar := (conjugateClosedQbarField constants).val.toRingHom

/-- Exact conjugation on the generated number field. -/
def conjugateClosedExactFieldConj (constants : Finset Qbar) :
    (conjugateClosedExactField constants).K →+*
      (conjugateClosedExactField constants).K where
  toFun x := ⟨qbarConj x.1,
    conjugateClosedQbarField_closed constants x.2⟩
  map_one' := Subtype.ext (map_one qbarConj)
  map_mul' x y := Subtype.ext (map_mul qbarConj x.1 y.1)
  map_zero' := Subtype.ext (map_zero qbarConj)
  map_add' x y := Subtype.ext (map_add qbarConj x.1 y.1)

/-- The exact-field operation realizes ordinary complex conjugation. -/
theorem conjugateClosedExactFieldConj_complex
    (constants : Finset Qbar)
    (x : (conjugateClosedExactField constants).K) :
    (qbarComplexEmbedding.comp
      (conjugateClosedExactField constants).intoQbar)
      (conjugateClosedExactFieldConj constants x) =
    star ((qbarComplexEmbedding.comp
      (conjugateClosedExactField constants).intoQbar) x) := by
  exact qbarConj_embed x.1

end SymPlGH.GHStatement
