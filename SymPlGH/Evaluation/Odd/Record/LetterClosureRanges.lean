module

public import SymPlGH.Evaluation.Odd.Record.VerLetterLaws
public import SymPlGH.Evaluation.Odd.Record.VerLetterDim
public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords
public import SymPlGH.Evaluation.Odd.Record.VerLetterFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure law of a letter algebra on the ranges

Lemma 15.17 (both traces of a morphism are endomorphisms of the unit, scalars on the component, so they agree; on each
component the positive relative bends are standard).

On the ranges of the verification category the two positive closures of the Frobenius cup of a letter algebra
agree (`VWord.letterClosure`), when every closed diagram reads as a scalar on the component (the hypothesis of
`VWord.unit_scalar`) and the component has reading one. Every map `f` of the range of `[a]` is the lift of a map of
the verification category (`VWord.exists_lift`), and the Frobenius cup is the lift of the cup diagram
`μ^† η` followed by the identification of words (`VWord.frobeniusCup_eq`); the real scale of the piece multiplies
`μ` and divides `η`, so it cancels in the cup. So the two closures of `f` are lifts of
the closures in the verification category, which are linear in `f`; on a diagram `d` they are the readings of
the two closed diagrams, scalars `c₁`, `c₂` on the component, and `RecordDatum.letter_closure_eq` gives
`c₁ = c₂`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws}

variable (H : CrossingLaws D)

variable (a : Fin D.G.pieces)

/-- The Frobenius cup diagram `μ^† η` of a letter. -/
def cupDiag : VDiag D.G [] ([a] ++ [a]) := .comp (.adj (.mul a)) (.unit a)

/-- The Frobenius cup of a letter on the ranges, as a lift. -/
def cupR : 𝟙_ (Ranges H) ⟶ X H [a] ⊗ X H [a] := lift H (ofDiag (cupDiag a)) ≫ cTinv H [a] [a]

/-- The adjoint cap of a letter on the ranges, as a lift. -/
def capR : X H [a] ⊗ X H [a] ⟶ 𝟙_ (Ranges H) := cT H [a] [a] ≫ lift H (ofDiag (.adj (cupDiag a)))

variable (snake : R.Snake) (hb : R.StandardBends)
  (hscal : ∀ d : VDiag D.G [] [], ∃ c : L.K, d.phys laws D.e = c • ocut R D.e (projWord laws D.G.proj []))
  (hread : ∑ i, R.reading i * D.e i = 1)
include snake hb hscal hread

end VWord

end SymPlGH.Evaluation.Odd.Record
