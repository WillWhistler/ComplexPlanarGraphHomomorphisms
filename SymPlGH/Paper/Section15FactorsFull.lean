module

public import SymPlGH.Paper.PrintedFirstB15Overlap

/-!
# Lemma 15.21 (two kinds of factor) in full

* `PrintedFirstB.lemma_15_21_full`: **Lemma 15.21**, with clause (b) in full: every factor with lines has a basis
  of homogeneous unitaries `u_g` in a finite abelian group; line bases exist on every site; for any line bases, the
  graded products of the `u_g` over the factors with lines of one point are a projective group basis of the algebra
  that these factors generate; and the modulus property holds for the graded products of these same `u_g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.Overlap.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Lemma 15.21 (two kinds of factor)**, as printed. (a) `Structure.SiteFactorizationStatement`. (b) Under full
marginals, for actual spinors and a factorization of every site: every factor with lines has a basis of homogeneous
unitaries `u_g`, `g` in a finite abelian group, spanning it, with an actual line code (`LabelledProd.factorsWithLines`,
first clause); line bases, one on each factor with lines of every site, exist (`LabelledProd.siteLines_nonempty`);
and for any such bases the ordered (graded) products of the `u_g` over the factors of one point are a projective
group basis of the algebra that the factors with lines generate, and in every block spinor the expectation of a graded
product of the `u_g`, over the factors with lines of its points, has modulus zero or the squared norm of the spinor
(`LabelledProd.factorsWithLines`); also `LabelledProd.LineBasisStatement`, `Structure.LabelledStatement` and
`factorWithLines_basis`. (c) `Structure.CoordinateStatement` and `factorCoordinates`. (d) `Structure.PairStatement`. -/
theorem lemma_15_21_full :
    -- (a)
    Structure.SiteFactorizationStatement ∧
    -- (b)
    (∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K) (C : ActualCollection L S conj)
      (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors) (hfull : FullMarginals spinors conj)
      (F : ∀ t, SiteFactorization C t),
      (∀ t, Nonempty (LabelledProd.SiteLines (F t))) ∧
      type_of% (LabelledProd.factorsWithLines C spinors hsp hfull F)) ∧
    LabelledProd.LineBasisStatement ∧ Structure.LabelledStatement ∧
    type_of% @LabelledProd.factorWithLines_basis ∧
    -- (c)
    Structure.CoordinateStatement ∧ type_of% @LabelledProd.factorCoordinates ∧
    -- (d)
    Structure.PairStatement :=
  ⟨Structure.siteFactorizationStatement,
    fun _ C spinors hsp hfull F =>
      ⟨fun t => LabelledProd.siteLines_nonempty LabelledProd.lineBasisStatement C t (F t),
        LabelledProd.factorsWithLines C spinors hsp hfull F⟩,
    LabelledProd.lineBasisStatement, Structure.labelledStatement, @LabelledProd.factorWithLines_basis,
    Structure.coordinateStatement, @LabelledProd.factorCoordinates, PairWord.pairStatement⟩

/-- **Lemma 15.21 (two kinds of factor).** The printed statement: `lemma_15_21_full`. -/
alias lemma_15_21_printed := lemma_15_21_full

end SymPlGH.Paper.PrintedFirstB
