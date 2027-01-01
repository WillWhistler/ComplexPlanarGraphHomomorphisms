module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteFactorizationProof
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.StepFour
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.Statement
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineBasis
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Statement
public import SymPlGH.Evaluation.Odd.Overlap.Programs.OverlapClosed
public import SymPlGH.Paper.Section15FactorBases
public import SymPlGH.Paper.Section15FactorCoordinates
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TerminalEvaluation

/-!
# Lemma 15.21 and Theorem 15.22 as printed, each as one theorem

* `lemma_15_21_printed`: Lemma 15.21 (the factors), clauses (a) to (d).
* `theorem_15_22_printed`: Theorem 15.22 (inner products), clauses (a) to (c).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH.Evaluation.Odd.Overlap

/-- **Lemma 15.21 (two kinds of factor)**, as printed, under full marginals and no realisable resolution
of a point. (a) The matrix algebra of each point is the graded tensor product of pairwise
supercommuting graded-simple unital `*`-subalgebras of dimension above one, with realisable
projections onto each factor and its graded commutant, and a realisable projection onto a
subspace of a factor fixing the unit projects onto the scalars or the factor
(`SiteFactorizationStatement`). (b) A factor with a realisable decomposition into lines has a
basis of unitaries of definite parity indexed by a finite abelian group, and in every listed vector
the expectation of a graded product of them has modulus zero or the squared norm
(`LineBasisStatement`, `LabelledStatement`, `factorWithLines_basis`). (c) On such factors whose
graded tensor product is the matrix algebra of a graded space there are coordinates in a finite
abelian group, with affine parity, in which every nonzero vector with the modulus property is a
scalar times the indicator of a coset times a quadratic phase (`CoordinateStatement`,
`factorCoordinates`). (d) In every nonzero listed vector the other factors fall into disjoint
pairs, each with a minimal even projection in the algebra of the pair that fixes the vector
(`PairStatement`). -/
theorem lemma_15_21_printed_core :
    -- (a)
    Structure.SiteFactorizationStatement ∧
    -- (b)
    LabelledProd.LineBasisStatement ∧ Structure.LabelledStatement ∧
    type_of% @LabelledProd.factorWithLines_basis ∧
    -- (c)
    Structure.CoordinateStatement ∧ type_of% @LabelledProd.factorCoordinates ∧
    -- (d)
    Structure.PairStatement :=
  ⟨Structure.siteFactorizationStatement, LabelledProd.lineBasisStatement, Structure.labelledStatement,
    @LabelledProd.factorWithLines_basis, Structure.coordinateStatement, @LabelledProd.factorCoordinates,
    PairWord.pairStatement⟩

/-- **Theorem 15.22 (inner products)**, as printed, with the entries in one number field.
(a) The graded inner product of two product vectors along two partitions of one string is computed
in polynomial time (`OverlapProgram`); (b) the vanishing of the trace of the product of a product
projection with a second one on a subset of its points is decided in polynomial time
(`ZeroTestProgram`); (c) the inner product of two product vectors in the terminal form of
Lemma 15.21 is computed in polynomial time (`TerminalFormEvaluation`). -/
theorem theorem_15_22_printed : OverlapProgramsExist ∧ TerminalFormEvaluation :=
  ⟨overlapProgramsExist, terminalFormEvaluation⟩

end SymPlGH.Paper.PrintedFirstB
