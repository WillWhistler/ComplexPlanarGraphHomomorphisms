module

public import SymPlGH.Statement.GHDefs
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Statement.GHPresentationCoverage
public import SymPlGH.Statement.GHDecision
public import SymPlGH.Assembly.Final
public import SymPlGH.Statement.Classification
public import SymPlGH.Paper.Classification.Theorems

/-! The certified theorems of `Challenge.lean`. The canonical definitions come from the library without
importing the challenge; the dichotomy and the decidability statement are the two parts of
`SymPlGH.Assembly.Final.statements`, and Theorems A to E, stated in `SymPlGH.Statement.Classification`, are
proved in `SymPlGH.Paper.Classification.Theorems` and `SymPlGH.Paper.Classification.TheoremsBasic`. -/

@[expose] public section

namespace CertifiedSymPlGH

open PlanarCounting.Statement SymPlGH

/-- Binary natural-number codewords distinguish numbers. -/
theorem encodeNat_injective :
    Function.Injective PlanarCounting.Statement.encodeNat :=
  PlanarCounting.Statement.encodeNat_injective

/-- Rational coordinates distinguish exact field values. -/
theorem encodeValue_injective (F : ExactFieldPresentation) :
    Function.Injective (encodeValue F) :=
  PlanarCounting.Statement.encodeValue_injective F

/-- The public code distinguishes plane multigraph instances. -/
theorem encodePlaneInput_injective :
    Function.Injective encodePlaneGraphInput :=
  PlanarCounting.Statement.encodePlaneGraphInput_injective

/-- Every finite algebraic symmetric interaction has an exact field model. -/
theorem presentationCoverage : SymPlGH.GHStatement.PresentationCoverage :=
  SymPlGH.GHStatement.presentationCoverage

/-- The complex symmetric planar GH complexity dichotomy, a consequence of Theorem A. -/
theorem dichotomy : SymPlGH.GHStatement.DichotomyStatement :=
  SymPlGH.Assembly.Final.statements.1

/-- The two classes of the dichotomy are separated by an algorithm taking the matrix as input
(Theorem 39.4). -/
theorem decidability : SymPlGH.Decision.DecidabilityStatement :=
  SymPlGH.Assembly.Final.statements.2

/-- Theorem A: the classification by the criterion, with its decidability. -/
theorem theoremA : SymPlGH.Classification.TheoremA :=
  SymPlGH.Classification.theoremA

/-- Theorem B: the form of a block, with the value formula. -/
theorem theoremB : SymPlGH.Classification.TheoremB :=
  SymPlGH.Classification.theoremB

/-- Theorem C: twinned Hadamard matrices. -/
theorem theoremC : SymPlGH.Classification.TheoremC :=
  SymPlGH.Classification.theoremC

/-- Theorem D: finite type of a twinned Hadamard matrix is decidable. -/
theorem theoremD : SymPlGH.Classification.TheoremD :=
  SymPlGH.Classification.theoremD

/-- Theorem E: finite type of the matrix gives a polynomial-time algorithm. -/
theorem theoremE : SymPlGH.Classification.TheoremE :=
  SymPlGH.Classification.theoremE

end CertifiedSymPlGH
