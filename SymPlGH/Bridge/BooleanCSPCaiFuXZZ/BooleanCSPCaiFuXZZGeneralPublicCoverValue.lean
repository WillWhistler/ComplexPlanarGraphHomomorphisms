module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicActiveSource
public import SymPlGH.Problem.GHPottsRationalPresentation
public import SymPlGH.Problem.PaperBOGraphCode
public import SymPlGH.Problem.Twin.TwinSplitNumericFiniteQuery
public import SymPlGH.Problem.StructuredOracleOutputSize

/-!
# Exact vertex-cover value and isolate correction for the XZZ source

The source graph of the Xia–Zhang–Zhao construction may have any
degree. We identify its public vertex-cover count with a fixed
rational two-state graph-homomorphism value, so the repository's paid
active-vertex printer gives the exact factor for deleted isolates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

noncomputable section

/-- A rational NAND interaction counts independent sets, and hence
vertex covers by complement, on the same ordered public edge list. -/
def caiFuXZZCoverGHPresentation : SymPlGH.GHStatement.Presentation 2 where
  field := rationalExactField
  interaction := {
    table i j := (independentSetNAND i j : ℚ)
    symmetric i j := by fin_cases i <;> fin_cases j <;>
      rfl
  }

/-- The exact rational cover count of any public plane graph. Source
vertices of degree zero remain part of the assignment domain. -/
def caiFuXZZGeneralPublicCoverValue (input : PlaneGraphInput) : ℚ :=
  (Nat.card {cover : Finset (Fin input.val.vertices) //
    GraphVertexCover
      (edgesOfCode (PlaneGraphInput.toLocalGraphCode input)) cover} : ℚ)

/-- The public cover count is a fixed two-state GH value. This applies
to arbitrary degrees, loops, and parallel edge occurrences. -/
theorem caiFuXZZGeneralPublicCoverValue_eq_gh
    (input : PlaneGraphInput) :
    caiFuXZZGeneralPublicCoverValue input =
      SymPlGH.GHStatement.value caiFuXZZCoverGHPresentation input := by
  let code := PlaneGraphInput.toLocalGraphCode input
  have hnatural :
      value independentSetNAND code =
        Nat.card {cover : Finset (Fin code.val.variableCount) //
          GraphVertexCover (edgesOfCode code) cover} := by
    calc
      _ = value independentSetNAND
          (ofEdges code.val.variableCount (edgesOfCode code)) := by
            rw [ofEdges_edgesOfCode]
      _ = Nat.card {selected : Finset (Fin code.val.variableCount) //
            GraphIndependent (edgesOfCode code) selected} :=
              independentSetNAND_value_eq_card _
      _ = _ := graphIndependent_card_eq_vertexCover_card _
  have hcast := value_natural_cast
    caiFuNandRationalClassPresentation independentSetNAND code
  have hpublic :=
    PlaneGraphInput.toLocalGraphCode_value
      caiFuXZZCoverGHPresentation input
  change (Nat.card {cover : Finset (Fin code.val.variableCount) //
      GraphVertexCover (edgesOfCode code) cover} : ℚ) = _
  rw [← hpublic]
  change (Nat.card {cover : Finset (Fin code.val.variableCount) //
      GraphVertexCover (edgesOfCode code) cover} : ℚ) =
    value (fun i j => (independentSetNAND i j : ℚ)) code
  exact (hcast.trans (congrArg (fun n : ℕ => (n : ℚ)) hnatural)).symm

/-- Every deleted isolated vertex contributes two independent cover
choices. The scalar exponent is printed in polynomial time from the
original public graph word. -/
theorem caiFuXZZGeneralPublicCoverValue_active
    (input : PlaneGraphInput) :
    caiFuXZZGeneralPublicCoverValue input =
      (2 : ℚ) ^ publicActiveIsolateCountProgram.run input *
        caiFuXZZGeneralPublicCoverValue
          (publicPrintedActivePlaneInputProgram.run input) := by
  rw [caiFuXZZGeneralPublicCoverValue_eq_gh,
    caiFuXZZGeneralPublicCoverValue_eq_gh]
  exact value_eq_publicPrintedActivePlaneInputProgram
    caiFuXZZCoverGHPresentation input

private abbrev XZZQBits :=
  (numberFieldEncoding rationalExactField.planarHomBasis).toFinEncoding

end
end SymPlGH.Bridge
