module

public import SymPlGH.Problem.Bipartite.BipartiteConnectedRouting
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Connected public symmetric-block GH to bare block queries

Every connected public plane multigraph is tested for a bipartition.
On success, the costed router feeds the proved two-query `T(B)`
reduction. On failure, the query list is empty and the exact recovery
value is zero. The empty public graph is included.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev BipartiteConnectedPublicReduction.AnswerBits {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.field.toValueCodecPresentation
open BipartiteConnectedPublicReduction

def routedReduction_bipartiteConnectedPublicReduction
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :=
  (connectedProperBlockReverseFiniteQuery P).precomposeInput
    routeConnectedPublicGraphProgram

/-- A successful connected public input writes the two checked block
queries. A rejected input writes no queries. -/
def connectedPublicBlockQueriesProgram
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :
    Program ConnectedPublicGraphInput
      (List SymPlGH.TwoSorted.PlaneInput)
      connectedPublicGraphBits
      (SymPlGH.listBitEncoding
        SymPlGH.TwoSorted.publicInputBits) := by
  let Q := SymPlGH.listBitEncoding
    SymPlGH.TwoSorted.publicInputBits
  let candidate := (routedReduction_bipartiteConnectedPublicReduction P).queryProgram
  let empty := constant connectedPublicGraphBits Q
    ([] : List SymPlGH.TwoSorted.PlaneInput)
  exact (selectByBool Q).comp
    (connectedPublicSuccessProgram.fanout
      (candidate.fanout empty))

/-- The block queries program returns the routed reduction's queries when the bipartite colouring
    of the graph succeeds, and no queries otherwise. -/
@[simp] theorem connectedPublicBlockQueriesProgram_run
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (input : ConnectedPublicGraphInput) :
    (connectedPublicBlockQueriesProgram P).run input =
      if (bipartiteColoring input.val).1 then
        (routedReduction_bipartiteConnectedPublicReduction P).queries input else [] := by
  simp [connectedPublicBlockQueriesProgram,
    Program.comp_run, Program.fanout_run,
    selectByBool_run, connectedPublicSuccessProgram_run,
    (routedReduction_bipartiteConnectedPublicReduction P).queryProgram_run]

/-- The recovery program returns zero on the failed-bipartition branch
and otherwise invokes the connected two-query recovery. -/
def connectedPublicBlockRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :
    Program
      (ConnectedPublicGraphInput × List P.field.K) P.field.K
      (SymPlGH.prodBitEncoding connectedPublicGraphBits
        (SymPlGH.listBitEncoding (AnswerBits P)))
      (AnswerBits P) := by
  let V := AnswerBits P
  let L := SymPlGH.listBitEncoding V
  let I := SymPlGH.prodBitEncoding connectedPublicGraphBits L
  let source : Program _ ConnectedPublicGraphInput I
      connectedPublicGraphBits :=
    projectFirst connectedPublicGraphBits L
  let flag := connectedPublicSuccessProgram.comp source
  let candidate := (routedReduction_bipartiteConnectedPublicReduction P).recoveryProgram
  let zero := constant I V (0 : P.field.K)
  exact (selectByBool V).comp
    (flag.fanout (candidate.fanout zero))

/-- Running `connectedPublicBlockRecoveryProgram` on `(input, answers)` returns `if
    (bipartiteColoring input.val).1 then (routedReduction P).recover input answers else 0`. -/
@[simp] theorem connectedPublicBlockRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (input : ConnectedPublicGraphInput)
    (answers : List P.field.K) :
    (connectedPublicBlockRecoveryProgram P).run
      (input, answers) =
      if (bipartiteColoring input.val).1 then
        (routedReduction_bipartiteConnectedPublicReduction P).recover input answers else 0 := by
  change
    (if connectedPublicSuccessProgram.run input then
      (routedReduction_bipartiteConnectedPublicReduction P).recoveryProgram.run (input, answers)
      else (0 : P.field.K)) = _
  rw [connectedPublicSuccessProgram_run,
    (routedReduction_bipartiteConnectedPublicReduction P).recoveryProgram_run]
  rfl

/-- A costed nonadaptive reduction from symmetric-block GH on every
connected public plane multigraph to bare `T(B)`. -/
def connectedPublicBlockReverseFiniteQuery
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :
    StructuredFiniteQuery connectedPublicGraphBits
      SymPlGH.TwoSorted.publicInputBits
      (AnswerBits P) (AnswerBits P)
      (fun input : ConnectedPublicGraphInput =>
        value P.symmetricBlockPresentation input.val)
      (bareValue P) := by
  let queryProgram := connectedPublicBlockQueriesProgram P
  let recoveryProgram := connectedPublicBlockRecoveryProgram P
  exact {
    toFiniteQuery := {
      queries := queryProgram.run
      recover := fun input answers =>
        recoveryProgram.run (input, answers)
      correct := by
        intro input
        change (connectedPublicBlockRecoveryProgram P).run
          (input, ((connectedPublicBlockQueriesProgram P).run input).map
            (bareValue P)) =
          value P.symmetricBlockPresentation input.val
        rw [connectedPublicBlockQueriesProgram_run,
          connectedPublicBlockRecoveryProgram_run]
        by_cases h : (bipartiteColoring input.val).1 = true
        · simp only [h, ↓reduceIte]
          have hcorrect := (routedReduction_bipartiteConnectedPublicReduction P).correct input
          have hroute := routeConnectedPublicGraph_of_success input h
          rw [routeConnectedPublicGraphProgram_run, hroute] at hcorrect
          exact hcorrect
        · have hfalse : (bipartiteColoring input.val).1 = false := by
            cases hb : (bipartiteColoring input.val).1 <;> simp_all
          simp only [hfalse]
          exact (symmetricBlock_value_zero_of_rejectedColoring
            P input.val h).symm
    }
    queryProgram := queryProgram
    recoveryProgram := recoveryProgram
    queryProgram_run := by intro _; rfl
    recoveryProgram_run := by intro _; rfl
  }

end
end SymPlGH.GHStatement
