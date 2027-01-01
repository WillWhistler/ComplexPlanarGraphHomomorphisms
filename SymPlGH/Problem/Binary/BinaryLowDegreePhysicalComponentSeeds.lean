module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalOrbitProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Paid one-per-pair orbit seeds

The source-paid successor table has one numeric orbit per open
component and two conjugate orbits per closed component. Enumerate
the least numeric port in every orbit and retain an orbit only when
its representative is at most the representative of the orbit
containing its physical local mate. This is a paid representative
selection; component coverage is a separate semantic theorem.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreePhysicalComponentSeeds := SymPlGH.natBitEncoding
abbrev NN_binaryLowDegreePhysicalComponentSeeds := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalComponentSeeds N_binaryLowDegreePhysicalComponentSeeds
abbrev BinaryLowDegreePhysicalComponentSeeds.Edges := SymPlGH.listBitEncoding NN_binaryLowDegreePhysicalComponentSeeds
open BinaryLowDegreePhysicalComponentSeeds
abbrev Row_binaryLowDegreePhysicalComponentSeeds := SymPlGH.listBitEncoding N_binaryLowDegreePhysicalComponentSeeds

/-- For one candidate representative, print the least numeric port
on the orbit of its local physical mate. -/
noncomputable def binaryLowDegreePartnerOrbitIdProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ
      (SymPlGH.prodBitEncoding Edges N_binaryLowDegreePhysicalComponentSeeds) N_binaryLowDegreePhysicalComponentSeeds := by
  let edges : Program _ _ _ Edges := projectFirst Edges N_binaryLowDegreePhysicalComponentSeeds
  let table := binaryLowDegreeNumericSuccessorTableProgram.comp edges
  let mate := binaryLowDegreeNumericPhysicalMateProgram
  exact numericOrbitIdentifierProgram.comp (table.fanout mate)

/-- Keep precisely the orbit representatives no greater than their
local-mate partner's orbit representative. -/
noncomputable def binaryLowDegreePhysicalComponentSeedsProgram :
    Program (List (ℕ × ℕ)) (List ℕ) Edges Row_binaryLowDegreePhysicalComponentSeeds := by
  let table := binaryLowDegreeNumericSuccessorTableProgram
  let reps := numericVertexRepresentatives.comp table
  let candidate : Program (List (ℕ × ℕ) × ℕ) (ℕ × ℕ)
      (SymPlGH.prodBitEncoding Edges N_binaryLowDegreePhysicalComponentSeeds) NN_binaryLowDegreePhysicalComponentSeeds :=
    (projectSecond Edges N_binaryLowDegreePhysicalComponentSeeds).fanout
      binaryLowDegreePartnerOrbitIdProgram
  let pairs := (retainedWordRow candidate).comp
    ((Program.identity Edges).fanout reps)
  let partnerLess : Program (ℕ × ℕ) Bool NN_binaryLowDegreePhysicalComponentSeeds
      SymPlGH.boolBitEncoding :=
    lessThan.comp ((projectSecond N_binaryLowDegreePhysicalComponentSeeds N_binaryLowDegreePhysicalComponentSeeds).fanout
      (projectFirst N_binaryLowDegreePhysicalComponentSeeds N_binaryLowDegreePhysicalComponentSeeds))
  let keep : Program (ℕ × ℕ) Bool NN_binaryLowDegreePhysicalComponentSeeds
      SymPlGH.boolBitEncoding :=
    (ofFiniteDomain SymPlGH.boolBitEncoding
      SymPlGH.boolBitEncoding Bool.not).comp partnerLess
  exact (mapFramedList (projectFirst N_binaryLowDegreePhysicalComponentSeeds N_binaryLowDegreePhysicalComponentSeeds)).comp
    ((filterFramedList keep).comp pairs)

end SymPlGH.GHStatement
