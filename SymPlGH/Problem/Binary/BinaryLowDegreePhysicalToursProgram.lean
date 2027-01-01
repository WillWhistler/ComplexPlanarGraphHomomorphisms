module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalComponentSeeds
public import SymPlGH.Source.TwoMatchingClosedOrbit
public import SymPlGH.Source.TwoMatchingConnectedEndpoints
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid traversal of all selected physical components

The public graph edge list pays once for its complete successor and
selected-seed programs. A retained-word row then prints an ordered
tour for each selected seed. Later packet extraction can read the
same framed row without an abstract connected-component oracle.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreePhysicalToursProgram := SymPlGH.natBitEncoding
abbrev BinaryLowDegreePhysicalToursProgram.NN := SymPlGH.prodBitEncoding N_binaryLowDegreePhysicalToursProgram N_binaryLowDegreePhysicalToursProgram
open BinaryLowDegreePhysicalToursProgram
abbrev BinaryLowDegreePhysicalToursProgram.Edges := SymPlGH.listBitEncoding NN
abbrev Row_binaryLowDegreePhysicalToursProgram := SymPlGH.listBitEncoding N_binaryLowDegreePhysicalToursProgram

/-- Standard-TM2 batch of exact physical successor tours, one for
each paid selected numeric component seed. -/
noncomputable def binaryLowDegreePhysicalToursProgram :
    Program (List (ℕ × ℕ)) (List (List ℕ))
      Edges (SymPlGH.listBitEncoding Row_binaryLowDegreePhysicalToursProgram) :=
  (retainedWordRow binaryLowDegreePhysicalOrbitProgram).comp
    ((Program.identity Edges).fanout
      binaryLowDegreePhysicalComponentSeedsProgram)

/-- The tours program computes the successor orbit of every component seed. -/
@[simp] theorem binaryLowDegreePhysicalToursProgram_run
    (edges : List (ℕ × ℕ)) :
    binaryLowDegreePhysicalToursProgram.run edges =
      (binaryLowDegreePhysicalComponentSeedsProgram.run edges).map
        (fun seed => binaryLowDegreePhysicalOrbitProgram.run
          (edges, seed)) := by
  simp [binaryLowDegreePhysicalToursProgram]

end SymPlGH.GHStatement
