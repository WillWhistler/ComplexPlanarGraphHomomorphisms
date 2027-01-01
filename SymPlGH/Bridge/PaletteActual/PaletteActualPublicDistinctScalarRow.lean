module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceTrace
public import SymPlGH.Bridge.PermutationTableWordNaturalProgram
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.FieldPowerProgram

/-!
# Fixed-field scalar row for a bare distinct-scope CSP instance

The projective correction for each physical factor is the power of
one fixed reciprocal-crossing scalar by the public route-word length.
This standard TM2 computes those powers from the raw CSP word.  It
does not read the actual gadget code or infer the scalar from its
matrix, which would fail for a zero diagonal table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- One costed scalar from the public route table and the fixed
reciprocal-crossing unit in the compiler resources. -/
noncomputable def publicDistinctScopeRouteScalarProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicDistinctScopeInput L) P.K
      (publicDistinctScopeInputBitEncoding L)
      (valueBitEncoding P) := by
  let Input := publicDistinctScopeInputBitEncoding L
  let T := finitePermutationTableBitEncoding
  let B := prodBitEncoding natBitEncoding
    (listBitEncoding natBitEncoding)
  let N := listBitEncoding natBitEncoding
  let U := listBitEncoding unitBitEncoding
  let route : Program _ _ Input publicScopeRouteInputBitEncoding :=
    Program.eraseSubtype publicScopeRouteInputBitEncoding _
  let table := publicScopeFinitePermutationTableProgram.comp route
  let word := adjacentTableWordProgram.comp table
  let natural := adjacentWordAsNaturalListProgram.comp word
  let indices := (projectSecond natBitEncoding N).comp natural
  let markers := (mapFramedList
    (constant natBitEncoding unitBitEncoding ())).comp indices
  let base : Program _ _ Input P.bitEncoding :=
    constant Input P.bitEncoding (R.inverseCrossingScalar : P.K)
  let power := P.fieldPowerMarkersProgram.comp
    (base.fanout markers)
  exact (presentation_value_encoding_adapters P).toStatementProgram.comp power

/-- `publicDistinctScopeRouteScalarProgram` computes `publicDistinctScopeRouteScalar`. -/
@[simp] theorem publicDistinctScopeRouteScalarProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicDistinctScopeInput L) :
    (publicDistinctScopeRouteScalarProgram P L R).run input =
      publicDistinctScopeRouteScalar R input := by
  simp [publicDistinctScopeRouteScalarProgram,
    publicDistinctScopeRouteScalar,
    ValueEncodingAdapters.toStatementProgram]
  change (R.inverseCrossingScalar : P.K) ^
      ((adjacentWordOfTable input.val.val.2
        (publicScopeRoutePerm input.val.val.1
          (input.val.val.2 + 1) input.val.property)).map
            Fin.val).length = _
  simp

/-- The whole scalar row is computed from the original CSP source
through the same certified canonical input list as the factor writer. -/
noncomputable def publicDistinctInstanceScalarRowProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicDistinctInstanceInput L) (List P.K)
      (publicDistinctInstanceInputBitEncoding L)
      (listBitEncoding (valueBitEncoding P)) :=
  (mapFramedList (publicDistinctScopeRouteScalarProgram P L R)).comp
    (publicDistinctInstanceCanonicalInputsProgram L)

/-- The scalar row program lists the scalars of the canonical inputs. -/
@[simp] theorem publicDistinctInstanceScalarRowProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (R : FixedActualCSPRoutingResources P.palette L)
    (source : PublicDistinctInstanceInput L) :
    (publicDistinctInstanceScalarRowProgram P L R).run source =
      (publicDistinctInstanceCanonicalInputs L source).map
        (publicDistinctScopeRouteScalar R) := by
  simp [publicDistinctInstanceScalarRowProgram]

end SymPlGH.Bridge
