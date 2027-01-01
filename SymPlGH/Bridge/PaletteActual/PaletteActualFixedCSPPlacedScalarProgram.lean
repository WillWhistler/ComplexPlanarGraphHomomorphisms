module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPCompiledScalarBridge
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedInversePlacement
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctScalarRow

/-!
# Printed scalar for a placed repeated-scope CSP constraint

One standard TM2 computes the product of the identification scalar
and the reciprocal placement-route scalar from the literal public
constraint and unary global cable width. The two physical routes are
the routes used by the checked fixed-resource construction. The
program never attempts to recover a scalar by inspecting a possibly
zero diagonal matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The exact reciprocal placement-route scalar from the same
canonical permutation table printed by the physical writer. -/
noncomputable def publicScopeRouteScalarProgram
    {d : ℕ} (P : Presentation d) (routeUnit : P.Kˣ) :
    Program PublicScopeRouteInput P.K
      publicScopeRouteInputBitEncoding P.bitEncoding := by
  let Input := publicScopeRouteInputBitEncoding
  let N := listBitEncoding natBitEncoding
  let U := listBitEncoding unitBitEncoding
  let table := publicScopeFinitePermutationTableProgram
  let word := adjacentTableWordProgram.comp table
  let natural := adjacentWordAsNaturalListProgram.comp word
  let indices := (projectSecond natBitEncoding N).comp natural
  let markers := (mapFramedList
    (constant natBitEncoding unitBitEncoding ())).comp indices
  let base : Program _ _ Input P.bitEncoding :=
    constant Input P.bitEncoding (routeUnit : P.K)
  exact P.fieldPowerMarkersProgram.comp (base.fanout markers)

/-- The route scalar is the route unit to the length of the adjacent word. -/
@[simp] theorem publicScopeRouteScalarProgram_run
    {d : ℕ} (P : Presentation d) (routeUnit : P.Kˣ)
    (input : PublicScopeRouteInput) :
    (publicScopeRouteScalarProgram P routeUnit).run input =
      (routeUnit : P.K) ^
        (adjacentWordOfTable input.val.2
          (publicScopeRoutePerm input.val.1 (input.val.2 + 1)
            input.property)).length := by
  simp [publicScopeRouteScalarProgram]
  change (routeUnit : P.K) ^
      ((adjacentWordOfTable input.val.2
        (publicScopeRoutePerm input.val.1
          (input.val.2 + 1) input.property)).map Fin.val).length = _
  simp

/-- This source is the public route input itself. Validity is
proof-erased and contributes no extra certificate bytes. -/
noncomputable def publicScopeRouteItemProgram :
    Program PublicScopeRouteInput RawConstraint
      publicScopeRouteInputBitEncoding RawConstraint.bitEncoding :=
  (projectFirst RawConstraint.bitEncoding
    unaryNatBitEncoding).restrictInput
      (predicate := fun pair : RawConstraint × ℕ =>
        ∀ value ∈ pair.1.scope, value < pair.2 + 1)

/-- The route item program returns the item of the input. -/
@[simp] theorem publicScopeRouteItemProgram_run
    (input : PublicScopeRouteInput) :
    publicScopeRouteItemProgram.run input = input.val.1 := rfl

/-- Fixed-field scalar printed from only a public constraint and
its unary global cable width. It covers repeated scope IDs. -/
noncomputable def publicPlacedConstraintScalarProgram
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ) :
    Program PublicScopeRouteInput P.K
      publicScopeRouteInputBitEncoding P.bitEncoding :=
  P.multiplicationProgram.comp
    (((publicConstraintIdentificationScalarProgram P
      routeUnit curlUnit).comp publicScopeRouteItemProgram).fanout
        (publicScopeRouteScalarProgram P routeUnit))

/-- The placed constraint scalar program computes the scalar of a placed constraint. -/
@[simp] theorem publicPlacedConstraintScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ)
    (input : PublicScopeRouteInput) :
    (publicPlacedConstraintScalarProgram P
      routeUnit curlUnit).run input =
      (publicConstraintIdentificationScalarProgram P
        routeUnit curlUnit).run input.val.1 *
      (routeUnit : P.K) ^
        (adjacentWordOfTable input.val.2
          (publicScopeRoutePerm input.val.1
            (input.val.2 + 1) input.property)).length := by
  simp [publicPlacedConstraintScalarProgram]

end SymPlGH.Bridge
