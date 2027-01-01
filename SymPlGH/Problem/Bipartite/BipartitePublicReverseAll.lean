module

public import SymPlGH.Problem.ComponentPublicProgram
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Symmetric-block GH to bare two-sorted block queries

Every public plane multigraph is decomposed into its connected components.
The costed connected reduction tests each component for a bipartition,
emits two block queries on success, and emits none on failure. The
outer recovery multiplies the exact component values in the fixed field.
The empty graph has no component queries and recovers one.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev BipartitePublicReverseAll.ValueBits {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.field.toValueCodecPresentation
open BipartitePublicReverseAll

/-- Multiply the exact connected-component answers using the fixed
presentation's certified field-product machine. -/
def componentPublicRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :
    Program (PlaneGraphInput × List P.field.K) P.field.K
      (SymPlGH.prodBitEncoding
        publicInputBits.toFinEncoding
        (SymPlGH.listBitEncoding (ValueBits P)))
      (ValueBits P) :=
  (SymPlGH.Bridge.bitizedFieldListProductProgram
    P.field.toValueCodecPresentation).comp
    (projectSecond publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding (ValueBits P)))

/-- Running `componentPublicRecoveryProgram` on `input` returns `input.2.prod`. -/
@[simp] theorem componentPublicRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (input : PlaneGraphInput × List P.field.K) :
    (componentPublicRecoveryProgram P).run input =
      input.2.prod := by
  change (SymPlGH.Bridge.bitizedFieldListProductProgram
    P.field.toValueCodecPresentation).run input.2 = input.2.prod
  exact SymPlGH.Bridge.bitizedFieldListProductProgram_run
    P.field.toValueCodecPresentation input.2

/-- Every public symmetric-block GH input reduces to its connected
public components, with one query per component and exact product
recovery. The planarity proofs do not appear in the query words. -/
def componentPublicStructuredFiniteQuery
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      connectedPublicGraphBits (ValueBits P) (ValueBits P)
      (value P.symmetricBlockPresentation)
      (fun input : ConnectedPublicGraphInput =>
        value P.symmetricBlockPresentation input.val) where
  queries := componentPublicInputs
  recover := fun _ answers => answers.prod
  correct input := by
    exact (value_eq_componentPublicProduct
      P.symmetricBlockPresentation input).symm
  queryProgram := componentPublicInputsProgram
  recoveryProgram := componentPublicRecoveryProgram P
  queryProgram_run _ := rfl
  recoveryProgram_run input := by
    exact componentPublicRecoveryProgram_run P input

/-- Costed nonadaptive reduction from symmetric-block planar GH on
arbitrary plane multigraphs, including disconnected and empty inputs,
to the bare two-sorted block problem `T(B)`. -/
def publicBlockReverseFiniteQuery
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      SymPlGH.TwoSorted.publicInputBits
      (ValueBits P) (ValueBits P)
      (value P.symmetricBlockPresentation)
      (SymPlGH.TwoSorted.bareValue P) :=
  (connectedPublicBlockReverseFiniteQuery P).comp
    (componentPublicStructuredFiniteQuery P)

/-- The queries of the block reverse reduction are the connected block reverse queries of all
    components of the input, in order. -/
@[simp] theorem publicBlockReverseFiniteQuery_queries
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (input : PlaneGraphInput) :
    (publicBlockReverseFiniteQuery P).queries input =
      (componentPublicInputs input).flatMap
        (connectedPublicBlockReverseFiniteQuery P).queries := rfl

end
end SymPlGH.GHStatement
