module

public import SymPlGH.Problem.ComponentNonemptyProgram
public import SymPlGH.Problem.SupportBlockConnectedReduction
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Support-block GH reduction on arbitrary plane multigraphs

The connected support-block orbit pin is applied to each connected
component. Exact multiplication recovers the value on the original
graph, including the empty graph and isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev SupportBlockAllReduction.ValueBits {q : ℕ} (P : Presentation q) :=
  SymPlGH.Bridge.valueBitEncoding
    P.field.toValueCodecPresentation
open SupportBlockAllReduction

/-- The connected-component factorization as a costed query reduction.
Each component carries a proof-erased connectedness and positivity
certificate, so it can be passed to rooted colour restriction. -/
def componentNonemptyStructuredFiniteQuery {q : ℕ}
    (P : Presentation q) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      connectedNonemptyPublicBits (ValueBits P) (ValueBits P)
      (value P)
      (fun input : ConnectedNonemptyPlaneGraphInput =>
        value P input.val.val) where
  queries := componentNonemptyPublicInputs
  recover := fun _ answers => answers.prod
  correct input := by
    rw [value_eq_componentPublicProduct P input]
    have h := componentNonemptyPublicInputs_val input
    have hmap := congrArg (List.map (value P)) h
    have hprod := congrArg List.prod hmap
    change ((componentNonemptyPublicInputs input).map
      (fun code => value P code.val.val)).prod =
      ((componentPublicInputs input).map
        (fun code => value P code.val)).prod
    simpa only [List.map_map, Function.comp_def] using hprod
  queryProgram := componentNonemptyPublicInputsProgram
  recoveryProgram :=
    (SymPlGH.Bridge.bitizedFieldListProductProgram
      P.field.toValueCodecPresentation).comp
      (projectSecond publicInputBits.toFinEncoding
        (SymPlGH.listBitEncoding (ValueBits P)))
  queryProgram_run _ := rfl
  recoveryProgram_run input := by
    change (SymPlGH.Bridge.bitizedFieldListProductProgram
      P.field.toValueCodecPresentation).run input.2 = input.2.prod
    exact SymPlGH.Bridge.bitizedFieldListProductProgram_run
      P.field.toValueCodecPresentation input.2

/-- Every support block has a costed, nonadaptive reduction to the
whole matrix on all public planar GH inputs. -/
def supportBlockAllFiniteQuery {q : ℕ} (P : Presentation q)
    (c : (PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric).ConnectedComponent) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding (ValueBits P) (ValueBits P)
      (value (P.restrictToFinset (supportBlockFinset P c)))
      (value P) := by
  exact (supportBlockConnectedFiniteQuery P c).comp
    (componentNonemptyStructuredFiniteQuery
      (P.restrictToFinset (supportBlockFinset P c)))

end SymPlGH.GHStatement
