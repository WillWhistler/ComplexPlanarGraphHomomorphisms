module

public import SymPlGH.Problem.SupportBlockRootValue
public import SymPlGH.Problem.Rooted.RootedSelectedFiniteQuery

/-!
# Costed support-block reduction on connected hosts

The fixed selected-colour orbit pin queries only ordinary public GH
instances. Its exact recovery equals the value of the corresponding
support-block presentation on each connected nonempty host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Reduction.Exact

/-- A physical finite-query reduction from one connected support block
to the original planar GH problem. The input word is unchanged; the
rooted attachments and fixed-field recovery are paid by the
selected-colour program. -/
def supportBlockConnectedFiniteQuery
    {q : ℕ} (P : Presentation q)
    (c : (PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric).ConnectedComponent) :
    StructuredFiniteQuery
      connectedNonemptyPublicBits
      publicInputBits.toFinEncoding
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (fun input : ConnectedNonemptyPlaneGraphInput =>
        value (P.restrictToFinset (supportBlockFinset P c))
          input.val.val)
      (value P) := by
  let R := selectedRootedFiniteQuery P (supportBlockFinset P c)
  exact {
    toFiniteQuery := {
      queries := R.queries
      recover := R.recover
      correct := by
        intro input
        exact (R.correct input).trans
          (supportBlock_value_eq_selectedRooted P c input).symm
    }
    queryProgram := R.queryProgram
    recoveryProgram := R.recoveryProgram
    queryProgram_run := R.queryProgram_run
    recoveryProgram_run := R.recoveryProgram_run
  }

end SymPlGH.GHStatement
