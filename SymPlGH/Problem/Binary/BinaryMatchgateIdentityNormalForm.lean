module

public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity
public import SymPlGH.Problem.Binary.BinaryMatchgateMinorNormalForm

/-!
# Normal forms and GH exclusion from ordered identities

The symmetric matchgate identities imply the first-order recurrence,
the four displayed symmetric forms, and exclusion of the rank-two GH
witness under its active-moment and degree hypotheses.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Statement SymPlGH.Problem.Holographic

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

/-- A symmetric positive-arity identity table has one of the four
explicit CFGW matchgate forms. -/
theorem HasBinaryMatchgateIdentities.isFourForm
    (g : Statement.Signature K 2) (hn : 0 < g.arity)
    (hMGI : HasBinaryMatchgateIdentities g)
    (hsym : IsBinarySymmetric g) :
    IsBinaryMatchgateFourForm g :=
  (hMGI.has_first_order g hsym).isFourForm g hn

end SymPlGH.GHStatement
