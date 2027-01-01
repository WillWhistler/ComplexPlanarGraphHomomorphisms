module

public import SymPlGH.Problem.Binary.BinaryClassifiedForms

/-!
# Explicit symmetric matchgate normal forms

Cai–Fu–Guo–Williams Proposition 2.10 lists two paired tensor-power
forms and scalar multiples of ExactOne and AllButOne. The predicate
below records exactly those four displayed forms. A fixed binary port
change takes each into a two-power or coordinate-marked image, so the
rank-two GH witness excludes it at the usual moment degree.

The proposition identifying arbitrary symmetric matchgate signatures
with this list is a separate literature result; this file states no
implication from a bordered-Pfaffian chart to the list.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Statement
open SymPlGH.Problem.Holographic
variable {K : Type} [Field K]

/-- The four explicit forms in CFGW Proposition 2.10, with a scalar
included in each case. This is a normal-form predicate, not a definition
of matchgate realizability. -/
def IsBinaryMatchgateFourForm (g : Statement.Signature K 2) : Prop :=
  (∃ p q scale sign : K, (sign = 1 ∨ sign = -1) ∧
    g.table = (binaryPairedPowerSignature p q scale sign g.arity).table) ∨
  (∃ scale : K, g.table = fun x =>
    scale * (binaryExactOneSignature g.arity).table x) ∨
  (∃ scale : K, g.table = fun x =>
    scale * (binaryAllButOneSignature g.arity).table x)

end SymPlGH.GHStatement
