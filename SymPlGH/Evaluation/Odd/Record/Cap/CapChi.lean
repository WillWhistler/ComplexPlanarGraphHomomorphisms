module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapBlockFamily
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRuleData

/-!
# The cap order at the root restricted to the consistent labels of the cap part

Lemmas 13.27 and 15.23. The
states of the spine are gated, at every layer, by the label of the next comp node. That label is a free
coordinate, and a doubled diagram can only read it at a node whose value at the unit vanishes unless the label
is `1`. At consistent labels it is `1`: the cap layers are twisted by `1`, and the final identity carries `1`.
So the cap order is restricted to the tuples whose comp-node labels of the cap part are `1` (`chainOne`,
`chiB`), with the reduced operators, the cap tests and the kernels at the root read on legs and set to zero
elsewhere (`capRuleB`, a `CapRuleData`). The support witness of the block record of every compiled record
follows from the norms and kernels in one family, the test programs, a frame of `χ ∧ Σ_0`, and the support after
the last arc (`supportWitness_blockRecord_of_capRuleB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The comp-node labels of a chain of layers are `1`. -/
def tailOne : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c → Prop
  | _, _, .comp _ rest, ℓ => ℓ.1 = 1 ∧ tailOne rest ℓ.2.2
  | _, _, _, _ => True

/-- **The comp-node labels of the cap part are `1`**: those of the chain after the first layer. -/
def chainOne : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c → Prop
  | _, _, .comp _ rest, ℓ => R.tailOne rest ℓ.2.2
  | _, _, _, _ => True

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

variable {R laws CL}

end RecordDatum

open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

end SymPlGH.Evaluation.Odd.Record
