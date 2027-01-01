module

public import SymPlGH.Hardness.Ordinary.CableLiftProof
public import SymPlGH.Hardness.Sorted.Writer.Main
public import SymPlGH.Hardness.Sorted.Writer.OpenPlaced
public import SymPlGH.Hardness.Sorted.HolantInterpolation
public import SymPlGH.Problem.CablePairCofacial
public import SymPlGH.Hardness.Ordinary.ResidualOCodeInstance

/-!
# The supported form of the moments from the crossed test on the outer code

See Section 37. Every separated chart of the selected pump has
the supported form of the moments (`momentFormTheorem_holds`). The crossed
test on the outer code (`o_code_test_statement`, Section 32) and the other
inputs of the cabled moments are theorems:

* the graph writer (`Writer.graphHolantWriter`, Lemma 21.5) and its open form
  for plane two-terminal graphs (`openGraphWriter`, from
  `Writer.realized_of_placedBinaryValue`);
* product interpolation on plane Holant codes
  (`HolantLadder.holantProductInterpolation`, Lemma 21.2);
* the plane statements for two roots: the compiled cable of width two keeps
  its roots cofacial (`SymPlGH.MixedRootedPair.pair_cable_cofacial`), and so
  does gluing a probe at two cofacial roots
  (`SymPlGH.MixedRootedPair.pair_glue_cofacial`);
* the lifted atoms of every cable (`cableLiftStatement_holds`).
-/

@[expose] public section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles

/-- **The open graph writer** (for Theorem 37.6):
the binary table of a plane two-terminal graph over binary labels, with its
terminals on the outer face, is realized over every palette holding the
labels and `eq3` on the left and the identity on the right. -/
theorem openGraphWriter : OpenGraphWriter :=
  fun cube emb palette Ms hM heq I _ hB =>
    Writer.realized_of_placedBinaryValue cube emb palette Ms hM heq I hB

/-- **(Theorem 37.6)** (`MomentFormTheorem`): every separated chart of the
selected pump has the supported form of the moments, given the crossed test
on the outer code of Section 32. -/
theorem momentFormTheorem (stmt : OCodeTestStatement) : MomentFormTheorem :=
  momentFormTheorem_of_lifts stmt (fun F _ _ cube => Writer.graphHolantWriter F cube)
    openGraphWriter HolantLadder.holantProductInterpolation
    SymPlGH.MixedRootedPair.pair_cable_cofacial SymPlGH.MixedRootedPair.pair_glue_cofacial

/-- **(Theorem 37.6)**: every separated chart of the selected pump has the
supported form of the moments. -/
theorem momentFormTheorem_holds : MomentFormTheorem :=
  momentFormTheorem_of_cableAtoms_printed (fun F _ _ cube => Writer.graphHolantWriter F cube)
    openGraphWriter HolantLadder.holantProductInterpolation
    (cableAtomStatement_of_lift SymPlGH.MixedRootedPair.pair_cable_cofacial
      SymPlGH.MixedRootedPair.pair_glue_cofacial cableLiftStatement_holds)

end SymPlGH.Hardness.Ordinary.Moments
