module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.BlockModulus

/-!
# The labelled claim of (Section 15)

See Section 15.

The labelled claim follows from the line bases of the factors with lines (`lineBasisStatement`)
and the block moduli (`blockModulusStatement`) by `LabelledProd.labelledStatement_of`.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

/-- **(for Lemma 15.21), the labelled groups and the block moduli.** -/
theorem labelledStatement : LabelledStatement :=
  LabelledProd.labelledStatement_of LabelledProd.lineBasisStatement
    LabelledProd.blockModulusStatement

end Structure

end SymPlGH.Evaluation.Odd.Overlap
