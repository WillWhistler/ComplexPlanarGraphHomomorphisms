module

public import SymPlGH.Evaluation.Odd.Fine.LiftNatMerged
public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor

/-!
# The merged inclusion of a code carries the left tensor rule of its word to the conjugate by the code (Lemma 15.17)

Lemma 15.17 (the code opened at a pair of slots; the step merge identifies the pair with
the slots of the regular word), Lemma 13.19 (a natural isometry of carriers intertwines the passages).

* `refPassConj_successive`: the map conjugated by a successive passage is conjugated by the second passage, then by
  the first;
* `refPassConj_intertwine`: an isometry intertwining the blocks of two unitary passages carries the conjugate by one to
  the conjugate by the other;
* `mergedIncl`, `mergedIncl_natural`: **the step merge of the pair after the inclusion of a code into the pair beside a
  word carries the map conjugated by the word to the map conjugated by the code**, for a left-linear map conjugated
  by the word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {K : Type} [Fintype K] [DecidableEq K] {Xc : Type} [Fintype Xc] [DecidableEq Xc]

section Conj

variable {Pa Pb H I : Type} [Fintype Pa] [DecidableEq Pa] [Fintype Pb] [DecidableEq Pb] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

end Conj

section Merge

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
variable {Pp Wu H : Type} [Fintype Pp] [DecidableEq Pp] [Fintype Wu] [DecidableEq Wu] [Fintype H] [DecidableEq H]

/-- **The merged inclusion of a code**: the inclusion of the code into the pair beside its word, the pair merged into
the old frame by the step merge, beside the lift. -/
def mergedIncl (st : Matrix (X × Pp) X ℂ) (Λ : Matrix (Pp × Wu) H ℂ) : Matrix (X × (Wu × Xc)) (X × (H × Xc)) ℂ :=
  Matrix.of fun r c => ∑ U : Pp, star (st (c.1, U) r.1) * Λ (U, r.2.1) c.2.1 * (1 : Matrix Xc Xc ℂ) r.2.2 c.2.2

end Merge

end SymPlGH.Evaluation.Odd.Fine
