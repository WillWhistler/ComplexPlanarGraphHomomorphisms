module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTables

/-!
# The probe row of an island

Lemma 12.7. For the child `t` of an island completion and the
physical carrier `A`, the probe map `u = (ev_A ⊗ I)(I ⊗ r)(I ⊗ t ⊗ I) : A^v E A → L_f` is the value of an
expression with the rails as its first and last input letters. Read at the unit it is a right-linear map
(`probeMap`). Its column at the outer right block `c` is its composite with the central projection of the
block through the passage of its input word (`probeColumn`). The doubled column `u_c^* u_c` (`probeGram`)
is the coherent object whose lines the probe step (Lemma 12.7) reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- The central projection `z_c` of the block `c`. -/
def blockUnit (c : Fin M.blocks) : R.Reg → L.K := ∑ j, M.unit c j j

end MoritaLines

end SymPlGH.Evaluation.Odd.Record
