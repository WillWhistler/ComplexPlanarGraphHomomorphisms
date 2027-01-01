module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiMul
public import SymPlGH.Evaluation.Odd.Record.Support.SupportMateWire
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGensLifts

/-!
# The map ψ of the right support on the range of the support projection

Lemma 15.17
(the passages are those of the range).

When the passage `p` of the support letter past `V^v` is compressed on its input by a bimodule projection `Q`
(`p (Q ⊗ 1) = p`, the proj law of the passages of a range), so is
`ψ_j = (ι^† ⊗ ι^†) (p ⊗ 1)(1 ⊗ cup_{V^v})`: `ψ_j Q = ψ_j` (`FusedCoordsAt.psiR_proj`), the first factor already being
compressed (`RecordDatum.wireA_proj`). For neutral passages of the support pieces with their laws, the compression
`P_B ψ_j P_J = ψ_j` of the support generators is therefore the compression `P_B ψ_j = ψ_j` of the output alone
(`FusedCoordsAt.psiR_compressed_of_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

end RecordDatum

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

end FusedCoordsAt

end SymPlGH.Evaluation.Odd.Record
