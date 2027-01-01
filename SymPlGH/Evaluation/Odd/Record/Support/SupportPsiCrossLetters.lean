module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLetters
public import SymPlGH.Evaluation.Odd.Record.Support.SupportCable

/-!
# The middle crossing relation on the letter algebras of pieces

See Section 15.

With the right support piece over `V` (projection `Q_j`), the left support piece over `V^v` (projection `Q_i`), the
piece of `b` (projection `P_b`), the maps `Ψ_j`, `Ψ_i` of the pieces (`ψ_j`, `ψ_i` compressed) and `S` the cabled
passage of the right support letter through the left one, the compressed products satisfy
`μ_b (Ψ_j ⊗ Ψ_i) = μ_b (Ψ_i ⊗ Ψ_j) (Q_i ⊗ Q_j) S (Q_j ⊗ Q_i)` (`psi_letterCross`), with `Ψ_i = ψ_i Q_i` the left map
cut by the left support: the compressions are absorbed by `Ψ`, by the projection rule for `Q_i`
(`SupportCable.natural`) and by `proj_dual`, and the rest is `psi_cross`, the cut `Q_i` of `Ψ_i` crossing the cable by
the projection rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

end FusedCoordsAt

end SymPlGH.Evaluation.Odd.Record
