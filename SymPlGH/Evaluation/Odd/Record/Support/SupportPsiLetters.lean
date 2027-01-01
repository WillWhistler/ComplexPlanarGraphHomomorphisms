module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiCross
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLeft

/-!
# The laws of the maps ψ on the letter algebras of pieces

See Section 15.

The letter algebra of a piece `a` with base letter `x` is `[x, x^v]` with the product compressed by the projection
`Q_a` of the piece, `Q_a μ_x (Q_a ⊗ Q_a)`. When the right support piece has base `V` and projection `Q_j`, the piece
of the fused letter `b` has base `b` and projection `P_b`, and the map `Ψ` of the piece is `ψ_j` compressed by these
projections, `Ψ` is multiplicative between the compressed products (`psiR_letterMul`). The left support map cut by
the projection `Q_i` of the left support piece, `Ψ = ψ_i Q_i` with `P_b Ψ Q_i = Ψ`, is multiplicative when the range of
`Q_i` is closed under the product (`psiL_mul_compressed`, `psiL_letterMul`; `FusedCoords.compressed_left` gives
`P_b Ψ = Ψ`). The letters are carried by
equalities `x = V`, `y = b` and the maps by `HEq`, so that the statement applies to the words `[base a, (base a)^v]`
of the pieces of a verification component at the datum with the wire adjoined.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace FusedCoords

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- The product `1_x ⊗ cap_x ⊗ 1_{x^v}` of the letter algebra `[x, x^v]`, compressed by a projection `Q`. -/
abbrev cMul (x : Fin (R.letters + 2)) (Q : (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x]
    [x, (R.adjoinWire W).dual x]) :
    (R.adjoinWire W).OMap [x, (R.adjoinWire W).dual x, x, (R.adjoinWire W).dual x] [x, (R.adjoinWire W).dual x] :=
  ocomp xl Q (ocomp xl (otensor xl (oid xl [x]) (otensor xl (ocap xl x) (oid xl [(R.adjoinWire W).dual x])))
    (otensor xl Q Q))

end FusedCoords

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

local notation "Tb" => [wemb b, wemb (R.dual b)]
local notation "T4" => [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]
local notation "ℓ₂" => ([wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₄" => ([wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))

end FusedCoordsAt

end SymPlGH.Evaluation.Odd.Record
