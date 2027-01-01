module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportMateWire
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPassagesUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mate relation of the right support map in wire coordinates

Lemma 15.17 (the adjoint squares a dagger action; the neutral right action of `T_j`
turned to the left by the passage; the passage natural for the structure maps),
Lemma 15.16 (the passage is an actual opened map, unitary as a cable of the unitary `R`).

At a fused datum the map of the right support is `ψ_j = (i_b^† ⊗ i_{b^v}^†) A` with `A = (p ⊗ 1_V)(1_H ⊗ cup_{V^v})`,
where `H = [V, V^v]` is the support letter, compressed by its projection `Q`, and `p` is its passage past `V^v`. In
wire coordinates the mate relation of `ψ_j` is (`RecordDatum.wireA_mate`)

`(A^† ⊗ 1) (wireM2 wireM1)^† B cup_{V^v} = (Q ⊗ A) c_V`,

with `c_V = μ_V^† η_V` the copairing of the letter algebra of `V`.

Proof. On the left, the cap of `V^v` of `A^†` straightens against the inner cap of `V^v` (`wireA_adj_wireM1`, the
snake identity), and the adjoint cap of `V` against `B` is the copairing of `V` in the middle
(`wireM2_adj_wireB`, a computation with the cup of `V` alone): the left side is
`(p^† ⊗ 1)((1_{V^v} ⊗ c_V) ⊗ 1_V) cup_{V^v}`. What remains is the passage of the copairing of the range of `Q` past
`V^v` (`pD_mate`). Bending through the cup of `V^v`, `(Q ⊗ A) c_V = (Q ⊗ A)((Q ⊗ Q) c_V)` is the bend of
`(Q ⊗ p)((Q ⊗ Q) c_V ⊗ 1)` (`projA_state`), and `(Q ⊗ Q) c_V = X (Q η_V)` with `X = (Q ⊗ Q) μ_V^†`
(`copair_unit`, the closure of the range of `Q` under the product). The compressed unit passes: its bend is that of
`p^† (1 ⊗ η_V)` (`unit_bend`, from the unit flip of the passage, `SupportPassages.UnitFlip`). The coproduct passes:
`(Q ⊗ p)(X ⊗ 1) p^† = (p^† ⊗ 1)(1 ⊗ X)` (`pD_proj_mul_adj`), from `Q ⊗ p = (p^† ⊗ 1) P₂` for the cable
`P₂ = (p ⊗ 1)(1 ⊗ p)` (`proj_pD_eq`), the adjoint of the naturality of `p` for the product (`pD_mul_adj`) and
`P₂ P₂^† = 1 ⊗ Q ⊗ Q` (`pD_cable_coisom`), both from the unitarity of `p` on the range of `Q`. So both sides are the
bend of `(p^† ⊗ 1)(1 ⊗ (Q ⊗ Q) c_V) = (p^† ⊗ 1)(1 ⊗ c_V)` (`pD_adj_QQcopair`, from the invariance of the copairing
under `Q` and `p^† (1 ⊗ Q) = p^†`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- The cup of `V`, on the word `V V^v`. -/
def wireCupV : (R.adjoinWire W).OMap [] [V, D] := ocup xl V

/-- The product `1_V ⊗ cap_V ⊗ 1_{V^v}` of the letter algebra of `V`, on the word `V V^v V V^v`. -/
def wireMulV : (R.adjoinWire W).OMap [V, D, V, D] [V, D] := physMul xl V

/-- The wire cup is a bimodule map. -/
theorem obimod_wireCupV : (R.adjoinWire W).OBimod xl (wireCupV (laws := laws) hW) := obimod_ocup xl V

section Bend

variable {R' : RecordDatum L} (laws' : R'.Laws)

end Bend

section Passage

variable {hW} {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]} (P : SupportPassages (laws := laws) hW Q)

local notation "𝐩" => P.pD
local notation "𝐩d" => oadj (adjoinWire_laws laws hW) P.pD

local notation "𝐏₂" => ocomp (adjoinWire_laws laws hW) (u := [wire, wireDual, wire, wireDual, wireDual])
  (v := [wire, wireDual, wireDual, wire, wireDual]) (w := [wireDual, wire, wireDual, wire, wireDual])
  (otensor (adjoinWire_laws laws hW) (u := [wire, wireDual, wireDual]) (v := [wireDual, wire, wireDual])
    (u' := [wire, wireDual]) (v' := [wire, wireDual]) P.pD (oid (adjoinWire_laws laws hW) [wire, wireDual]))
  (otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual])
    (u' := [wire, wireDual, wireDual]) (v' := [wireDual, wire, wireDual]) (oid (adjoinWire_laws laws hW) [wire, wireDual])
    P.pD)
local notation "𝐏₂d" => ocomp (adjoinWire_laws laws hW) (u := [wireDual, wire, wireDual, wire, wireDual])
  (v := [wire, wireDual, wireDual, wire, wireDual]) (w := [wire, wireDual, wire, wireDual, wireDual])
  (otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual])
    (u' := [wireDual, wire, wireDual]) (v' := [wire, wireDual, wireDual]) (oid (adjoinWire_laws laws hW) [wire, wireDual])
    (oadj (adjoinWire_laws laws hW) P.pD))
  (otensor (adjoinWire_laws laws hW) (u := [wireDual, wire, wireDual]) (v := [wire, wireDual, wireDual])
    (u' := [wire, wireDual]) (v' := [wire, wireDual]) (oadj (adjoinWire_laws laws hW) P.pD)
    (oid (adjoinWire_laws laws hW) [wire, wireDual]))

local notation "𝐐𝐐" => otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual])
  (u' := [wire, wireDual]) (v' := [wire, wireDual]) Q Q
local notation "μV" => wireMulV (laws := laws) hW

local notation "ηV" => wireCupV (laws := laws) hW
local notation "cD" => wireCupD (laws := laws) hW
local notation "𝐀" => wireA (laws := laws) hW P.pD
local notation "𝐐η" => ocomp (adjoinWire_laws laws hW) (u := []) (v := [wire, wireDual]) (w := [wire, wireDual]) Q
  (wireCupV (laws := laws) hW)

/-- **The passage of the support letter past `V^v` carries its compressed unit** (the passage natural for the unit of
the range of `Q`): `p (Q cup_V ⊗ 1_{V^v}) = 1_{V^v} ⊗ Q cup_V`. -/
def SupportPassages.UnitFlip : Prop :=
  ocomp xl (u := [D]) (v := [V, D, D]) (w := [D, V, D]) 𝐩
      (otensor xl (u := []) (v := [V, D]) (u' := [D]) (v' := [D]) 𝐐η (oid xl [D])) =
    otensor xl (u := [D]) (v := [D]) (u' := []) (v' := [V, D]) (oid xl [D]) 𝐐η

local notation "𝐜" => ocomp (adjoinWire_laws laws hW) (u := []) (v := [wire, wireDual])
  (w := [wire, wireDual, wire, wireDual]) (oadj (adjoinWire_laws laws hW) (wireMulV (laws := laws) hW))
  (wireCupV (laws := laws) hW)
local notation "𝐗" => ocomp (adjoinWire_laws laws hW) (u := [wire, wireDual])
  (v := [wire, wireDual, wire, wireDual]) (w := [wire, wireDual, wire, wireDual])
  (otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual]) (u' := [wire, wireDual])
    (v' := [wire, wireDual]) Q Q) (oadj (adjoinWire_laws laws hW) (wireMulV (laws := laws) hW))
local notation "𝐩d₁" => otensor (adjoinWire_laws laws hW) (u := [wireDual, wire, wireDual])
  (v := [wire, wireDual, wireDual]) (u' := [wire, wireDual]) (v' := [wire, wireDual])
  (oadj (adjoinWire_laws laws hW) P.pD) (oid (adjoinWire_laws laws hW) [wire, wireDual])
local notation "𝐐𝐩" => otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual])
  (u' := [wire, wireDual, wireDual]) (v' := [wireDual, wire, wireDual]) Q P.pD
local notation "𝐐₁" => otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual])
  (u' := [wire, wireDual]) (v' := [wire, wireDual]) Q (oid (adjoinWire_laws laws hW) [wire, wireDual])

end Passage

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
