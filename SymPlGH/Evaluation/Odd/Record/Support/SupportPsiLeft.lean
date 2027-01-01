module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiMul

/-!
# The map ψ of the left support

Lemma 15.17 (the neutral left action of `T_i`; `l r^(-1)` is a right action of the
lifted opposite).

The left support acts on the factor `V^v` of the wire word `V^v V` by the transpose (`wireLeftAct` is an
anti-homomorphism for the product of `[V, V^v]`). In the plane the opposite of the letter algebra `[V, V^v]` is the
letter algebra `[V^v, V]` of `V^v` (its mate), with the product `1_{V^v} ⊗ cap_{V^v} ⊗ 1_V`. So the left support
letter is `T_i = [V^v, V]`, and at a fused datum

`ψ_i = (i_b^* ⊗ i_{b^v}^*) B`, `B = 1_{V^v} ⊗ cup_V ⊗ 1_V`

places a state of `[V^v, V]` around the cup of `V`. It carries the unit (the cup of `V^v`) to the unit of `[b, b^v]`
(`psiL_unit`, the nested cup of `V^v V` and the fused coordinates of the cup) and is multiplicative (`psiL_mul`): the
product of `[b, b^v]` is the nested cap of `V^v V` in the middle (`FusedCoordsAt.physMul_isoW`); its inner cap of
`V^v` meets the two states directly, and its outer cap of `V` joins the two cups of `V` into one by the snake identity
(`wireB_mul`). No passage enters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

section Wire

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- The cup of `V` placed in the middle of `V^v V`: `B = 1_{V^v} ⊗ cup_V ⊗ 1_V`. -/
def wireB : (R.adjoinWire W).OMap [wireDual, wire] [wireDual, wire, wireDual, wire] :=
  otensor (adjoinWire_laws laws hW)
    (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual])
      (ocup (adjoinWire_laws laws hW) wire))
    (oid (adjoinWire_laws laws hW) [wire])

/-- `B` is a bimodule map. -/
theorem obimod_wireB : (R.adjoinWire W).OBimod xl (wireB (laws := laws) hW) :=
  obimod_otensor (obimod_otensor (obimod_oid _ _) (obimod_ocup _ _)) (obimod_oid _ _)

/-- `B` applied to the cup of `V^v` is the nested cup of `V^v V`. -/
theorem wireB_cup :
    ocomp xl (u := []) (v := [D, V]) (w := [D, V, D, V]) (wireB (laws := laws) hW) (ocup xl D) =
      (cupWord xl [D, V] : (R.adjoinWire W).OMap [] [D, V, D, V]) :=
  (ocast_rfl _).symm.trans ((FusedCoords.cupWord_pair (laws := laws) (W := W) (hW := hW)).trans (ocast_rfl _))

end Wire

end RecordDatum

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

section Left

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- **The map ψ of the left support** (Lemma 15.17): `[V^v, V] → [b, b^v]`, a state of the letter algebra of `V^v`
placed around the cup of `V`, then carried to `[b, b^v]` by the adjoints of the identifications. -/
def psiL : (R.adjoinWire W).OMap [wireDual, wire] ([wemb b] ++ [wemb (R.dual b)]) :=
  ocomp (adjoinWire_laws laws hW) (u := [wireDual, wire]) (v := [wireDual, wire, wireDual, wire])
    (w := [wemb b, wemb (R.dual b)])
    (otensor (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) F.isoW)
      (oadj (adjoinWire_laws laws hW) (F.isoWD)))
    (wireB (laws := laws) hW)

/-- `ψ_i` is a bimodule map. -/
theorem obimod_psiL : (R.adjoinWire W).OBimod xl F.psiL :=
  obimod_ocomp (obimod_otensor (obimod_oadj _ F.isoW_bimod) (obimod_oadj _ (F.isoWD_bimod)))
    (obimod_wireB hW)

/-- **The unit law of ψ_i**: `ψ_i` carries the unit of the letter algebra of `V^v` (the cup of `V^v`) to the unit
of the letter algebra of `b` (the cup of `b`). -/
theorem psiL_unit :
    ocomp xl (u := []) (v := [D, V]) (w := [wemb b, wemb (R.dual b)]) F.psiL (ocup xl D) =
      (ocup xl (wemb b) : (R.adjoinWire W).OMap [] [wemb b, wemb (R.dual b)]) := by
  refine (ocomp_assoc (u := []) (v := [D, V]) (w := [D, V, D, V]) (x := [wemb b, wemb (R.dual b)]) xl _ _ _).symm.trans ?_
  refine (congrArg (ocomp xl (u := []) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
    (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))) (wireB_cup (laws := laws) hW)).trans ?_
  exact ((congrArg (ocomp xl (u := []) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
    (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))) (ocast_rfl _).symm).trans
    F.ocup_eq.symm).trans (ocast_rfl _)

end Left

end FusedCoordsAt

end SymPlGH.Evaluation.Odd.Record
