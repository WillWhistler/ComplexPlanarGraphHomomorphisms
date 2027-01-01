module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiCross

/-!
# The projection rule for the left support past the cable of the right support

Lemma 15.17, with `X` the right support letter, `T = V^v V` and `J` the projection
`Q_i` of the left support letter.

`SupportCable P Q_i`: the left support projection `Q_i` on `[V^v, V]` is a self-adjoint idempotent bimodule map, and the
cable `r = (1_{V^v} ⊗ p_V)(p_D ⊗ 1_V)` of the passages of the right support letter is natural for it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

/-- **The left support projection and the projection rule for the cable of the right support** (Section 15). -/
structure SupportCable {Qj : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}
    (P : SupportPassages (laws := laws) hW Qj) (Qi : (R.adjoinWire W).OMap [wireDual, wire] [wireDual, wire]) :
    Prop where
  bimod : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) Qi
  idem : ocomp (adjoinWire_laws laws hW) Qi Qi = Qi
  adj : oadj (adjoinWire_laws laws hW) Qi = Qi
  /-- The cable of the passages of the right support letter is natural for `Q_i`. -/
  natural : ocomp (adjoinWire_laws laws hW) (u := [wire, wireDual, wireDual, wire])
      (v := [wire, wireDual, wireDual, wire]) (w := [wireDual, wire, wire, wireDual])
      (wireCable (laws := laws) hW P.pV P.pD)
      (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire, wireDual]) Qi) =
    ocomp (adjoinWire_laws laws hW) (u := [wire, wireDual, wireDual, wire]) (v := [wireDual, wire, wire, wireDual])
      (w := [wireDual, wire, wire, wireDual])
      (otensor (adjoinWire_laws laws hW) Qi (oid (adjoinWire_laws laws hW) [wire, wireDual]))
      (wireCable (laws := laws) hW P.pV P.pD)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
