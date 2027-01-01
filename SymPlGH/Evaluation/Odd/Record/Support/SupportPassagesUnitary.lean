module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPassages

/-!
# The passages of a support letter algebra are unitary on the range of its projection

Lemma 15.16 (the passage is an actual opened map, unitary as a cable of the unitary `R`; the passages are
unitary), Lemma 15.17.

The passages `pV : H V → V H` and `pD : H V^v → V^v H` of the range `Q H` of a support letter algebra are the
restrictions of unitary passages to the range of `Q`. So they are partial isometries from `Q H ⊗ X` onto
`X ⊗ Q H` (`SupportPassagesUnitary`): `p^† p = Q ⊗ 1_X` and `p p^† = 1_X ⊗ Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

/-- **The passages of the range of `Q` are partial isometries onto the range of `Q`**: `p^† p = Q ⊗ 1` and
`p p^† = 1 ⊗ Q` for the passages past `V^v` and `V`. -/
structure SupportPassagesUnitary {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}
    (P : SupportPassages (laws := laws) hW Q) : Prop where
  iso_dual : ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) P.pD) P.pD =
    otensor (adjoinWire_laws laws hW) Q (oid (adjoinWire_laws laws hW) [wireDual])
  coiso_dual : ocomp (adjoinWire_laws laws hW) P.pD (oadj (adjoinWire_laws laws hW) P.pD) =
    otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) Q
  iso_wire : ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) P.pV) P.pV =
    otensor (adjoinWire_laws laws hW) Q (oid (adjoinWire_laws laws hW) [wire])
  coiso_wire : ocomp (adjoinWire_laws laws hW) P.pV (oadj (adjoinWire_laws laws hW) P.pV) =
    otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) Q

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
