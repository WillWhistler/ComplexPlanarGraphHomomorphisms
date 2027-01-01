module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum

/-!
# The passages of a support letter algebra past the wire letters

Lemma 15.17 (for every lift `X`, with the central controls and the structural ranges
built on it, and every actual `R`-bimodule projection `J` on `F_R(T)`, `T` a physical word or a realised neutral
object, the passage of `X` satisfies `r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T`), Lemma 15.24, Lemma 15.16.

The letter algebra `H = [V, V^v]` of a support letter, compressed by its projection `Q` (the cut lifted block
projection), passes the wire letters `V` and `V^v` (`SupportPassages Q`): `pV : H V → V H` and `pD : H V^v → V^v H`,
with `p (Q ⊗ 1) = p` and `(1 ⊗ Q) p = p` (the passages are those of the range of `Q`); the cup and
cap laws below are stated on the range of `Q`. Its
laws are Lemma 15.17 for `T` the two-letter words of the wire and `J` their cups and caps, where the passage `r_T`
through a word is the cable of the passages through its letters and the passage through the empty word is the identity:
* `cup_dual`: `(1 ⊗ pV)(pD ⊗ 1)(1_H ⊗ cup_{V^v}) = cup_{V^v} ⊗ 1_H` (`T = V^v V`, `J` the cup of `V^v`);
* `cup_wire`: `(1 ⊗ pD)(pV ⊗ 1)(1_H ⊗ cup_V) = cup_V ⊗ 1_H` (`T = V V^v`, `J` the cup of `V`);
* `cap_wire`: `1_H ⊗ cap_V = (cap_V ⊗ 1_H)(1 ⊗ pV)(pD ⊗ 1)` (`T = V^v V`, `J` the cap of `V`);
* `cap_dual`: `1_H ⊗ cap_{V^v} = (cap_{V^v} ⊗ 1_H)(1 ⊗ pD)(pV ⊗ 1)` (`T = V V^v`, `J` the cap of `V^v`);
* `mul_wire`, `mul_dual`: the passages are natural for the product of the range `Q H` (Lemma 15.17 for the structure
  map, as `pass_natural` with `f` the letter product), `p (μ (Q ⊗ Q) ⊗ 1) = (1 ⊗ μ)(p ⊗ 1)(1 ⊗ p)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

/-- The product of the support letter algebra `[V, V^v]`: the cap of `V` in the middle. -/
def supportMul : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire, wireDual]) [wire, wireDual] :=
  otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire])
    (otensor (adjoinWire_laws laws hW) (ocap (adjoinWire_laws laws hW) wire)
      (oid (adjoinWire_laws laws hW) [wireDual]))

/-- **The passages of a support letter algebra past the wire letters, with the laws of Lemma 15.17.** -/
structure SupportPassages (Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]) where
  /-- The passage past `V`. -/
  pV : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire]) ([wire] ++ [wire, wireDual])
  /-- The passage past `V^v`. -/
  pD : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])
  bimod_wire : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) pV
  bimod_dual : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) pD
  /-- The passages are compressed by the support projection on their letter-algebra input. -/
  proj_wire : ocomp (adjoinWire_laws laws hW) pV
    (otensor (adjoinWire_laws laws hW) Q (oid (adjoinWire_laws laws hW) [wire])) = pV
  proj_dual : ocomp (adjoinWire_laws laws hW) pD
    (otensor (adjoinWire_laws laws hW) Q (oid (adjoinWire_laws laws hW) [wireDual])) = pD
  /-- The passages land in the range of the support projection. -/
  proj_out_wire : ocomp (adjoinWire_laws laws hW)
    (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) Q) pV = pV
  proj_out_dual : ocomp (adjoinWire_laws laws hW)
    (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) Q) pD = pD
  /-- The cup of `V^v` passes. -/
  cup_dual :
    ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) pV :
          (R.adjoinWire W).OMap ([wireDual] ++ ([wire, wireDual] ++ [wire]))
            ([wireDual] ++ ([wire] ++ [wire, wireDual])))
      (ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) pD (oid (adjoinWire_laws laws hW) [wire]) :
          (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire])
            (([wireDual] ++ [wire, wireDual]) ++ [wire]))
        (otensor (adjoinWire_laws laws hW) Q
          (ocup (adjoinWire_laws laws hW) wireDual) :
          (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wireDual, wire]))) =
      (otensor (adjoinWire_laws laws hW) (ocup (adjoinWire_laws laws hW) wireDual) Q :
        (R.adjoinWire W).OMap [wire, wireDual] ([wireDual, wire] ++ [wire, wireDual]))
  /-- The cup of `V` passes. -/
  cup_wire :
    ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) pD :
          (R.adjoinWire W).OMap ([wire] ++ ([wire, wireDual] ++ [wireDual]))
            ([wire] ++ ([wireDual] ++ [wire, wireDual])))
      (ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) pV (oid (adjoinWire_laws laws hW) [wireDual]) :
          (R.adjoinWire W).OMap (([wire, wireDual] ++ [wire]) ++ [wireDual])
            (([wire] ++ [wire, wireDual]) ++ [wireDual]))
        (otensor (adjoinWire_laws laws hW) Q
          (ocup (adjoinWire_laws laws hW) wire) :
          (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wire, wireDual]))) =
      (otensor (adjoinWire_laws laws hW) (ocup (adjoinWire_laws laws hW) wire) Q :
        (R.adjoinWire W).OMap [wire, wireDual] ([wire, wireDual] ++ [wire, wireDual]))
  /-- The cap of `V` passes. -/
  cap_wire :
    (otensor (adjoinWire_laws laws hW) Q
        (ocap (adjoinWire_laws laws hW) wire) :
        (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual, wire]) [wire, wireDual]) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (ocap (adjoinWire_laws laws hW) wire) Q :
          (R.adjoinWire W).OMap ([wireDual, wire] ++ [wire, wireDual]) [wire, wireDual])
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) pV :
            (R.adjoinWire W).OMap ([wireDual] ++ ([wire, wireDual] ++ [wire]))
              ([wireDual] ++ ([wire] ++ [wire, wireDual])))
          (otensor (adjoinWire_laws laws hW) pD (oid (adjoinWire_laws laws hW) [wire]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire])
              (([wireDual] ++ [wire, wireDual]) ++ [wire])))
  /-- The cap of `V^v` passes. -/
  cap_dual :
    (otensor (adjoinWire_laws laws hW) Q
        (ocap (adjoinWire_laws laws hW) wireDual) :
        (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire, wireDual]) [wire, wireDual]) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (ocap (adjoinWire_laws laws hW) wireDual) Q :
          (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire, wireDual]) [wire, wireDual])
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) pD :
            (R.adjoinWire W).OMap ([wire] ++ ([wire, wireDual] ++ [wireDual]))
              ([wire] ++ ([wireDual] ++ [wire, wireDual])))
          (otensor (adjoinWire_laws laws hW) pV (oid (adjoinWire_laws laws hW) [wireDual]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wire]) ++ [wireDual])
              (([wire] ++ [wire, wireDual]) ++ [wireDual])))
  /-- The passage past `V^v` is natural for the product of the range of `Q`. -/
  mul_dual :
    ocomp (adjoinWire_laws laws hW) pD
        (otensor (adjoinWire_laws laws hW)
          (ocomp (adjoinWire_laws laws hW) (supportMul (laws := laws) hW) (otensor (adjoinWire_laws laws hW) Q Q))
          (oid (adjoinWire_laws laws hW) [wireDual])) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) (supportMul (laws := laws) hW))
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW) pD (oid (adjoinWire_laws laws hW) [wire, wireDual]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire, wireDual])
              (([wireDual] ++ [wire, wireDual]) ++ [wire, wireDual]))
          (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire, wireDual]) pD :
            (R.adjoinWire W).OMap ([wire, wireDual] ++ ([wire, wireDual] ++ [wireDual]))
              ([wire, wireDual] ++ ([wireDual] ++ [wire, wireDual]))))
  /-- The passage past `V` is natural for the product of the range of `Q`. -/
  mul_wire :
    ocomp (adjoinWire_laws laws hW) pV
        (otensor (adjoinWire_laws laws hW)
          (ocomp (adjoinWire_laws laws hW) (supportMul (laws := laws) hW) (otensor (adjoinWire_laws laws hW) Q Q))
          (oid (adjoinWire_laws laws hW) [wire])) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire]) (supportMul (laws := laws) hW))
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW) pV (oid (adjoinWire_laws laws hW) [wire, wireDual]) :
            (R.adjoinWire W).OMap (([wire, wireDual] ++ [wire]) ++ [wire, wireDual])
              (([wire] ++ [wire, wireDual]) ++ [wire, wireDual]))
          (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire, wireDual]) pV :
            (R.adjoinWire W).OMap ([wire, wireDual] ++ ([wire, wireDual] ++ [wire]))
              ([wire, wireDual] ++ ([wire] ++ [wire, wireDual]))))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
