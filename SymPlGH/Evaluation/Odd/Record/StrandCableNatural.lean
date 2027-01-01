module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts

/-!
# Naturality of a cable of two strands for an opened bimodule map (Section 15)

Lemma 15.17 (the passage of a word is the cable of the passages of its parts),
Lemma 15.17 (the projection rule for the vacua is the rule for the lifts).

An opened map `F : h u → u h'` of a host through a word is natural for an opened map `J` of the word when
`F (1_h ⊗ J) = (J ⊗ 1_h') F` (`RecordDatum.CableNat`). Naturality survives a map of the host before the cable,
right-linear and left-linear (`RecordDatum.cableNat_ocomp_otensor`), and the cable of two strands `a`, `b` through `u`,
the strand `b` passing first beside the host map `P_a` of `a` and then the strand `a` beside the host map `P_b` of `b`,
is natural as soon as the passages of the two strands are, for right-linear `P_a` and passage of `a`
(`RecordDatum.cableNat_strands`). The maps beside a word are moved past the bimodule map on the other factor by the
interchange law, which needs the factor on the input side to be right-linear and the other factor to commute with
left multiplication.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Naturality of a cable for an opened map of the word**: `F (1_h ⊗ J) = (J ⊗ 1_h') F`. -/
def CableNat {h h' u : List (Fin R.letters)} (F : R.OMap (h ++ u) (u ++ h')) (J : R.OMap u u) : Prop :=
  ocomp laws F (otensor laws (oid laws h) J) = ocomp laws (otensor laws J (oid laws h')) F

variable {laws}

/-- **A map of the host beside the word and the bimodule map beside the host are their tensor product.** -/
theorem ocomp_otensor_oid_left {h₀ h u : List (Fin R.letters)} {E : R.OMap h₀ h} {J : R.OMap u u}
    (hJ : R.OBimod laws J) :
    ocomp laws (otensor laws E (oid laws u)) (otensor laws (oid laws h₀) J) = otensor laws E J := by
  rw [otensor_ocomp laws E (oid laws u) (oid laws h₀) J (olin_oid h₀) (leftComm_oid laws u),
    ocomp_oid_right, ocomp_oid_left laws J hJ.1]

/-- **The bimodule map beside the host after a right-linear map of the host beside the word is their tensor
product.** -/
theorem ocomp_oid_otensor_left {h₀ h u : List (Fin R.letters)} {E : R.OMap h₀ h} {J : R.OMap u u}
    (hJ : R.OBimod laws J) (hE : R.OLin laws E) (hEl : R.LeftLinear E) :
    ocomp laws (otensor laws (oid laws h) J) (otensor laws E (oid laws u)) = otensor laws E J := by
  rw [otensor_ocomp laws (oid laws h) J E (oid laws u) hE hJ.2.1, ocomp_oid_right, ocomp_oid_left laws E hEl]

/-- **Naturality survives a right-linear map of the host before the cable.** -/
theorem cableNat_ocomp_otensor {h₀ h h' u : List (Fin R.letters)} {F : R.OMap (h ++ u) (u ++ h')}
    {E : R.OMap h₀ h} {J : R.OMap u u} (hJ : R.OBimod laws J) (hE : R.OLin laws E) (hEl : R.LeftLinear E)
    (hF : CableNat laws F J) : CableNat laws (ocomp laws F (otensor laws E (oid laws u))) J := by
  unfold CableNat at hF ⊢
  rw [← ocomp_assoc, ocomp_otensor_oid_left hJ, ← ocomp_oid_otensor_left hJ hE hEl, ocomp_assoc, hF,
    ocomp_assoc]

/-- The identity of a juxtaposition beside a map, regrouped. -/
theorem otensor_oid_append_regroup {a b u v : List (Fin R.letters)} (J : R.OMap u v) :
    otensor laws (oid laws (a ++ b)) J =
      ocast R (List.append_assoc a b u).symm (List.append_assoc a b v).symm
        (otensor laws (oid laws a) (otensor laws (oid laws b) J)) := by
  rw [← otensor_oid_oid laws a b, otensor_assoc]

/-- A map beside the identity of a juxtaposition, regrouped. -/
theorem otensor_append_oid_regroup {a b u v : List (Fin R.letters)} (J : R.OMap u v) :
    otensor laws J (oid laws (a ++ b)) =
      ocast R (List.append_assoc u a b) (List.append_assoc v a b)
        (otensor laws (otensor laws J (oid laws a)) (oid laws b)) := by
  rw [← otensor_oid_oid laws a b, otensor_assoc, ocast_ocast]
  rfl

variable (laws) in
/-- **The cable of two strands** of a host `a b` through a word `u`: the strand `b` passes first beside the host map
`P_a` of `a`, then the strand `a` beside the host map `P_b` of `b`, regrouped. -/
def strandCable {a b u : List (Fin R.letters)} (Pa : R.OMap a a) (La : R.OMap (a ++ u) (u ++ a))
    (Pb : R.OMap b b) (Lb : R.OMap (b ++ u) (u ++ b)) : R.OMap ((a ++ b) ++ u) (u ++ (a ++ b)) :=
  ocast R (List.append_assoc a b u).symm (List.append_assoc u a b)
    (ocomp laws (ocast R (List.append_assoc a u b) rfl (otensor laws La Pb)) (otensor laws Pa Lb))

/-- **The cable of two strands is natural for a bimodule map of the word when the passages of the strands are**
(Section 15): for a right-linear host map `P_a` and a right-linear passage of `a`, left-linear `P_a`,
`P_b` and passage of `b` commuting with left multiplication, and `P_b` commuting with left multiplication. -/
theorem cableNat_strands {a b u : List (Fin R.letters)} {Pa : R.OMap a a} {La : R.OMap (a ++ u) (u ++ a)}
    {Pb : R.OMap b b} {Lb : R.OMap (b ++ u) (u ++ b)} {J : R.OMap u u} (hJ : R.OBimod laws J)
    (hPa : R.OLin laws Pa) (hPal : R.LeftLinear Pa) (hLa : R.OLin laws La) (hPbl : R.LeftLinear Pb)
    (hPbc : R.LeftComm laws Pb) (hLbc : R.LeftComm laws Lb) (na : CableNat laws La J) (nb : CableNat laws Lb J) :
    CableNat laws (strandCable laws Pa La Pb Lb) J := by
  unfold CableNat at na nb ⊢
  -- the strand `b` with `P_a` beside it
  have h1 : ocomp laws (otensor laws Pa Lb) (otensor laws (oid laws a) (otensor laws (oid laws b) J)) =
      ocomp laws (otensor laws (oid laws a) (otensor laws J (oid laws b))) (otensor laws Pa Lb) := by
    rw [otensor_ocomp laws Pa Lb (oid laws a) _ (olin_oid a) hLbc, ocomp_oid_right, nb,
      otensor_ocomp laws (oid laws a) _ Pa Lb hPa (obimod_otensor hJ (obimod_oid laws b)).2.1,
      ocomp_oid_left laws Pa hPal]
  -- the strand `a` with `P_b` beside it
  have h2 : ocomp laws (otensor laws La Pb) (otensor laws (otensor laws (oid laws a) J) (oid laws b)) =
      ocomp laws (otensor laws (otensor laws J (oid laws a)) (oid laws b)) (otensor laws La Pb) := by
    rw [otensor_ocomp laws La Pb _ (oid laws b) (olin_otensor (olin_oid a) hJ.2.2) hPbc, ocomp_oid_right, na,
      otensor_ocomp laws _ (oid laws b) La Pb hLa (leftComm_oid laws b), ocomp_oid_left laws Pb hPbl]
  have hm : otensor laws (oid laws a) (otensor laws J (oid laws b)) =
      ocast R (List.append_assoc a u b) (List.append_assoc a u b)
        (otensor laws (otensor laws (oid laws a) J) (oid laws b)) := by
    rw [otensor_assoc, ocast_ocast]
    rfl
  have hG : ocomp laws (ocomp laws (ocast R (List.append_assoc a u b) rfl (otensor laws La Pb)) (otensor laws Pa Lb))
        (otensor laws (oid laws a) (otensor laws (oid laws b) J)) =
      ocomp laws (otensor laws (otensor laws J (oid laws a)) (oid laws b))
        (ocomp laws (ocast R (List.append_assoc a u b) rfl (otensor laws La Pb)) (otensor laws Pa Lb)) := by
    have h3 : ocomp laws (ocast R (List.append_assoc a u b) rfl (otensor laws La Pb))
        (otensor laws (oid laws a) (otensor laws J (oid laws b))) =
        ocomp laws (otensor laws (otensor laws J (oid laws a)) (oid laws b))
          (ocast R (List.append_assoc a u b) rfl (otensor laws La Pb)) := by
      rw [hm, ← ocast_ocomp laws (List.append_assoc a u b) (List.append_assoc a u b) rfl, h2,
        ocast_ocomp laws (List.append_assoc a u b) rfl rfl]
      rfl
    rw [← ocomp_assoc, h1, ocomp_assoc, h3, ocomp_assoc]
  unfold strandCable
  rw [otensor_oid_append_regroup, otensor_append_oid_regroup,
    ← ocast_ocomp laws (List.append_assoc a b u).symm (List.append_assoc a b u).symm (List.append_assoc u a b),
    ← ocast_ocomp laws (List.append_assoc a b u).symm (List.append_assoc u a b) (List.append_assoc u a b), hG]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
