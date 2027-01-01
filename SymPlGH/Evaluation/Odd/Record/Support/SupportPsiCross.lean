module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLeft
public import SymPlGH.Evaluation.Odd.Record.PassageCap

/-!
# The middle crossing relation of the two maps ψ

Lemma 15.17 (the product chart of the two exterior actions), Lemma 15.17
(the passages natural for the caps of the wire).

At a fused datum, with `ψ_j = (i_b^* ⊗ i_{b^v}^*) A` (the right support, `A = (p_D ⊗ 1_V)(1_H ⊗ cup_{V^v})`) and
`ψ_i = (i_b^* ⊗ i_{b^v}^*) B` (the left support, `B = 1_{V^v} ⊗ cup_V ⊗ 1_V`), the two images commute after the
right support letter is passed through the left support letter by the cable `r = (1_{V^v} ⊗ p_V)(p_D ⊗ 1_V)`:

`μ_b (ψ_j ⊗ ψ_i) = μ_b (ψ_i ⊗ ψ_j) r` (`psi_cross`).

Both sides are `p_D ⊗ 1_V` on the wire word, after the nested cap of `V^v V` in the middle (`wire_ab`, `wire_ba`). On
the left the zigzag of `V^v` straightens (`wireM1_wireA`) and the cap of `V` joins the cup of `V` (the other snake
identity). On the right the support letter, passed through `V^v V` by `r`, meets the cap of `V^v` after passing `V`
and the `V^v` leg of the cup of `V^v`: the cap law of Lemma 15.17 (`cap_dual`) undoes the two passages, the passages
having their output in the range of the support projection.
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

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}

section Wire

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- **The left side of the crossing on the wire word**: `wireM2 wireM1 (A ⊗ B) = p ⊗ 1_V`. -/
theorem wire_ab (hs : R.Snake)
    {p : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])}
    (hp : (R.adjoinWire W).OBimod xl p) :
    ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V]) (wireM2 (laws := laws) hW)
        (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
          (wireM1 (laws := laws) hW) (otensor xl (wireA (laws := laws) hW p) (wireB (laws := laws) hW))) =
      (otensor xl p (oid xl [V]) : (R.adjoinWire W).OMap [V, D, D, V] [D, V, D, V]) := by
  have hsn := adjoinWire_snake hs hW
  have hA := obimod_wireA (laws := laws) (hW := hW) hp
  have hB := obimod_wireB (laws := laws) hW
  have hY : (R.adjoinWire W).OBimod xl (otensor xl (oid xl [D, V, D]) (ocup xl V)) :=
    obimod_otensor (obimod_oid _ _) (obimod_ocup _ _)
  have hX : (R.adjoinWire W).OBimod xl (otensor xl (oid xl [D, V]) (otensor xl (ocap xl V) (oid xl [D]))) :=
    obimod_otensor (obimod_oid _ _) (obimod_otensor (obimod_ocap _ _) (obimod_oid _ _))
  have hcV : (R.adjoinWire W).OBimod xl (ocup xl V) := obimod_ocup _ _
  have l1 : (otensor xl (wireA (laws := laws) hW p) (wireB (laws := laws) hW) :
        (R.adjoinWire W).OMap [V, D, D, V] [D, V, D, V, D, V, D, V]) =
      ocomp xl (u := [V, D, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V, D, V])
        (otensor xl (wireA (laws := laws) hW p) (oid xl [D, V, D, V]))
        (otensor xl (oid xl [V, D]) (wireB (laws := laws) hW)) :=
    ((otensor_ocomp_obimod (u := [V, D]) (v := [V, D]) (w := [D, V, D, V]) (u' := [D, V]) (v' := [D, V, D, V])
      (w' := [D, V, D, V]) xl (wireA (laws := laws) hW p) (oid xl [D, V, D, V]) (oid xl [V, D])
      (wireB (laws := laws) hW) (obimod_oid _ _) (obimod_oid _ _)).trans
      (congrArg₂ (otensor xl) (ocomp_oid_right xl _) (ocomp_oid_left xl _ hB.1))).symm
  have l3a : (otensor xl p (oid xl [V, D, V]) : (R.adjoinWire W).OMap [V, D, D, V, D, V] [D, V, D, V, D, V]) =
      otensor xl (otensor xl p (oid xl [V, D])) (oid xl [V]) :=
    eq_of_heq ((heq_otensor rfl rfl rfl rfl (HEq.refl p) (heq_of_eq (otensor_oid_oid xl [V, D] [V]).symm)).trans
      (heq_otensor_assoc p (oid xl [V, D]) (oid xl [V])).symm)
  have l3b : (otensor xl (oid xl [V, D]) (wireB (laws := laws) hW) :
        (R.adjoinWire W).OMap [V, D, D, V] [V, D, D, V, D, V]) =
      otensor xl (otensor xl (oid xl [V, D, D]) (ocup xl V)) (oid xl [V]) :=
    eq_of_heq ((heq_otensor_assoc (oid xl [V, D]) (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V])).symm.trans
      (heq_otensor rfl rfl rfl rfl
        ((heq_otensor_assoc (oid xl [V, D]) (oid xl [D]) (ocup xl V)).symm.trans
          (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [V, D] [D])) (HEq.refl (ocup xl V))))
        (HEq.refl (oid xl [V]))))
  have l3c : ocomp xl (u := [V, D, D]) (v := [V, D, D, V, D]) (w := [D, V, D, V, D])
        (otensor xl p (oid xl [V, D])) (otensor xl (oid xl [V, D, D]) (ocup xl V)) =
      ocomp xl (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D, V, D])
        (otensor xl (oid xl [D, V, D]) (ocup xl V)) p := by
    refine ((otensor_ocomp_obimod (u := [V, D, D]) (v := [V, D, D]) (w := [D, V, D]) (u' := []) (v' := [V, D])
      (w' := [V, D]) xl p (oid xl [V, D]) (oid xl [V, D, D]) (ocup xl V) (obimod_oid _ _) (obimod_oid _ _)).trans
      (congrArg₂ (otensor xl) (ocomp_oid_right xl _) (ocomp_oid_left xl _ hcV.1))).trans ?_
    refine Eq.symm ((congrArg (ocomp xl (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D, V, D])
      (otensor xl (oid xl [D, V, D]) (ocup xl V)))
      ((otensor_oid_nil (u := [V, D, D]) (v := [D, V, D]) xl p hp.1).trans (ocast_rfl _)).symm).trans ?_)
    exact (otensor_ocomp_obimod (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D]) (u' := []) (v' := [])
      (w' := [V, D]) xl (oid xl [D, V, D]) (ocup xl V) p (oid xl []) hp hcV).trans
      (congrArg₂ (otensor xl) (ocomp_oid_left xl _ hp.1) (ocomp_oid_right xl _))
  have l3 : ocomp xl (u := [V, D, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V])
        (otensor xl p (oid xl [V, D, V])) (otensor xl (oid xl [V, D]) (wireB (laws := laws) hW)) =
      otensor xl (ocomp xl (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D, V, D])
        (otensor xl (oid xl [D, V, D]) (ocup xl V)) p) (oid xl [V]) := by
    refine (congrArg₂ (ocomp xl (u := [V, D, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V]))
      l3a l3b).trans ?_
    refine (otensor_ocomp_oid (laws := xl) (u := [V, D, D]) (v := [V, D, D, V, D]) (w := [D, V, D, V, D]) _ _
      (obimod_otensor (obimod_oid _ _) hcV) [V]).symm.trans ?_
    exact congrArg (fun z => otensor xl z (oid xl [V])) l3c
  have l4 : (wireM2 (laws := laws) hW : (R.adjoinWire W).OMap [D, V, D, V, D, V] [D, V, D, V]) =
      otensor xl (otensor xl (oid xl [D, V]) (otensor xl (ocap xl V) (oid xl [D]))) (oid xl [V]) :=
    eq_of_heq ((heq_otensor rfl rfl rfl rfl (HEq.refl (oid xl [D, V]))
      ((heq_otensor rfl rfl rfl rfl (HEq.refl (ocap xl V)) (heq_of_eq (otensor_oid_oid xl [D] [V]).symm)).trans
        (heq_otensor_assoc (ocap xl V) (oid xl [D]) (oid xl [V])).symm)).trans
      (heq_otensor_assoc (oid xl [D, V]) (otensor xl (ocap xl V) (oid xl [D])) (oid xl [V])).symm)
  have l5 : ocomp xl (u := [D, V, D]) (v := [D, V, D, V, D]) (w := [D, V, D])
        (otensor xl (oid xl [D, V]) (otensor xl (ocap xl V) (oid xl [D])))
        (otensor xl (oid xl [D, V, D]) (ocup xl V)) = oid xl [D, V, D] := by
    have e : (otensor xl (oid xl [D, V, D]) (ocup xl V) : (R.adjoinWire W).OMap [D, V, D] [D, V, D, V, D]) =
        otensor xl (oid xl [D, V]) (otensor xl (oid xl [D]) (ocup xl V)) :=
      eq_of_heq ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [D, V] [D]).symm)
        (HEq.refl (ocup xl V))).trans (heq_otensor_assoc (oid xl [D, V]) (oid xl [D]) (ocup xl V)))
    refine (congrArg (ocomp xl (u := [D, V, D]) (v := [D, V, D, V, D]) (w := [D, V, D])
      (otensor xl (oid xl [D, V]) (otensor xl (ocap xl V) (oid xl [D])))) e).trans ?_
    refine (oid_otensor_ocomp (laws := xl) (u := [D]) (v := [D, V, D]) (w := [D]) _ _
      (obimod_otensor (obimod_ocap _ _) (obimod_oid _ _)) [D, V]).symm.trans ?_
    exact (congrArg (otensor xl (oid xl [D, V])) (snake_opened_right xl hsn wire)).trans
      (otensor_oid_oid xl [D, V] [D])
  refine (congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
    (wireM2 (laws := laws) hW)) ((congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V])
      (w := [D, V, D, V, D, V]) (wireM1 (laws := laws) hW)) l1).trans
    ((ocomp_assoc (u := [V, D, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V, D, V])
      (x := [D, V, D, V, D, V]) xl _ _ _).trans
    ((congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V]) z
      (otensor xl (oid xl [V, D]) (wireB (laws := laws) hW))) (wireM1_wireA hs hp)).trans l3)))).trans ?_
  refine (congrArg₂ (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])) l4 rfl).trans ?_
  refine (otensor_ocomp_oid (laws := xl) (u := [V, D, D]) (v := [D, V, D, V, D]) (w := [D, V, D]) _ _
    (obimod_ocomp hY hp) [V]).symm.trans ?_
  refine congrArg (fun z => otensor xl z (oid xl [V])) ?_
  refine (ocomp_assoc (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D, V, D]) (x := [D, V, D]) xl _ _ _).trans ?_
  exact (congrArg (fun z => ocomp xl (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D]) z p) l5).trans
    (ocomp_oid_left xl _ hp.1)

/-- The cable of the passages of the support letter algebra through the wire word `V^v V`:
`r = (1_{V^v} ⊗ p_V)(p_D ⊗ 1_V) : H V^v V → V^v V H`. -/
def wireCable (hW : W.Laws) (pV : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wire]) ([wire] ++ [wire, wireDual]))
    (pD : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])) :
    (R.adjoinWire W).OMap [wire, wireDual, wireDual, wire] [wireDual, wire, wire, wireDual] :=
  ocomp (adjoinWire_laws laws hW) (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, V, D])
    (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual]) pV)
    (otensor (adjoinWire_laws laws hW) pD (oid (adjoinWire_laws laws hW) [wire]))

/-- The inner cap of `V^v` below the first factor `B`: `wireM1 (B ⊗ 1) = (B₁ ⊗ 1)(1 ⊗ cap_{V^v} ⊗ 1)`. -/
theorem wireM1_Bid :
    ocomp xl (u := [D, V, D, V, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
        (wireM1 (laws := laws) hW) (otensor xl (wireB (laws := laws) hW) (oid xl [D, V, D, V])) =
      ocomp xl (u := [D, V, D, V, D, V]) (v := [D, V, D, V]) (w := [D, V, D, V, D, V])
        (otensor xl (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V, D, V]))
        (otensor xl (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))) := by
  have hB1 : (R.adjoinWire W).OBimod xl (otensor xl (oid xl [D]) (ocup xl V)) :=
    obimod_otensor (obimod_oid _ _) (obimod_ocup _ _)
  have hX : (R.adjoinWire W).OBimod xl (otensor xl (ocap xl D) (oid xl [V, D, V])) :=
    obimod_otensor (obimod_ocap _ _) (obimod_oid _ _)
  have w2 : (otensor xl (wireB (laws := laws) hW) (oid xl [D, V, D, V]) :
        (R.adjoinWire W).OMap [D, V, D, V, D, V] [D, V, D, V, D, V, D, V]) =
      otensor xl (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V, D, V, D, V]) :=
    eq_of_heq ((heq_otensor_assoc (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V]) (oid xl [D, V, D, V])).trans
      (heq_otensor rfl rfl rfl rfl (HEq.refl (otensor xl (oid xl [D]) (ocup xl V)))
        (heq_of_eq (otensor_oid_oid xl [V] [D, V, D, V]))))
  refine (congrArg (ocomp xl (u := [D, V, D, V, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
    (wireM1 (laws := laws) hW)) w2).trans ?_
  exact ((otensor_ocomp_obimod (u := [D]) (v := [D, V, D]) (w := [D, V, D]) (u' := [V, D, V, D, V])
      (v' := [V, D, V, D, V]) (w' := [V, D, V]) xl (oid xl [D, V, D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))
      (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V, D, V, D, V]) hB1 hX).trans
      (congrArg₂ (otensor xl) (ocomp_oid_left xl _ hB1.1) (ocomp_oid_right xl _))).trans
    ((otensor_ocomp_obimod (u := [D]) (v := [D]) (w := [D, V, D]) (u' := [V, D, V, D, V]) (v' := [V, D, V])
      (w' := [V, D, V]) xl (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V, D, V]) (oid xl [D])
      (otensor xl (ocap xl D) (oid xl [V, D, V])) (obimod_oid _ _) (obimod_oid _ _)).trans
      (congrArg₂ (otensor xl) (ocomp_oid_right xl _) (ocomp_oid_left xl _ hX.1))).symm

/-- The outer cap of `V` against the cup of `V` of `B₁`: `wireM2 (B₁ ⊗ 1) = 1` (the snake identity of `V`). -/
theorem wireM2_B1 (hs : R.Snake) :
    ocomp xl (u := [D, V, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V]) (wireM2 (laws := laws) hW)
        (otensor xl (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V, D, V])) = oid xl [D, V, D, V] := by
  have hsn := adjoinWire_snake hs hW
  have m : (wireM2 (laws := laws) hW : (R.adjoinWire W).OMap [D, V, D, V, D, V] [D, V, D, V]) =
      otensor xl (otensor xl (oid xl [D]) (otensor xl (oid xl [V]) (ocap xl V))) (oid xl [D, V]) :=
    eq_of_heq ((heq_otensor_assoc (oid xl [D, V]) (ocap xl V) (oid xl [D, V])).symm.trans
      (heq_otensor rfl rfl rfl rfl
        ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [D] [V]).symm) (HEq.refl (ocap xl V))).trans
          (heq_otensor_assoc (oid xl [D]) (oid xl [V]) (ocap xl V)))
        (HEq.refl (oid xl [D, V]))))
  have c : (otensor xl (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V, D, V]) :
        (R.adjoinWire W).OMap [D, V, D, V] [D, V, D, V, D, V]) =
      otensor xl (otensor xl (oid xl [D]) (otensor xl (ocup xl V) (oid xl [V]))) (oid xl [D, V]) :=
    eq_of_heq ((heq_otensor rfl rfl rfl rfl (HEq.refl (otensor xl (oid xl [D]) (ocup xl V)))
      (heq_of_eq (otensor_oid_oid xl [V] [D, V]).symm)).trans
      ((heq_otensor_assoc (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V]) (oid xl [D, V])).symm.trans
        (heq_otensor rfl rfl rfl rfl (heq_otensor_assoc (oid xl [D]) (ocup xl V) (oid xl [V]))
          (HEq.refl (oid xl [D, V])))))
  refine (congrArg₂ (ocomp xl (u := [D, V, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])) m c).trans ?_
  refine (otensor_ocomp_oid (laws := xl) (u := [D, V]) (v := [D, V, D, V]) (w := [D, V]) _ _
    (obimod_otensor (obimod_oid _ _) (obimod_otensor (obimod_ocup _ _) (obimod_oid _ _))) [D, V]).symm.trans ?_
  refine (congrArg (fun z => otensor xl z (oid xl [D, V]))
    ((oid_otensor_ocomp (laws := xl) (u := [V]) (v := [V, D, V]) (w := [V]) _ _
      (obimod_otensor (obimod_oid _ _) (obimod_ocap _ _)) [D]).symm.trans
    ((congrArg (otensor xl (oid xl [D])) (snake_opened xl hsn wire)).trans (otensor_oid_oid xl [D] [V])))).trans ?_
  exact otensor_oid_oid xl [D, V] [D, V]

/-- **The support letter passed through the cap of `V^v`**: when the passage past `V^v` has its output in the range
of `Q`, `cap_{V^v} (1_V ⊗ A) p_V = Q ⊗ 1_V` (the cap law `cap_dual` and the other snake identity of `V^v`). -/
theorem wire_g (hs : R.Snake) {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}
    (hQ : (R.adjoinWire W).OBimod xl Q) (P : SupportPassages (laws := laws) hW Q)
    (hout : ocomp xl (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D]) (otensor xl (oid xl [D]) Q) P.pD = P.pD) :
    ocomp xl (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])
        (otensor xl (ocap xl D) (oid xl [V, D, V]))
        (ocomp xl (u := [V, D, V]) (v := [V, V, D]) (w := [V, D, V, D, V])
          (otensor xl (oid xl [V]) (wireA (laws := laws) hW P.pD)) P.pV) =
      (otensor xl Q (oid xl [V]) : (R.adjoinWire W).OMap [V, D, V] [V, D, V]) := by
  have hsn := adjoinWire_snake hs hW
  have hpV := P.bimod_wire
  have hpD := P.bimod_dual
  have hcD : (R.adjoinWire W).OBimod xl (ocup xl D) := obimod_ocup _ _
  have hcapD : (R.adjoinWire W).OBimod xl (ocap xl D) := obimod_ocap _ _
  -- the cup of `V^v` slides below the passage past `V`
  have g1 : (otensor xl (oid xl [V]) (wireA (laws := laws) hW P.pD) :
        (R.adjoinWire W).OMap [V, V, D] [V, D, V, D, V]) =
      ocomp xl (u := [V, V, D]) (v := [V, V, D, D, V]) (w := [V, D, V, D, V])
        (otensor xl (oid xl [V]) (otensor xl P.pD (oid xl [V])))
        (otensor xl (oid xl [V]) (otensor xl (oid xl [V, D]) (ocup xl D))) :=
    oid_otensor_ocomp (laws := xl) (u := [V, D]) (v := [V, D, D, V]) (w := [D, V, D, V]) _ _
      (obimod_otensor hpD (obimod_oid _ _)) [V]
  have g2 : ocomp xl (u := [V, D, V]) (v := [V, V, D]) (w := [V, V, D, D, V])
        (otensor xl (oid xl [V]) (otensor xl (oid xl [V, D]) (ocup xl D))) P.pV =
      ocomp xl (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, V, D, D, V])
        (otensor xl P.pV (oid xl [D, V])) (otensor xl (oid xl [V, D, V]) (ocup xl D)) := by
    have e : (otensor xl (oid xl [V]) (otensor xl (oid xl [V, D]) (ocup xl D)) :
          (R.adjoinWire W).OMap [V, V, D] [V, V, D, D, V]) = otensor xl (oid xl [V, V, D]) (ocup xl D) :=
      eq_of_heq ((heq_otensor_assoc (oid xl [V]) (oid xl [V, D]) (ocup xl D)).symm.trans
        (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [V] [V, D])) (HEq.refl (ocup xl D))))
    refine (congrArg (fun z => ocomp xl (u := [V, D, V]) (v := [V, V, D]) (w := [V, V, D, D, V]) z P.pV) e).trans ?_
    refine (congrArg (ocomp xl (u := [V, D, V]) (v := [V, V, D]) (w := [V, V, D, D, V])
      (otensor xl (oid xl [V, V, D]) (ocup xl D)))
      ((otensor_oid_nil (u := [V, D, V]) (v := [V, V, D]) xl P.pV hpV.1).trans (ocast_rfl _)).symm).trans ?_
    refine ((otensor_ocomp_obimod (u := [V, D, V]) (v := [V, V, D]) (w := [V, V, D]) (u' := []) (v' := [])
      (w' := [D, V]) xl (oid xl [V, V, D]) (ocup xl D) P.pV (oid xl []) hpV hcD).trans
      (congrArg₂ (otensor xl) (ocomp_oid_left xl _ hpV.1) (ocomp_oid_right xl _))).trans ?_
    exact ((otensor_ocomp_obimod (u := [V, D, V]) (v := [V, D, V]) (w := [V, V, D]) (u' := []) (v' := [D, V])
      (w' := [D, V]) xl P.pV (oid xl [D, V]) (oid xl [V, D, V]) (ocup xl D) (obimod_oid _ _) (obimod_oid _ _)).trans
      (congrArg₂ (otensor xl) (ocomp_oid_right xl _) (ocomp_oid_left xl _ hcD.1))).symm
  -- the three layers below the cap, regrouped
  have a1 : (otensor xl (ocap xl D) (oid xl [V, D, V]) : (R.adjoinWire W).OMap [V, D, V, D, V] [V, D, V]) =
      otensor xl (otensor xl (ocap xl D) (oid xl [V, D])) (oid xl [V]) :=
    eq_of_heq ((heq_otensor rfl rfl rfl rfl (HEq.refl (ocap xl D))
      (heq_of_eq (otensor_oid_oid xl [V, D] [V]).symm)).trans
      (heq_otensor_assoc (ocap xl D) (oid xl [V, D]) (oid xl [V])).symm)
  have a2 : (otensor xl (oid xl [V]) (otensor xl P.pD (oid xl [V])) :
        (R.adjoinWire W).OMap [V, V, D, D, V] [V, D, V, D, V]) =
      otensor xl (otensor xl (oid xl [V]) P.pD) (oid xl [V]) :=
    eq_of_heq (heq_otensor_assoc (oid xl [V]) P.pD (oid xl [V])).symm
  have a3 : (otensor xl P.pV (oid xl [D, V]) : (R.adjoinWire W).OMap [V, D, V, D, V] [V, V, D, D, V]) =
      otensor xl (otensor xl P.pV (oid xl [D])) (oid xl [V]) :=
    eq_of_heq ((heq_otensor rfl rfl rfl rfl (HEq.refl P.pV) (heq_of_eq (otensor_oid_oid xl [D] [V]).symm)).trans
      (heq_otensor_assoc P.pV (oid xl [D]) (oid xl [V])).symm)
  -- the cap law
  have k : ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D])
        (otensor xl (ocap xl D) (oid xl [V, D]))
        (ocomp xl (u := [V, D, V, D]) (v := [V, V, D, D]) (w := [V, D, V, D])
          (otensor xl (oid xl [V]) P.pD) (otensor xl P.pV (oid xl [D]))) =
      (otensor xl Q (ocap xl D) : (R.adjoinWire W).OMap [V, D, V, D] [V, D]) := by
    have e1 : (otensor xl (oid xl [V]) P.pD : (R.adjoinWire W).OMap [V, V, D, D] [V, D, V, D]) =
        ocomp xl (u := [V, V, D, D]) (v := [V, D, V, D]) (w := [V, D, V, D])
          (otensor xl (oid xl [V]) (otensor xl (oid xl [D]) Q)) (otensor xl (oid xl [V]) P.pD) :=
      (congrArg (otensor xl (oid xl [V])) hout.symm).trans
        (oid_otensor_ocomp (laws := xl) (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D]) _ _
          (obimod_otensor (obimod_oid _ _) hQ) [V])
    have e2 : ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D])
          (otensor xl (ocap xl D) (oid xl [V, D])) (otensor xl (oid xl [V]) (otensor xl (oid xl [D]) Q)) =
        (otensor xl (ocap xl D) Q : (R.adjoinWire W).OMap [V, D, V, D] [V, D]) := by
      have e : (otensor xl (oid xl [V]) (otensor xl (oid xl [D]) Q) :
            (R.adjoinWire W).OMap [V, D, V, D] [V, D, V, D]) = otensor xl (oid xl [V, D]) Q :=
        eq_of_heq ((heq_otensor_assoc (oid xl [V]) (oid xl [D]) Q).symm.trans
          (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [V] [D])) (HEq.refl Q)))
      refine (congrArg (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D])
        (otensor xl (ocap xl D) (oid xl [V, D]))) e).trans ?_
      exact (otensor_ocomp_obimod (u := [V, D]) (v := [V, D]) (w := []) (u' := [V, D]) (v' := [V, D])
        (w' := [V, D]) xl (ocap xl D) (oid xl [V, D]) (oid xl [V, D]) Q (obimod_oid _ _) (obimod_oid _ _)).trans
        (congrArg₂ (otensor xl) (ocomp_oid_right xl _) (ocomp_oid_left xl _ hQ.1))
    refine (congrArg (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D])
      (otensor xl (ocap xl D) (oid xl [V, D])))
      (congrArg (fun z => ocomp xl (u := [V, D, V, D]) (v := [V, V, D, D]) (w := [V, D, V, D]) z
        (otensor xl P.pV (oid xl [D]))) e1)).trans ?_
    refine (congrArg (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D])
      (otensor xl (ocap xl D) (oid xl [V, D])))
      (ocomp_assoc (u := [V, D, V, D]) (v := [V, V, D, D]) (w := [V, D, V, D]) (x := [V, D, V, D]) xl _ _ _).symm).trans ?_
    refine (ocomp_assoc (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D, V, D]) (x := [V, D]) xl _ _ _).trans ?_
    refine (congrArg (fun z => ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) z
      (ocomp xl (u := [V, D, V, D]) (v := [V, V, D, D]) (w := [V, D, V, D])
        (otensor xl (oid xl [V]) P.pD) (otensor xl P.pV (oid xl [D])))) e2).trans ?_
    exact P.cap_dual.symm
  -- the other snake identity of `V^v`
  have sn : ocomp xl (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])
        (otensor xl (otensor xl Q (ocap xl D)) (oid xl [V])) (otensor xl (oid xl [V, D, V]) (ocup xl D)) =
      (otensor xl Q (oid xl [V]) : (R.adjoinWire W).OMap [V, D, V] [V, D, V]) := by
    have e1 : (otensor xl (otensor xl Q (ocap xl D)) (oid xl [V]) :
          (R.adjoinWire W).OMap [V, D, V, D, V] [V, D, V]) = otensor xl Q (otensor xl (ocap xl D) (oid xl [V])) :=
      eq_of_heq (heq_otensor_assoc Q (ocap xl D) (oid xl [V]))
    have e2 : (otensor xl (oid xl [V, D, V]) (ocup xl D) : (R.adjoinWire W).OMap [V, D, V] [V, D, V, D, V]) =
        otensor xl (oid xl [V, D]) (otensor xl (oid xl [V]) (ocup xl D)) :=
      eq_of_heq ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [V, D] [V]).symm)
        (HEq.refl (ocup xl D))).trans (heq_otensor_assoc (oid xl [V, D]) (oid xl [V]) (ocup xl D)))
    refine (congrArg₂ (ocomp xl (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])) e1 e2).trans ?_
    exact (otensor_ocomp_obimod (u := [V, D]) (v := [V, D]) (w := [V, D]) (u' := [V]) (v' := [V, D, V])
      (w' := [V]) xl Q (otensor xl (ocap xl D) (oid xl [V])) (oid xl [V, D]) (otensor xl (oid xl [V]) (ocup xl D))
      (obimod_oid _ _) (obimod_otensor hcapD (obimod_oid _ _))).trans
      (congrArg₂ (otensor xl) (ocomp_oid_right xl _) (snake_opened_right xl hsn wireDual))
  -- assembly
  refine (congrArg (ocomp xl (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])
    (otensor xl (ocap xl D) (oid xl [V, D, V])))
    ((congrArg (fun z => ocomp xl (u := [V, D, V]) (v := [V, V, D]) (w := [V, D, V, D, V]) z P.pV) g1).trans
      ((ocomp_assoc (u := [V, D, V]) (v := [V, V, D]) (w := [V, V, D, D, V]) (x := [V, D, V, D, V])
        xl _ _ _).symm.trans
      (congrArg (ocomp xl (u := [V, D, V]) (v := [V, V, D, D, V]) (w := [V, D, V, D, V])
        (otensor xl (oid xl [V]) (otensor xl P.pD (oid xl [V])))) g2)))).trans ?_
  -- now `X (P (p ⊗ 1)(1 ⊗ cup))`: regroup the top three layers
  refine (congrArg (ocomp xl (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])
    (otensor xl (ocap xl D) (oid xl [V, D, V])))
    (ocomp_assoc (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, V, D, D, V]) (x := [V, D, V, D, V])
      xl _ _ _)).trans ?_
  refine (ocomp_assoc (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V, D, V]) (x := [V, D, V])
    xl _ _ _).trans ?_
  have top : ocomp xl (u := [V, D, V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])
        (otensor xl (ocap xl D) (oid xl [V, D, V]))
        (ocomp xl (u := [V, D, V, D, V]) (v := [V, V, D, D, V]) (w := [V, D, V, D, V])
          (otensor xl (oid xl [V]) (otensor xl P.pD (oid xl [V]))) (otensor xl P.pV (oid xl [D, V]))) =
      otensor xl (otensor xl Q (ocap xl D)) (oid xl [V]) := by
    refine (congrArg₂ (ocomp xl (u := [V, D, V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])) a1
      (congrArg₂ (ocomp xl (u := [V, D, V, D, V]) (v := [V, V, D, D, V]) (w := [V, D, V, D, V])) a2 a3)).trans ?_
    refine (congrArg (ocomp xl (u := [V, D, V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V])
      (otensor xl (otensor xl (ocap xl D) (oid xl [V, D])) (oid xl [V])))
      (otensor_ocomp_oid (laws := xl) (u := [V, D, V, D]) (v := [V, V, D, D]) (w := [V, D, V, D]) _ _
        (obimod_otensor hpV (obimod_oid _ _)) [V]).symm).trans ?_
    refine (otensor_ocomp_oid (laws := xl) (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) _ _
      (obimod_ocomp (obimod_otensor (obimod_oid _ _) hpD) (obimod_otensor hpV (obimod_oid _ _))) [V]).symm.trans ?_
    exact congrArg (fun z => otensor xl z (oid xl [V])) k
  exact (congrArg (fun z => ocomp xl (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V]) z
    (otensor xl (oid xl [V, D, V]) (ocup xl D))) top).trans sn

/-- **The right side of the crossing on the wire word**: `wireM2 wireM1 (B ⊗ A) r = p_D ⊗ 1_V`, when the passage
past `V^v` has its output in the range of `Q`. -/
theorem wire_ba (hs : R.Snake) {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}
    (hQ : (R.adjoinWire W).OBimod xl Q) (P : SupportPassages (laws := laws) hW Q)
    (hout : ocomp xl (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D]) (otensor xl (oid xl [D]) Q) P.pD = P.pD) :
    ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V]) (wireM2 (laws := laws) hW)
        (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
          (wireM1 (laws := laws) hW)
          (ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V, D, V])
            (otensor xl (wireB (laws := laws) hW) (wireA (laws := laws) hW P.pD)) (wireCable (laws := laws) hW P.pV P.pD))) =
      (otensor xl P.pD (oid xl [V]) : (R.adjoinWire W).OMap [V, D, D, V] [D, V, D, V]) := by
  have hpV := P.bimod_wire
  have hpD := P.bimod_dual
  have hA := obimod_wireA (laws := laws) (hW := hW) hpD
  have hB := obimod_wireB (laws := laws) hW
  have hX : (R.adjoinWire W).OBimod xl (otensor xl (ocap xl D) (oid xl [V, D, V])) :=
    obimod_otensor (obimod_ocap _ _) (obimod_oid _ _)
  have b1 : (otensor xl (wireB (laws := laws) hW) (wireA (laws := laws) hW P.pD) :
        (R.adjoinWire W).OMap [D, V, V, D] [D, V, D, V, D, V, D, V]) =
      ocomp xl (u := [D, V, V, D]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V, D, V, D, V])
        (otensor xl (wireB (laws := laws) hW) (oid xl [D, V, D, V]))
        (otensor xl (oid xl [D, V]) (wireA (laws := laws) hW P.pD)) :=
    ((otensor_ocomp_obimod (u := [D, V]) (v := [D, V]) (w := [D, V, D, V]) (u' := [V, D]) (v' := [D, V, D, V])
      (w' := [D, V, D, V]) xl (wireB (laws := laws) hW) (oid xl [D, V, D, V]) (oid xl [D, V])
      (wireA (laws := laws) hW P.pD) (obimod_oid _ _) (obimod_oid _ _)).trans
      (congrArg₂ (otensor xl) (ocomp_oid_right xl _) (ocomp_oid_left xl _ hA.1))).symm
  have c1 : (otensor xl (oid xl [D, V]) (wireA (laws := laws) hW P.pD) :
        (R.adjoinWire W).OMap [D, V, V, D] [D, V, D, V, D, V]) =
      otensor xl (oid xl [D]) (otensor xl (oid xl [V]) (wireA (laws := laws) hW P.pD)) :=
    eq_of_heq ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [D] [V]).symm)
      (HEq.refl (wireA (laws := laws) hW P.pD))).trans
      (heq_otensor_assoc (oid xl [D]) (oid xl [V]) (wireA (laws := laws) hW P.pD)))
  have c2 : (otensor xl (oid xl [D]) (otensor xl Q (oid xl [V])) :
        (R.adjoinWire W).OMap [D, V, D, V] [D, V, D, V]) = otensor xl (otensor xl (oid xl [D]) Q) (oid xl [V]) :=
    eq_of_heq (heq_otensor_assoc (oid xl [D]) Q (oid xl [V])).symm
  -- the passage of the support letter through `V^v V` and the cap of `V^v`
  have core : ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
        (otensor xl (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V, D, V])))
        (ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V])
          (otensor xl (oid xl [D, V]) (wireA (laws := laws) hW P.pD)) (wireCable (laws := laws) hW P.pV P.pD)) =
      (otensor xl P.pD (oid xl [V]) : (R.adjoinWire W).OMap [V, D, D, V] [D, V, D, V]) := by
    unfold wireCable
    refine (congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
      (otensor xl (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))))
      ((congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V]) z
        (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, V, D])
          (otensor xl (oid xl [D]) P.pV) (otensor xl P.pD (oid xl [V])))) c1).trans
      ((ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, V, D]) (x := [D, V, D, V, D, V])
        xl _ _ _).trans
      (congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, D, V, D, V]) z
        (otensor xl P.pD (oid xl [V])))
        (oid_otensor_ocomp (laws := xl) (u := [V, D, V]) (v := [V, V, D]) (w := [V, D, V, D, V]) _ _
          (obimod_otensor (obimod_oid _ _) hA) [D]).symm)))).trans ?_
    refine (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, D, V, D, V]) (x := [D, V, D, V])
      xl _ _ _).trans ?_
    refine (congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, D, V]) z
      (otensor xl P.pD (oid xl [V])))
      ((oid_otensor_ocomp (laws := xl) (u := [V, D, V]) (v := [V, D, V, D, V]) (w := [V, D, V]) _ _ hX [D]).symm.trans
        ((congrArg (otensor xl (oid xl [D])) (wire_g hs hQ P hout)).trans c2))).trans ?_
    exact (otensor_ocomp_oid (laws := xl) (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D]) _ _ hpD [V]).symm.trans
      (congrArg (fun z => otensor xl z (oid xl [V])) hout)
  refine (congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
    (wireM2 (laws := laws) hW))
    ((congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
      (wireM1 (laws := laws) hW))
      ((congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V, D, V]) z
        (wireCable (laws := laws) hW P.pV P.pD)) b1).trans
      (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V]) (x := [D, V, D, V, D, V, D, V])
        xl _ _ _).symm)).trans
    ((ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V, D, V, D, V])
      (x := [D, V, D, V, D, V]) xl _ _ _).trans
    ((congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V, D, V]) z
      (ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V])
        (otensor xl (oid xl [D, V]) (wireA (laws := laws) hW P.pD)) (wireCable (laws := laws) hW P.pV P.pD)))
      (wireM1_Bid (laws := laws) (hW := hW))).trans
    ((ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V]) (x := [D, V, D, V, D, V])
      xl _ _ _).symm.trans
    (congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, D, V, D, V])
      (otensor xl (otensor xl (oid xl [D]) (ocup xl V)) (oid xl [V, D, V]))) core)))))).trans ?_
  refine (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, D, V, D, V]) (x := [D, V, D, V])
    xl _ _ _).trans ?_
  exact (congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, D, V]) z
    (otensor xl P.pD (oid xl [V]))) (wireM2_B1 hs)).trans (ocomp_oid_left xl _ (obimod_otensor hpD (obimod_oid _ _)).1)

end Wire

end RecordDatum

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

section Cross

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- **The middle crossing relation** (Lemma 15.17): the images of the right and the left support commute in the letter
algebra of `b` after the right support letter is passed through the left one by the cable of its passages,
`μ_b (ψ_j ⊗ ψ_i) = μ_b (ψ_i ⊗ ψ_j) r`, when the passage past `V^v` has its output in the range of the support
projection `Q`. -/
theorem psi_cross (hs : R.Snake) {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]}
    (hQ : (R.adjoinWire W).OBimod xl Q) (P : SupportPassages (laws := laws) hW Q)
    (hout : ocomp xl (u := [V, D, D]) (v := [D, V, D]) (w := [D, V, D]) (otensor xl (oid xl [D]) Q) P.pD = P.pD) :
    ocomp xl (u := [V, D, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (w := [wemb b, wemb (R.dual b)]) (physMul xl (wemb b)) (otensor xl (F.psiR P.pD) F.psiL) =
      ocomp xl (u := [V, D, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (w := [wemb b, wemb (R.dual b)]) (physMul xl (wemb b))
        (ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
          (otensor xl F.psiL (F.psiR P.pD)) (wireCable (laws := laws) hW P.pV P.pD)) := by
  have hA := obimod_wireA (laws := laws) (hW := hW) P.bimod_dual
  have hB := obimod_wireB (laws := laws) hW
  have hI : (R.adjoinWire W).OBimod xl (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))) :=
    obimod_otensor (obimod_oadj _ F.isoW_bimod) (obimod_oadj _ (F.isoWD_bimod))
  have t1 : (otensor xl (F.psiR P.pD) F.psiL :
        (R.adjoinWire W).OMap [V, D, D, V] [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) =
      ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V])
        (w := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (otensor xl (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))
          (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))))
        (otensor xl (wireA (laws := laws) hW P.pD) (wireB (laws := laws) hW)) :=
    (otensor_ocomp_obimod (u := [V, D]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)]) (u' := [D, V])
      (v' := [D, V, D, V]) (w' := [wemb b, wemb (R.dual b)]) xl _ _ _ _ hA hI).symm
  have t2 : (otensor xl F.psiL (F.psiR P.pD) :
        (R.adjoinWire W).OMap [D, V, V, D] [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) =
      ocomp xl (u := [D, V, V, D]) (v := [D, V, D, V, D, V, D, V])
        (w := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (otensor xl (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))
          (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))))
        (otensor xl (wireB (laws := laws) hW) (wireA (laws := laws) hW P.pD)) :=
    (otensor_ocomp_obimod (u := [D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)]) (u' := [V, D])
      (v' := [D, V, D, V]) (w' := [wemb b, wemb (R.dual b)]) xl _ _ _ _ hB hI).symm
  have hL : ocomp xl (u := [V, D, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (w := [wemb b, wemb (R.dual b)]) (physMul xl (wemb b)) (otensor xl (F.psiR P.pD) F.psiL) =
      ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
        (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))) (otensor xl P.pD (oid xl [V])) := by
    refine (congrArg (ocomp xl (u := [V, D, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
      (w := [wemb b, wemb (R.dual b)]) (physMul xl (wemb b))) t1).trans ?_
    refine (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V])
      (w := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) (x := [wemb b, wemb (R.dual b)]) xl _ _ _).trans ?_
    refine (congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V])
      (w := [wemb b, wemb (R.dual b)]) z (otensor xl (wireA (laws := laws) hW P.pD) (wireB (laws := laws) hW)))
      F.physMul_isoW).trans ?_
    refine (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V])
      (x := [wemb b, wemb (R.dual b)]) xl _ _ _).symm.trans ?_
    exact congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
      (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))))
      ((ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
        (x := [D, V, D, V]) xl _ _ _).symm.trans (wire_ab hs P.bimod_dual))
  have hR : ocomp xl (u := [V, D, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (w := [wemb b, wemb (R.dual b)]) (physMul xl (wemb b))
        (ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
          (otensor xl F.psiL (F.psiR P.pD)) (wireCable (laws := laws) hW P.pV P.pD)) =
      ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
        (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))) (otensor xl P.pD (oid xl [V])) := by
    refine (congrArg (ocomp xl (u := [V, D, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
      (w := [wemb b, wemb (R.dual b)]) (physMul xl (wemb b)))
      ((congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D])
        (w := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) z (wireCable (laws := laws) hW P.pV P.pD)) t2).trans
      (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V, D, V])
        (x := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) xl _ _ _).symm)).trans ?_
    refine (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V])
      (w := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) (x := [wemb b, wemb (R.dual b)]) xl _ _ _).trans ?_
    refine (congrArg (fun z => ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V])
      (w := [wemb b, wemb (R.dual b)]) z
      (ocomp xl (u := [V, D, D, V]) (v := [D, V, V, D]) (w := [D, V, D, V, D, V, D, V])
        (otensor xl (wireB (laws := laws) hW) (wireA (laws := laws) hW P.pD)) (wireCable (laws := laws) hW P.pV P.pD)))
      F.physMul_isoW).trans ?_
    refine (ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V])
      (x := [wemb b, wemb (R.dual b)]) xl _ _ _).symm.trans ?_
    exact congrArg (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
      (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))))
      ((ocomp_assoc (u := [V, D, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
        (x := [D, V, D, V]) xl _ _ _).symm.trans (wire_ba hs hQ P hout))
  exact hL.trans hR.symm

end Cross

end FusedCoordsAt

end SymPlGH.Evaluation.Odd.Record
