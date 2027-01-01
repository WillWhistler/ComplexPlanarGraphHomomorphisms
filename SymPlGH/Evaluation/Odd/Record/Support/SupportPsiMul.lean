module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLaws
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPassages
public import SymPlGH.Evaluation.Odd.Record.PassageTwo

@[expose] public section

attribute [local simp] Function.swap

/-!
# The map ψ of the right support is multiplicative

Lemma 15.17
(the passage natural for the structure maps), Lemma 15.24.

At a fused datum, `ψ_j = (i_b^* ⊗ i_{b^v}^*) A` with `A = (p ⊗ 1_V)(1_H ⊗ cup_{V^v})`, `H = [V, V^v]`, `p` the passage
of the support letter past `V^v`. The product of `[b, b^v]` read through the identifications is the nested cap of
`V^v V` in the middle (`physMul_isoW`, from the fused coordinates of the cap and the unitarity of the identifications).
On the wire word (`wireA_mul`): the nested cap of `V^v V` in the middle of `A ⊗ A` meets the cup of `V^v` of the
second factor in a zigzag of `V^v`, which straightens (the snake identity); what remains is the cap of `V` between the
two support states, after the first has passed the `V^v` leg of the second, and the naturality of `p` for the product
(`mul_dual`) moves the product inside. So `ψ_j μ_H = μ_b (ψ_j ⊗ ψ_j)` (`psiR_mul`). The cups and caps of the wire are
not passed in this argument, and `p` need not be invertible.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws)

/-- The support state placed in the middle of the cup of `V^v` through the passage `p`:
`A = (p ⊗ 1_V)(1_H ⊗ cup_{V^v})`. -/
def wireA (p : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])) :
    (R.adjoinWire W).OMap [wire, wireDual] [wireDual, wire, wireDual, wire] :=
  ocomp (adjoinWire_laws laws hW) (otensor (adjoinWire_laws laws hW) p (oid (adjoinWire_laws laws hW) [wire]))
    (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire, wireDual])
      (ocup (adjoinWire_laws laws hW) wireDual))

section Core

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- The cap of `V^v` in the inner position: `1_{V^v V V^v} ⊗ cap_{V^v} ⊗ 1_{V V^v V}`. -/
def wireM1 : (R.adjoinWire W).OMap [wireDual, wire, wireDual, wire, wireDual, wire, wireDual, wire]
    [wireDual, wire, wireDual, wire, wireDual, wire] :=
  otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual, wire, wireDual])
    (otensor (adjoinWire_laws laws hW) (ocap (adjoinWire_laws laws hW) wireDual)
      (oid (adjoinWire_laws laws hW) [wire, wireDual, wire]))

/-- The cap of `V` in the middle of six letters: `1_{V^v V} ⊗ cap_V ⊗ 1_{V^v V}`. -/
def wireM2 : (R.adjoinWire W).OMap [wireDual, wire, wireDual, wire, wireDual, wire] [wireDual, wire, wireDual, wire] :=
  otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual, wire])
    (otensor (adjoinWire_laws laws hW) (ocap (adjoinWire_laws laws hW) wire)
      (oid (adjoinWire_laws laws hW) [wireDual, wire]))

/-- The nested cap of `V^v V`: the cap of `V^v` inside the cap of `V`. -/
theorem capWord_pairDV :
    capWord xl [D, V] =
      ocomp xl (u := [D, V, D, V]) (v := [D, V]) (w := []) (ocap xl V)
        (otensor xl (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V]))) := by
  rw [capWord.eq_2, capWord.eq_2, capWord.eq_1]
  refine congrArg₂ (ocomp xl (u := [D, V, D, V]) (v := [D, V]) (w := [])) ?_ (ocast_rfl _)
  refine (ocomp_oid_left xl _ (leftLinear_ocast _ _ (leftLinear_otensor xl _ _))).trans ?_
  refine (ocast_rfl _).trans ?_
  refine (oid_nil_otensor (u := [D, V]) (v := []) xl (otensor xl (ocap xl V) (oid xl []))
    (leftLinear_otensor xl _ _)).trans ?_
  exact (otensor_oid_nil (u := [D, V]) (v := []) xl (ocap xl V) (obimod_ocap _ _).1).trans (ocast_rfl _)

/-- The nested cap of `V^v V` in the middle of two wire words is the cap of `V^v` followed by the cap of `V`. -/
theorem wireM_eq :
    (otensor xl (oid xl [D, V]) (otensor xl (capWord xl [D, V]) (oid xl [D, V])) :
        (R.adjoinWire W).OMap [D, V, D, V, D, V, D, V] [D, V, D, V]) =
      ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
        (wireM2 (laws := laws) hW) (wireM1 (laws := laws) hW) := by
  have hc1 : (R.adjoinWire W).OBimod xl (otensor xl (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V]))) :=
    obimod_otensor (obimod_oid _ _) (obimod_otensor (obimod_ocap _ _) (obimod_oid _ _))
  have e1 : (otensor xl (capWord xl [D, V]) (oid xl [D, V]) :
        (R.adjoinWire W).OMap [D, V, D, V, D, V] [D, V]) =
      ocomp xl (u := [D, V, D, V, D, V]) (v := [D, V, D, V]) (w := [D, V])
        (otensor xl (ocap xl V) (oid xl [D, V]))
        (otensor xl (otensor xl (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V]))) (oid xl [D, V])) :=
    (congrArg (fun z => otensor xl z (oid xl [D, V])) (capWord_pairDV (laws := laws) hW)).trans
      (otensor_ocomp_oid (laws := xl) (u := [D, V, D, V]) (v := [D, V]) (w := []) _ _ hc1 [D, V])
  have e2 : (otensor xl (oid xl [D, V])
        (otensor xl (otensor xl (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V]))) (oid xl [D, V])) :
        (R.adjoinWire W).OMap [D, V, D, V, D, V, D, V] [D, V, D, V, D, V]) = wireM1 (laws := laws) hW := by
    have st2 : HEq (otensor xl (otensor xl (ocap xl D) (oid xl [V])) (oid xl [D, V]))
        (otensor xl (ocap xl D) (oid xl [V, D, V])) :=
      (heq_otensor_assoc (ocap xl D) (oid xl [V]) (oid xl [D, V])).trans
        (heq_otensor rfl rfl rfl rfl (HEq.refl (ocap xl D)) (heq_of_eq (otensor_oid_oid xl [V] [D, V])))
    refine eq_of_heq ((heq_otensor rfl rfl rfl rfl (HEq.refl (oid xl [D, V]))
      (heq_otensor_assoc (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V])) (oid xl [D, V]))).trans
      ((heq_otensor rfl rfl rfl rfl (HEq.refl (oid xl [D, V]))
        (heq_otensor rfl rfl rfl rfl (HEq.refl (oid xl [D])) st2)).trans
      ((heq_otensor_assoc (oid xl [D, V]) (oid xl [D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))).symm.trans
        (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [D, V] [D]))
          (HEq.refl (otensor xl (ocap xl D) (oid xl [V, D, V])))))))
  refine (congrArg (otensor xl (oid xl [D, V])) e1).trans
    ((oid_otensor_ocomp (laws := xl) (u := [D, V, D, V, D, V]) (v := [D, V, D, V]) (w := [D, V]) _ _
      (obimod_otensor (obimod_ocap _ _) (obimod_oid _ _)) [D, V]).trans ?_)
  exact congrArg (ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
    (wireM2 (laws := laws) hW)) e2

variable {hW} in
/-- `A` is a bimodule map when the passage is. -/
theorem obimod_wireA {p : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])}
    (hp : (R.adjoinWire W).OBimod xl p) : (R.adjoinWire W).OBimod xl (wireA (laws := laws) hW p) :=
  obimod_ocomp (obimod_otensor hp (obimod_oid _ _)) (obimod_otensor (obimod_oid _ _) (obimod_ocup _ _))

variable {hW} in
/-- The first factor of `A ⊗ 1` passes, and the cap of `V^v` slides below it. -/
theorem wireM1_pass {p : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])}
    (hp : (R.adjoinWire W).OBimod xl p) :
    ocomp xl (u := [V, D, D, V, D, V, D, V]) (wireM1 (laws := laws) hW)
        (otensor xl (otensor xl p (oid xl [V])) (oid xl [D, V, D, V])) =
      ocomp xl (u := [V, D, D, V, D, V, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V])
        (otensor xl p (oid xl [V, D, V]))
        (otensor xl (oid xl [V, D, D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))) := by
  have hX : (R.adjoinWire W).OBimod xl (otensor xl (ocap xl D) (oid xl [V, D, V])) :=
    obimod_otensor (obimod_ocap _ _) (obimod_oid _ _)
  have e1 : (otensor xl (otensor xl p (oid xl [V])) (oid xl [D, V, D, V]) :
        (R.adjoinWire W).OMap [V, D, D, V, D, V, D, V] [D, V, D, V, D, V, D, V]) =
      otensor xl p (oid xl [V, D, V, D, V]) :=
    eq_of_heq ((heq_otensor_assoc _ _ _).trans
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid xl [V] [D, V, D, V]))))
  have e2 : ocomp xl (wireM1 (laws := laws) hW) (otensor xl p (oid xl [V, D, V, D, V])) =
      (otensor xl p (otensor xl (ocap xl D) (oid xl [V, D, V])) :
        (R.adjoinWire W).OMap [V, D, D, V, D, V, D, V] [D, V, D, V, D, V]) :=
    (otensor_ocomp_obimod xl (oid xl [D, V, D]) _ p (oid xl [V, D, V, D, V]) hp hX).trans
      (congrArg₂ (otensor xl) (ocomp_oid_left xl p hp.1) (ocomp_oid_right xl _))
  have e3 : ocomp xl (u := [V, D, D, V, D, V, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V])
        (otensor xl p (oid xl [V, D, V]))
        (otensor xl (oid xl [V, D, D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))) =
      (otensor xl p (otensor xl (ocap xl D) (oid xl [V, D, V])) :
        (R.adjoinWire W).OMap [V, D, D, V, D, V, D, V] [D, V, D, V, D, V]) :=
    (otensor_ocomp_obimod xl p (oid xl [V, D, V]) (oid xl [V, D, D]) _ (obimod_oid _ _) (obimod_oid _ _)).trans
      (congrArg₂ (otensor xl) (ocomp_oid_right xl p) (ocomp_oid_left xl _ hX.1))
  exact (congrArg (ocomp xl (wireM1 (laws := laws) hW)) e1).trans (e2.trans e3.symm)

variable {hW} in
/-- The zigzag of `V^v`: the cap of `V^v` against the cup of `V^v` placed in front of a wire word. -/
theorem wire_zigzag (hs : R.Snake) :
    ocomp xl (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V]) (w := [V, D, D, V, D, V])
        (otensor xl (oid xl [V, D, D]) (otensor xl (ocap xl D) (oid xl [V, D, V])))
        (otensor xl (otensor xl (oid xl [V, D]) (ocup xl D)) (oid xl [D, V, D, V])) =
      oid xl [V, D, D, V, D, V] := by
  have hsn := adjoinWire_snake hs hW
  have hX : (R.adjoinWire W).OBimod xl (otensor xl (ocap xl D) (oid xl [V, D, V])) :=
    obimod_otensor (obimod_ocap _ _) (obimod_oid _ _)
  have a1 : (otensor xl (otensor xl (oid xl [V, D]) (ocup xl D)) (oid xl [D, V, D, V]) :
        (R.adjoinWire W).OMap [V, D, D, V, D, V] [V, D, D, V, D, V, D, V]) =
      otensor xl (oid xl [V, D]) (otensor xl (otensor xl (ocup xl D) (oid xl [D])) (oid xl [V, D, V])) :=
    eq_of_heq ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl
      ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid xl [D] [V, D, V]).symm)).trans
        (heq_otensor_assoc _ _ _).symm)))
  have a2 : (otensor xl (oid xl [V, D, D]) (otensor xl (ocap xl D) (oid xl [V, D, V])) :
        (R.adjoinWire W).OMap [V, D, D, V, D, V, D, V] [V, D, D, V, D, V]) =
      otensor xl (oid xl [V, D]) (otensor xl (otensor xl (oid xl [D]) (ocap xl D)) (oid xl [V, D, V])) :=
    eq_of_heq ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid xl [V, D] [D]).symm) HEq.rfl).trans
      ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_otensor_assoc _ _ _).symm)))
  have a3 : ocomp xl (u := [D, V, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
        (otensor xl (otensor xl (oid xl [D]) (ocap xl D)) (oid xl [V, D, V]))
        (otensor xl (otensor xl (ocup xl D) (oid xl [D])) (oid xl [V, D, V])) =
      oid xl [D, V, D, V] := by
    refine (otensor_ocomp_oid _ _ (obimod_otensor (obimod_ocup _ _) (obimod_oid _ _)) _).symm.trans ?_
    refine (congrArg (fun z => otensor xl z (oid xl [V, D, V])) (snake_opened xl hsn wireDual)).trans ?_
    exact otensor_oid_oid xl [D] [V, D, V]
  rw [a1, a2]
  refine (oid_otensor_ocomp _ _ (obimod_otensor (obimod_otensor (obimod_oid _ _) (obimod_ocap _ _))
    (obimod_oid _ _)) _).symm.trans ?_
  refine (congrArg (otensor xl (oid xl [V, D])) a3).trans ?_
  exact otensor_oid_oid xl [V, D] [D, V, D, V]

variable {hW} in
/-- **The zigzag straightens**: the inner cap of `V^v` in the middle of `A ⊗ 1` leaves the passage of the first
support state past the `V^v` leg of the second. -/
theorem wireM1_wireA (hs : R.Snake)
    {p : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])}
    (hp : (R.adjoinWire W).OBimod xl p) :
    ocomp xl (u := [V, D, D, V, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
        (wireM1 (laws := laws) hW) (otensor xl (wireA (laws := laws) hW p) (oid xl [D, V, D, V])) =
      otensor xl p (oid xl [V, D, V]) := by
  have hcH : (R.adjoinWire W).OBimod xl (otensor xl (oid xl [V, D]) (ocup xl D)) :=
    obimod_otensor (obimod_oid _ _) (obimod_ocup _ _)
  have e1 : otensor xl (wireA (laws := laws) hW p) (oid xl [D, V, D, V]) =
      ocomp xl (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V]) (w := [D, V, D, V, D, V, D, V])
        (otensor xl (otensor xl p (oid xl [V])) (oid xl [D, V, D, V]))
        (otensor xl (otensor xl (oid xl [V, D]) (ocup xl D)) (oid xl [D, V, D, V])) := by
    exact otensor_ocomp_oid (laws := xl) (u := [V, D]) (v := [V, D, D, V]) (w := [D, V, D, V]) (otensor xl p (oid xl [V])) (otensor xl (oid xl [V, D]) (ocup xl D)) hcH [D, V, D, V]
  have s1 : ocomp xl (u := [V, D, D, V, D, V]) (v := [D, V, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
        (wireM1 (laws := laws) hW)
        (ocomp xl (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V]) (w := [D, V, D, V, D, V, D, V])
          (otensor xl (otensor xl p (oid xl [V])) (oid xl [D, V, D, V]))
          (otensor xl (otensor xl (oid xl [V, D]) (ocup xl D)) (oid xl [D, V, D, V]))) =
      ocomp xl (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
        (ocomp xl (u := [V, D, D, V, D, V, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V])
          (otensor xl p (oid xl [V, D, V]))
          (otensor xl (oid xl [V, D, D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))))
        (otensor xl (otensor xl (oid xl [V, D]) (ocup xl D)) (oid xl [D, V, D, V])) := by
    refine (ocomp_assoc (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V]) (w := [D, V, D, V, D, V, D, V])
      (x := [D, V, D, V, D, V]) xl _ _ _).trans ?_
    exact congrArg (fun z => ocomp xl (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V])
      (w := [D, V, D, V, D, V]) z
      (otensor xl (otensor xl (oid xl [V, D]) (ocup xl D)) (oid xl [D, V, D, V]))) (wireM1_pass hp)
  have s2 : ocomp xl (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V]) (w := [D, V, D, V, D, V])
        (ocomp xl (u := [V, D, D, V, D, V, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V])
          (otensor xl p (oid xl [V, D, V]))
          (otensor xl (oid xl [V, D, D]) (otensor xl (ocap xl D) (oid xl [V, D, V]))))
        (otensor xl (otensor xl (oid xl [V, D]) (ocup xl D)) (oid xl [D, V, D, V])) =
      otensor xl p (oid xl [V, D, V]) := by
    refine (ocomp_assoc (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V, D, V]) (w := [V, D, D, V, D, V])
      (x := [D, V, D, V, D, V]) xl _ _ _).symm.trans ?_
    refine (congrArg (ocomp xl (u := [V, D, D, V, D, V]) (v := [V, D, D, V, D, V]) (w := [D, V, D, V, D, V])
      (otensor xl p (oid xl [V, D, V]))) (wire_zigzag (laws := laws) (hW := hW) hs)).trans ?_
    exact ocomp_oid_right xl _
  exact (congrArg (ocomp xl (u := [V, D, D, V, D, V]) (v := [D, V, D, V, D, V, D, V])
    (w := [D, V, D, V, D, V]) (wireM1 (laws := laws) hW)) e1).trans (s1.trans s2)

end Core

end RecordDatum

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

/-- **The cap of a fused letter read on the wire words** is the nested cap of `V^v V`. -/
theorem cap_isoW :
    ocomp (adjoinWire_laws laws hW) (u := [wireDual, wire, wireDual, wire]) (v := [wemb (R.dual b), wemb b])
        (w := []) (ocap (adjoinWire_laws laws hW) (wemb b))
        (otensor (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) (F.isoWD))
          (oadj (adjoinWire_laws laws hW) F.isoW)) =
      capWord (adjoinWire_laws laws hW) [wireDual, wire] := by
  simp only [isoW, isoWD, ocap, RecordDatum.oadj_ocomplete, capWord_eq, otensor_ocomplete, ocomp_ocomplete]
  refine (ocomp_ocomplete (adjoinWire_laws laws hW) (u := [wireDual, wire, wireDual, wire])
    (v := [wemb (R.dual b), wemb b]) (w := []) _ _).trans ?_
  refine congrArg (ocomplete (adjoinWire_laws laws hW) (u := [wireDual, wire, wireDual, wire]) (v := [])) ?_
  ext u z
  obtain ⟨⟨⟨y1, y2, ⟨⟩⟩, ⟨x1, x2, ⟨⟩⟩⟩, rfl⟩ := (appendEquiv W.xdim [wireDual, wire] [wireDual, wire]).symm.surjective z
  obtain ⟨⟩ := u
  revert y1 y2 x1 x2
  change ∀ (y1 y2 x1 x2 : Fin W.dim),
    (∑ q : Fin (R.letterDim (R.dual b)) × (Fin (R.letterDim b) × Unit), R.cap b () q *
      (R.conj (permMat (L := L) (F.eD) (y1, (y2, ())) (q.1, ())) *
        R.conj (permMat (L := L) F.e (x1, (x2, ())) q.2))) =
      (1 : Matrix Unit Unit L.K) () () * W.cap () (y1, (x2, ())) * W.capDual () (y2, (x1, ()))
  intro y1 y2 x1 x2
  have hc0 : R.conj 0 = 0 := map_zero _
  have hc1 : R.conj 1 = 1 := map_one _
  set j := (F.eD).symm (y1, (y2, ())) with hj
  set i := F.e.symm (x1, (x2, ())) with hi
  have h1 : F.eD (j.1, ()) = (y1, (y2, ())) := Equiv.apply_symm_apply _ _
  have h2 : F.e (i.1, ()) = (x1, (x2, ())) := Equiv.apply_symm_apply _ _
  refine (Fintype.sum_eq_single (j.1, (i.1, ())) ?_).trans ?_
  · rintro ⟨q1, q2, ⟨⟩⟩ hq
    by_cases e1 : (y1, (y2, ())) = F.eD (q1, ())
    · by_cases e2 : (x1, (x2, ())) = F.e (q2, ())
      · exfalso
        apply hq
        have a1 : (q1, ()) = j := ((Equiv.symm_apply_eq _).mpr e1).symm
        have a2 : (q2, ()) = i := ((Equiv.symm_apply_eq _).mpr e2).symm
        rw [← a1, ← a2]
      · have k : R.conj (permMat (L := L) F.e (x1, (x2, ())) (q2, ())) = 0 :=
          (congrArg R.conj (ite_eq_right_of_eq_false _ _ (eq_false e2) :
            permMat (L := L) F.e (x1, (x2, ())) (q2, ()) = 0)).trans hc0
        exact (congrArg (fun t => R.cap b () (q1, (q2, ())) * t)
          ((congrArg (fun t => R.conj (permMat (L := L) (F.eD) (y1, (y2, ())) (q1, ())) * t)
            k).trans (mul_zero _))).trans (mul_zero _)
    · have k : R.conj (permMat (L := L) (F.eD) (y1, (y2, ())) (q1, ())) = 0 :=
        (congrArg R.conj (ite_eq_right_of_eq_false _ _ (eq_false e1) :
          permMat (L := L) (F.eD) (y1, (y2, ())) (q1, ()) = 0)).trans hc0
      exact (congrArg (fun t => R.cap b () (q1, (q2, ())) * t)
        ((congrArg (fun t => t * R.conj (permMat (L := L) F.e (x1, (x2, ())) (q2, ())))
          k).trans (zero_mul _))).trans (mul_zero _)
  · have k1 : R.conj (permMat (L := L) (F.eD) (y1, (y2, ())) (j.1, ())) = 1 :=
      (congrArg R.conj (ite_eq_left_of_eq_true _ _ (eq_true h1.symm) :
        permMat (L := L) (F.eD) (y1, (y2, ())) (j.1, ()) = 1)).trans hc1
    have k2 : R.conj (permMat (L := L) F.e (x1, (x2, ())) (i.1, ())) = 1 :=
      (congrArg R.conj (ite_eq_left_of_eq_true _ _ (eq_true h2.symm) :
        permMat (L := L) F.e (x1, (x2, ())) (i.1, ()) = 1)).trans hc1
    refine (congrArg (fun t => R.cap b () (j.1, (i.1, ())) * t) (congrArg₂ (· * ·) k1 k2)).trans ?_
    refine ((congrArg (fun t => R.cap b () (j.1, (i.1, ())) * t) (mul_one 1)).trans (mul_one _)).trans ?_
    refine (F.cap i.1 j.1).trans ?_
    exact (congrArg₂ ((R.adjoinWire W).capMat [wireDual, wire]) h1 h2).trans rfl

section Product

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- **The product of `[b, b^v]` read on the wire words**: through the adjoints of the identifications, the product
of the letter algebra of `b` is the nested cap of `V^v V` in the middle. -/
theorem physMul_isoW :
    ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (w := [wemb b, wemb (R.dual b)]) (physMul xl (wemb b))
        (otensor xl (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))
          (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))) =
      ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
        (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))
        (ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [D, V, D, V, D, V]) (w := [D, V, D, V])
          (wireM2 (laws := laws) hW) (wireM1 (laws := laws) hW)) := by
  have hib : (R.adjoinWire W).OBimod xl (oadj xl F.isoW) := obimod_oadj _ F.isoW_bimod
  have hibd : (R.adjoinWire W).OBimod xl (oadj xl (F.isoWD)) := obimod_oadj _ (F.isoWD_bimod)
  have hK : (R.adjoinWire W).OBimod xl (capWord xl [D, V]) := obimod_capWord _ _
  have s0 : physMul xl (wemb b) =
      otensor xl (oid xl [wemb b]) (otensor xl (ocap xl (wemb b)) (oid xl [wemb (R.dual b)])) :=
    (otensor_cap_eq_physMul xl (wemb b)).symm
  have s1 : (otensor xl (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))
        (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))) :
        (R.adjoinWire W).OMap [D, V, D, V, D, V, D, V] [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) =
      otensor xl (oadj xl F.isoW)
        (otensor xl (otensor xl (oadj xl (F.isoWD)) (oadj xl F.isoW)) (oadj xl (F.isoWD))) :=
    eq_of_heq ((heq_otensor_assoc (oadj xl F.isoW) (oadj xl (F.isoWD))
      (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))).trans
      (heq_otensor rfl rfl rfl rfl (HEq.refl (oadj xl F.isoW))
        (heq_otensor_assoc (oadj xl (F.isoWD)) (oadj xl F.isoW) (oadj xl (F.isoWD))).symm))
  have s2 : ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)])
        (w := [wemb b, wemb (R.dual b)])
        (otensor xl (oid xl [wemb b]) (otensor xl (ocap xl (wemb b)) (oid xl [wemb (R.dual b)])))
        (otensor xl (oadj xl F.isoW)
          (otensor xl (otensor xl (oadj xl (F.isoWD)) (oadj xl F.isoW)) (oadj xl (F.isoWD)))) =
      otensor xl (oadj xl F.isoW)
        (ocomp xl (u := [D, V, D, V, D, V]) (v := [wemb (R.dual b), wemb b, wemb (R.dual b)])
          (w := [wemb (R.dual b)])
          (otensor xl (ocap xl (wemb b)) (oid xl [wemb (R.dual b)]))
          (otensor xl (otensor xl (oadj xl (F.isoWD)) (oadj xl F.isoW)) (oadj xl (F.isoWD)))) :=
    (otensor_ocomp_obimod (u := [D, V]) (v := [wemb b]) (w := [wemb b]) (u' := [D, V, D, V, D, V])
      (v' := [wemb (R.dual b), wemb b, wemb (R.dual b)]) (w' := [wemb (R.dual b)]) xl
      (oid xl [wemb b]) (otensor xl (ocap xl (wemb b)) (oid xl [wemb (R.dual b)])) (oadj xl F.isoW)
      (otensor xl (otensor xl (oadj xl (F.isoWD)) (oadj xl F.isoW)) (oadj xl (F.isoWD)))
      hib (obimod_otensor (obimod_ocap _ _) (obimod_oid _ _))).trans
      (congrArg (fun z => otensor xl z _) (ocomp_oid_left xl _ hib.1))
  have s3 : ocomp xl (u := [D, V, D, V, D, V]) (v := [wemb (R.dual b), wemb b, wemb (R.dual b)])
        (w := [wemb (R.dual b)])
        (otensor xl (ocap xl (wemb b)) (oid xl [wemb (R.dual b)]))
        (otensor xl (otensor xl (oadj xl (F.isoWD)) (oadj xl F.isoW)) (oadj xl (F.isoWD))) =
      (otensor xl (capWord xl [D, V]) (oadj xl (F.isoWD)) :
        (R.adjoinWire W).OMap [D, V, D, V, D, V] [wemb (R.dual b)]) :=
    (otensor_ocomp_obimod (u := [D, V, D, V]) (v := [wemb (R.dual b), wemb b]) (w := []) (u' := [D, V])
      (v' := [wemb (R.dual b)]) (w' := [wemb (R.dual b)]) xl
      (ocap xl (wemb b)) (oid xl [wemb (R.dual b)])
      (otensor xl (oadj xl (F.isoWD)) (oadj xl F.isoW)) (oadj xl (F.isoWD))
      (obimod_otensor hibd hib) (obimod_oid _ _)).trans
      (congrArg₂ (otensor xl) F.cap_isoW (ocomp_oid_left xl _ hibd.1))
  have s4 : (otensor xl (capWord xl [D, V]) (oadj xl (F.isoWD)) :
        (R.adjoinWire W).OMap [D, V, D, V, D, V] [wemb (R.dual b)]) =
      ocomp xl (u := [D, V, D, V, D, V]) (v := [D, V]) (w := [wemb (R.dual b)]) (oadj xl (F.isoWD))
        (otensor xl (capWord xl [D, V]) (oid xl [D, V])) := by
    refine Eq.symm ((congrArg (fun z => ocomp xl (u := [D, V, D, V, D, V]) (v := [D, V])
      (w := [wemb (R.dual b)]) z (otensor xl (capWord xl [D, V]) (oid xl [D, V])))
      (oid_nil_otensor (u := [D, V]) (v := [wemb (R.dual b)]) xl _ hibd.1).symm).trans ?_)
    exact (otensor_ocomp_obimod (u := [D, V, D, V]) (v := []) (w := []) (u' := [D, V]) (v' := [D, V])
      (w' := [wemb (R.dual b)]) xl (oid xl []) (oadj xl (F.isoWD)) (capWord xl [D, V]) (oid xl [D, V])
      hK hibd).trans (congrArg₂ (otensor xl) (ocomp_oid_left xl _ hK.1) (ocomp_oid_right xl _))
  have s5 : ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
        (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))
        (otensor xl (oid xl [D, V]) (otensor xl (capWord xl [D, V]) (oid xl [D, V]))) =
      otensor xl (oadj xl F.isoW)
        (ocomp xl (u := [D, V, D, V, D, V]) (v := [D, V]) (w := [wemb (R.dual b)]) (oadj xl (F.isoWD))
          (otensor xl (capWord xl [D, V]) (oid xl [D, V]))) :=
    (otensor_ocomp_obimod (u := [D, V]) (v := [D, V]) (w := [wemb b]) (u' := [D, V, D, V, D, V]) (v' := [D, V])
      (w' := [wemb (R.dual b)]) xl (oadj xl F.isoW) (oadj xl (F.isoWD)) (oid xl [D, V])
      (otensor xl (capWord xl [D, V]) (oid xl [D, V])) (obimod_oid _ _) hibd).trans
      (congrArg (fun z => otensor xl z _) (ocomp_oid_right xl _))
  refine (congrArg₂ (ocomp xl (u := [D, V, D, V, D, V, D, V])
    (v := [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]) (w := [wemb b, wemb (R.dual b)])) s0 s1).trans ?_
  refine (s2.trans ((congrArg (otensor xl (oadj xl F.isoW)) (s3.trans s4)).trans s5.symm)).trans ?_
  exact congrArg (ocomp xl (u := [D, V, D, V, D, V, D, V]) (v := [D, V, D, V]) (w := [wemb b, wemb (R.dual b)])
    (otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD)))) (wireM_eq (laws := laws) hW)

end Product

end FusedCoordsAt

end SymPlGH.Evaluation.Odd.Record
