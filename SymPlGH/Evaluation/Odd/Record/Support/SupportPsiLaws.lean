module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFused
public import SymPlGH.Evaluation.Odd.Record.PassageWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The map ψ of the right support at a fused datum: the unit law

See Section 15.

At a fused letter (`FusedCoordsAt` at `b`), `psiR p : [V, V^v] → [b, b^v]` places a state of the support letter in the
middle of the nested cup of `V^v` through the supplied passage `p` of the support letter past `V^v`, then carries it
to `[b, b^v]` by the adjoints of the identifications. When `p` passes the cup of `V` (`p (cup_V ⊗ 1) = 1 ⊗ cup_V`, the
form of `pass_cup`), `ψ` carries the unit of the support letter to the unit of the letter algebra (`psiR_unit`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace FusedCoords

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}

/-- The dual cup word `[wireDual, dual wireDual]` is `([wireDual] ++ []) ++ [wire]`. -/
theorem cupD_eq (W : R.WireLetters) :
    ([wireDual, (R.adjoinWire W).dual wireDual] : List (Fin (R.letters + 2))) = ([wireDual] ++ []) ++ [wire] := rfl

/-- The pair product word `([wireDual] ++ [wire, dual wire]) ++ [wire]` is `[wireDual, wire] ++
    [wireDual, wire]`. -/
theorem pairM_eq (W : R.WireLetters) :
    (([wireDual] ++ [wire, (R.adjoinWire W).dual wire]) ++ [wire] : List (Fin (R.letters + 2))) =
      [wireDual, wire] ++ [wireDual, wire] := rfl

/-- The nested cup of `V^v V` as the cup of `V` inside the cup of `V^v`. -/
theorem cupWord_pair :
    ocast (R.adjoinWire W) rfl (pairM_eq W) (ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual])
            (ocup (adjoinWire_laws laws hW) wire)) (oid (adjoinWire_laws laws hW) [wire]))
        (ocast (R.adjoinWire W) rfl (cupD_eq W) (ocup (adjoinWire_laws laws hW) wireDual))) =
      ocast (R.adjoinWire W) rfl (pairR_eq W) (cupWord (adjoinWire_laws laws hW) [wireDual, wire]) := by
  simp only [ocup, cupWord_eq, oid_eq_ocomplete, otensor_ocomplete, ocast_ocomplete, ocomp_ocomplete]
  congr 1
  ext x j
  obtain ⟨⟨⟨y1, y2, ⟨⟩⟩, ⟨z1, z2, ⟨⟩⟩⟩, rfl⟩ :=
    (appendEquiv W.xdim [wireDual, wire] [wireDual, wire]).symm.surjective x
  revert y1 y2 z1 z2
  change ∀ (y1 y2 z1 z2 : Fin W.dim), (∑ k : Fin W.dim × (Fin W.dim × Unit),
      ((1 : Matrix (Fin W.dim × Unit) (Fin W.dim × Unit) L.K) (y1, ()) (k.1, ()) * W.cup (y2, (z1, ())) ()) *
        (1 : Matrix (Fin W.dim × Unit) (Fin W.dim × Unit) L.K) (z2, ()) (k.2.1, ()) * W.cupDual k ()) =
    W.cupDual (y1, (z2, ())) () * (W.cup (y2, (z1, ())) () * (1 : Matrix Unit Unit L.K) () ())
  intro y1 y2 z1 z2
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply, Prod.mk.injEq, and_true, ite_mul,
    one_mul, zero_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_eq_single y1 (fun x hx => by simp [Prod.ext_iff, Ne.symm hx])]
  rw [Fintype.sum_eq_single z2 (fun x hx => by simp [Prod.ext_iff, Ne.symm hx])]
  simp only [ite_true, mul_one]
  ring

end FusedCoords

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

/-- **The map ψ of the right support** at a fused datum. -/
def psiR (p : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual]))
    : (R.adjoinWire W).OMap [wire, wireDual] ([wemb b] ++ [wemb (R.dual b)]) :=
  ocomp (adjoinWire_laws laws hW)
    (otensor (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) F.isoW)
      (oadj (adjoinWire_laws laws hW) F.isoWD) :
      (R.adjoinWire W).OMap ([wireDual, wire] ++ [wireDual, wire]) ([wemb b] ++ [wemb (R.dual b)]))
    (ocomp (adjoinWire_laws laws hW) (otensor (adjoinWire_laws laws hW) p (oid (adjoinWire_laws laws hW) [wire]) :
      (R.adjoinWire W).OMap (([wire, wireDual] ++ [wireDual]) ++ [wire])
        (([wireDual] ++ [wire, wireDual]) ++ [wire]))
      (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wire, wireDual])
        (ocup (adjoinWire_laws laws hW) wireDual) :
        (R.adjoinWire W).OMap [wire, wireDual] (([wire, wireDual] ++ [wireDual]) ++ [wire])))

/-- **The unit law of ψ_j**: when the supplied passage `p` of the support letter past `V^v` passes the cup of `V`,
`ψ_j` carries the unit of the support letter (the cup of `V`) to the unit of the letter algebra (the cup of `b`). -/
theorem psiR_unit (p : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual]))
    (hp : ocomp (adjoinWire_laws laws hW) p
        (otensor (adjoinWire_laws laws hW) (ocup (adjoinWire_laws laws hW) wire)
          (oid (adjoinWire_laws laws hW) [wireDual])) =
      otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [wireDual])
        (ocup (adjoinWire_laws laws hW) wire)) :
    ocomp (adjoinWire_laws laws hW) (F.psiR p) (ocup (adjoinWire_laws laws hW) wire) =
      ocast (R.adjoinWire W) rfl (pairT_eq W b) (ocup (adjoinWire_laws laws hW) (wemb b)) := by
  set xl := adjoinWire_laws laws hW
  set cw : (R.adjoinWire W).OMap [] [wire, wireDual] := ocup xl (wire : Fin (R.letters + 2))
  set cd : (R.adjoinWire W).OMap [] [wireDual, wire] := ocup xl (wireDual : Fin (R.letters + 2))
  have bw : (R.adjoinWire W).OBimod xl cw := obimod_ocup _ _
  have bd : (R.adjoinWire W).OBimod xl cd := obimod_ocup _ _
  -- (a) the two cups side by side
  have e0 : otensor xl cw (oid xl []) = cw := (otensor_oid_nil _ _ bw.1).trans rfl
  have ea : ocomp xl (otensor xl (oid xl [wire, wireDual]) cd) cw = otensor xl cw cd :=
    (congrArg (ocomp xl (otensor xl (oid xl [wire, wireDual]) cd)) e0.symm).trans
      ((otensor_ocomp_obimod _ _ _ _ _ bw bd).trans (by rw [ocomp_oid_left _ _ bw.1, ocomp_oid_right]))
  -- (b), (c) the cup of `V` outside the cup of `V^v`
  have eb : otensor xl cw cd = ocomp xl (otensor xl cw (oid xl [wireDual, wire])) cd := by
    have h := otensor_ocomp_obimod xl cw (oid xl [wireDual, wire]) (oid xl []) cd (obimod_oid _ _)
      (obimod_oid _ _)
    rw [ocomp_oid_right, ocomp_oid_left _ _ bd.1, oid_nil_otensor _ _ bd.1] at h
    exact h.symm
  -- (d) reassociation
  have ed : otensor xl cw (oid xl [wireDual, wire]) =
      otensor xl (otensor xl cw (oid xl [wireDual])) (oid xl [wire]) := by
    rw [otensor_assoc, otensor_oid_oid]
    rfl
  -- (e) the passage of the cup of `V`
  have ee : ocomp xl (otensor xl p (oid xl [wire]))
      (otensor xl (otensor xl cw (oid xl [wireDual])) (oid xl [wire])) =
      otensor xl (otensor xl (oid xl [wireDual]) cw) (oid xl [wire]) := by
    rw [otensor_ocomp_obimod _ _ _ _ _ (obimod_otensor bw (obimod_oid _ _)) (obimod_oid _ _), hp,
      ocomp_oid_left _ _ (obimod_oid _ _).1]
    exact rfl
  have key : ocomp xl (otensor xl p (oid xl [wire]))
      (ocomp xl (otensor xl (oid xl [wire, wireDual]) cd :
        (R.adjoinWire W).OMap [wire, wireDual] (([wire, wireDual] ++ [wireDual]) ++ [wire])) cw) =
      ocast (R.adjoinWire W) rfl (FusedCoords.pairM_eq W) (ocomp xl
        (otensor xl (otensor xl (oid xl [wireDual]) cw) (oid xl [wire]))
        (ocast (R.adjoinWire W) rfl (FusedCoords.cupD_eq W) cd)) := by
    rw [ea, eb, ed, ocomp_assoc, ee]
    rfl
  have hc := F.ocup_eq.symm
  rw [← FusedCoords.cupWord_pair (laws := laws) (W := W) (hW := hW)] at hc
  unfold psiR
  refine ((ocomp_assoc xl _ _ _).symm.trans ?_).trans hc
  exact congrArg _ ((ocomp_assoc xl _ _ _).symm.trans key)

end FusedCoordsAt

end SymPlGH.Evaluation.Odd.Record
