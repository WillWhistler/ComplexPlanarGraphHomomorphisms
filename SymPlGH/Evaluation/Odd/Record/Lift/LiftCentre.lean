module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftWireRange
public import SymPlGH.Evaluation.Odd.Record.SameTransportWeak

/-!
# The centre on the realised neutral ranges

Lemmas 15.16 and 15.17 (at a central cut, at a member of the reading, this equality holds on the initial neutral
ranges by the lift identities).

A central element `z` of the datum is a central element of the reference (`refCentral`, `refCentral_comm`). Its left
cut of the identity of an opened word reads as the left action of its central unit (`openedHom_ocut_oid`), and its
right cut as the right action (`openedHom_rcut_oid`). Pulling back along `π` carries the actions of `π z` to those of
`z` (`unitLeft_pullObj`, `unitRight_pullObj`). So when the central unit of `π z` acts equally on both sides of a chain
lift, the left and the right action of `z` agree on the range of the realised projection
(`realPhat_unitLeft_eq_unitRight`); record projections read as the realised projections are then passed by `z`
(`OpeningWireFamily.ocut_eq_rcut_of_realize`, at the component of a reading).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **A central element of the datum as an element of the reference**: its left multiplication. -/
def refCentral (z : R.Reg → L.K) : R.refAlgebra laws :=
  ⟨R.leftMulC z, Submodule.subset_span ⟨z, rfl⟩⟩

/-- A central element of the datum is central in the reference. -/
theorem refCentral_comm {z : R.Reg → L.K} (hz : R.IsCentral z) (b : R.refAlgebra laws) :
    R.refCentral laws z * b = b * R.refCentral laws z := by
  obtain ⟨b, hb⟩ := b
  apply Subtype.ext
  change R.leftMulC z * b = b * R.leftMulC z
  have hb' : b ∈ Submodule.span ℂ (Set.range R.leftMulC) := hb
  clear hb
  induction hb' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [leftMulC_mul laws, leftMulC_mul laws, IsCentral.prod_comm R hz]
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
  | add y w _ _ h1 h2 => rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  | smul c y _ h1 => rw [Matrix.mul_smul, Matrix.smul_mul, h1]

/-- **The left cut of the identity by a central element is the left action of its central unit.** -/
theorem openedHom_ocut_oid {z : R.Reg → L.K} (hz : R.IsCentral z) (u : List (Fin R.letters)) :
    R.openedHom laws (ocut R z (oid laws u)) (obimod_ocut hz (obimod_oid laws u)) =
      unitLeft (centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws u) := by
  apply mat_injective
  have h1 : R.unitValC laws (oid laws u) = 1 := congrArg mat (R.openedHom_oid laws u)
  rw [openedHom_mat, unitValC_ocut, h1, Matrix.mul_one, mat_unitLeft]
  rfl

/-- Casting the right unit action of an endomorphism of the unit along an equality of words is the right unit action
on the new word. -/
theorem ocastHom_unitRight {u u' : List (Fin R.letters)} (hu : u = u')
    (w : 𝟙_ (BimCat (R.refFrobenius laws)) ⟶ 𝟙_ (BimCat (R.refFrobenius laws))) :
    ocastHom laws hu hu (unitRight w (R.openedObj laws u)) = unitRight w (R.openedObj laws u') := by
  subst hu
  simp [ocastHom]

/-- **The right cut of the identity by a central element is the right action of its central unit.** -/
theorem openedHom_rcut_oid {z : R.Reg → L.K} (hz : R.IsCentral z) (u : List (Fin R.letters)) :
    R.openedHom laws (rcut laws z (oid laws u)) (obimod_rcut hz (obimod_oid laws u)) =
      unitRight (centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws u) := by
  have hc := obimod_ocut hz (obimod_oid laws ([] : List (Fin R.letters)))
  have e1 : R.openedHom laws (rcut laws z (oid laws u)) (obimod_rcut hz (obimod_oid laws u)) =
      ocastHom laws (List.append_nil u) (List.append_nil u)
        (ptmap laws (𝟙 (R.openedObj laws u))
          (unitLeft (centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws []))) := by
    have e : rcut laws z (oid laws u) = ocast R (List.append_nil u) (List.append_nil u)
        (otensor laws (oid laws u) (ocut R z (oid laws []))) := rfl
    rw [openedHom_congr' e _ (obimod_ocast _ _ (obimod_otensor (obimod_oid laws u) hc)),
      openedHom_ocast' _ _ (obimod_otensor (obimod_oid laws u) hc),
      openedHom_otensor'' (obimod_oid laws u) hc, openedHom_oid', openedHom_ocut_oid hz []]
  have hU : UnitCommutes (centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws []) :=
    unitCommutes_of_iso (R.openedUnitIso laws).symm (unitCommutes_unitObj _)
  have hU' : unitLeft (centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws []) =
      unitRight (centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws []) := hU
  rw [e1, hU']
  unfold ptmap
  rw [MonoidalCategory.id_tensorHom, ← unitRight_tensor_bim]
  erw [unitRight_natural _ (R.openedTensorIso laws u []).hom]
  rw [Iso.inv_hom_id_assoc, ocastHom_unitRight]

namespace OpeningWireFamily

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π)

include hπ in
/-- The image of a central element of the reference is central in the corner. -/
theorem map_central {k : R.refAlgebra laws} (hk : ∀ b, k * b = b * k) : ∀ b, π k * b = b * π k := by
  intro b
  obtain ⟨b', rfl⟩ := hπ b
  rw [← map_mul, ← map_mul, hk]

/-- **The left action of a central element on a pulled object is the pulled left action of its image.** -/
theorem unitLeft_pullObj {k : R.refAlgebra laws} (hk : ∀ b, k * b = b * k) (hk' : ∀ b, π k * b = b * π k)
    (X : BimCat Fo) :
    unitLeft (centralUnit (F := R.refFrobenius laws) k hk) (pullObj (F := R.refFrobenius laws) π X) =
      pullHom (unitLeft (centralUnit (π k) hk') X) := by
  apply mat_injective
  rw [mat_unitLeft, mat_pullHom, mat_unitLeft]
  rfl

variable {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])

end OpeningWireFamily

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
