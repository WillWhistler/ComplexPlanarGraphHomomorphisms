module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumAlgebra
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoops

/-!
# The vacuum of a cut as a Frobenius algebra of the symmetric family (Lemma 15.17, Lemma 15.16)

Lemma 15.17 (`C_0 = B := D_0 ⊗_τ A_0`, special with the product `μ` and
the unit `ι`; the total-zero words of the two position groups in the symmetric family),
Lemma 15.16 (the twisted tensor product of two special algebras is special).

In a symmetric monoidal dagger category with a unitary symmetry, the symmetry passes the products and units of
every two Frobenius algebras (`twistPassage_braiding`: naturality and the hexagon). So the twisted product of the
two strand vacua through the symmetry of the symmetric family is a special dagger Frobenius algebra
(`VacuumCrossings.vacuumAlgebra`): the vacuum `B = D_0 ⊗_τ A_0` of the cut, the twist `τ` of the two vacuum ranges
being the symmetry of the family (Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

section Braided

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

/-- **The symmetry passes the products and the units of two Frobenius algebras** (naturality and the hexagon). -/
theorem twistPassage_braiding (hu : ∀ X Y : S, e.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (AR AL : FrobeniusAlgebra e) : TwistPassage AR AL (β_ AL.obj AR.obj).hom where
  unitary := by rw [hu]; exact Iso.inv_hom_id _
  unitary' := by rw [hu]; exact Iso.hom_inv_id _
  natR := by
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
  natL' := by
    rw [hu, ← SymmetricCategory.braiding_swap_eq_inv_braiding, BraidedCategory.braiding_naturality_right,
      BraidedCategory.braiding_tensor_right_hom]
  unitR := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
  unitL' := by
    rw [hu, ← SymmetricCategory.braiding_swap_eq_inv_braiding, BraidedCategory.braiding_naturality_right,
      braiding_tensorUnit_right]

/-- **The twisted product of two Frobenius algebras through the symmetry** (Lemma 15.16). -/
def braidedProduct (hu : ∀ X Y : S, e.adjoint (β_ X Y).hom = (β_ X Y).inv) (AR AL : FrobeniusAlgebra e) :
    FrobeniusAlgebra e where
  obj := AR.obj ⊗ AL.obj
  mul := twistedMul AR AL (β_ AL.obj AR.obj).hom
  unit := twistedUnit AR AL
  mul_assoc := ((twistPassage_braiding hu AR AL).laws).1
  unit_mul := ((twistPassage_braiding hu AR AL).laws).2.1
  mul_unit := ((twistPassage_braiding hu AR AL).laws).2.2.1
  special := ((twistPassage_braiding hu AR AL).laws).2.2.2.1
  frobenius := ((twistPassage_braiding hu AR AL).laws).2.2.2.2

/-- **The symmetry of a Frobenius algebra as its self-passage** (Lemma 15.17): unitary and
self-adjoint (the symmetry is involutive), natural for the product (naturality and the hexagon) and the unit,
and braided (Yang–Baxter). -/
def symmetricPassage (hu : ∀ X Y : S, e.adjoint (β_ X Y).hom = (β_ X Y).inv) (A : FrobeniusAlgebra e) :
    VacuumPassage e where
  toFrobeniusAlgebra := A
  self :=
    { map := (β_ A.obj A.obj).hom
      unitary_left := by rw [hu]; exact Iso.hom_inv_id _
      unitary_right := by rw [hu]; exact Iso.inv_hom_id _ }
  self_adjoint := by
    change e.adjoint (β_ A.obj A.obj).hom = (β_ A.obj A.obj).hom
    rw [hu, ← SymmetricCategory.braiding_swap_eq_inv_braiding]
  self_mul := by
    change (A.mul ▷ A.obj) ≫ (β_ A.obj A.obj).hom = (α_ A.obj A.obj A.obj).hom ≫
      (A.obj ◁ (β_ A.obj A.obj).hom) ≫ (α_ A.obj A.obj A.obj).inv ≫ ((β_ A.obj A.obj).hom ▷ A.obj) ≫
        (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul)
    rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc]
  self_unit := by
    change (λ_ A.obj).inv ≫ (A.unit ▷ A.obj) ≫ (β_ A.obj A.obj).hom = (ρ_ A.obj).inv ≫ (A.obj ◁ A.unit)
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc,
      Iso.inv_hom_id_assoc]
  self_braid := by
    have h := congrArg ((α_ A.obj A.obj A.obj).hom ≫ ·) (BraidedCategory.yang_baxter A.obj A.obj A.obj)
    simpa only [Iso.hom_inv_id_assoc, Category.assoc] using h

end Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K) (rows : ∀ X : C, D.toComplexDagger.RowState X)
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- **The vacuum of a cut** (Lemma 15.17, Lemma 15.16): the twisted product `D_0 ⊗_τ A_0` of the two strand
vacua through the symmetry of the family, a special dagger Frobenius algebra of the symmetric family. -/
def vacuumAlgebra :
    FrobeniusAlgebra (DaggerKaroubi.monoidalDagger (centralDagger Cr.detectorRanges.tcRangeCentralLetters)) :=
  braidedProduct (range_braiding_unitary _ central_braiding_unitary) (Cr.vacuumLetterAlgebra rows fin true)
    (Cr.vacuumLetterAlgebra rows fin false)

/-- **The vacuum of a cut with its self-passage** (Lemma 15.17): the symmetry of the symmetric family
restricted to the vacuum. -/
def vacuumPassage :
    VacuumPassage (DaggerKaroubi.monoidalDagger (centralDagger Cr.detectorRanges.tcRangeCentralLetters)) :=
  symmetricPassage (range_braiding_unitary _ central_braiding_unitary) (Cr.vacuumAlgebra rows fin)

end VacuumCrossings

end SymPlGH.Evaluation.Odd.Fine
