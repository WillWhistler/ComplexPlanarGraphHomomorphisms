module

public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra
public import SymPlGH.Evaluation.Odd.Chains.MoritaTransport

/-!
# The descended probe is a special dagger Frobenius algebra (Lemma 15.16)

See Lemma 15.16 and its proof (`P` carries the special dagger Frobenius structure transported from `D`: the
product of `P` is defined by `1_M ⊗ m_P := χ (m_D ⊗ 1_M)(1_D ⊗ χ^*)(χ^* ⊗ 1_P)`, and the structure maps are special
and dagger Frobenius, as those of `D` are).

The Morita factor `χ : D ⊗ M ⟶ M ⊗ P` is a unitary dictionary (`MoritaTransport.lean`) in which the
product of `D` corresponds to `m_P` (`FrobeniusProbe.rel_mul`) and the unit of `D` to `η_P`
(`FrobeniusProbe.rel_unit`). Each remaining law of `P` is the corresponding law of `D` read through
the dictionary; uniqueness of corresponding maps uses the cancellation of the wire
(`EndAlgebra.whiskerLeft_injective`). The result is `FrobeniusProbe.toFrobeniusP'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

namespace FrobeniusProbe

open MoritaDict

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The map `chiL` of the descended probe is a unitary Morita dictionary. -/
theorem chiL_dictUnitary : MoritaDict.Unitary d X.chiL := X.chiL_unitary

/-- **The product of `D` corresponds to the product of `P`** across `χ`. -/
theorem rel_mul (he : A.EvNorm) : Rel (tens X.chiL X.chiL) X.chiL X.DF.mul X.mulP := by
  unfold Rel
  rw [X.whiskerLeft_mulPL he]
  have cc := X.chiL_unitary.1
  have c1 : (X.chiL ▷ X.P) ≫ (d.adjoint X.chiL ▷ X.P) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, cc, MonoidalCategory.id_whiskerRight]
  have c2 : (X.DF.obj ◁ X.chiL) ≫ (X.DF.obj ◁ d.adjoint X.chiL) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, cc, MonoidalCategory.whiskerLeft_id]
  unfold mulPhiL tens
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% c1, Iso.inv_hom_id_assoc,
    reassoc_of% c2]

/-- **The unit of `D` corresponds to the unit of `P`** across `χ`. -/
theorem rel_unit (he : A.EvNorm) : Rel (unitDict A.M) X.chiL X.DF.unit X.unitP := by
  unfold Rel
  rw [X.whiskerLeft_unitPL he]
  unfold unitPhiL unitDict
  simp

/-- **The right unit law of `P`.** -/
theorem mulProgram_unit (he : A.EvNorm) : (ρ_ X.P).inv ≫ (X.P ◁ X.unitP) ≫ X.mulP = 𝟙 X.P := by
  have H := (Rel.rightUnitor_inv X.chiL).comp (((X.rel_unit he).whiskerLeft X.chiL).comp
    (X.rel_mul he))
  exact Rel.eq_of_eq X.chiL_dictUnitary (A.whiskerLeft_injective he) H (Rel.id X.chiL) X.DF.mul_unit

/-- **Associativity of `P`.** -/
theorem mulProgram_assoc (he : A.EvNorm) :
    (X.mulP ▷ X.P) ≫ X.mulP = (α_ X.P X.P X.P).hom ≫ (X.P ◁ X.mulP) ≫ X.mulP := by
  have H1 := ((X.rel_mul he).whiskerRight X.chiL).comp (X.rel_mul he)
  have H2 := (Rel.assoc X.chiL X.chiL X.chiL).comp (((X.rel_mul he).whiskerLeft X.chiL).comp
    (X.rel_mul he))
  have U := tens_unitary (tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary) X.chiL_dictUnitary
  exact Rel.eq_of_eq U (A.whiskerLeft_injective he) H1 H2 X.DF.mul_assoc

/-- **The Frobenius law of `P`.** -/
theorem frobenius_p (he : A.EvNorm) :
    (X.P ◁ d.adjoint X.mulP) ≫ (α_ X.P X.P X.P).inv ≫ (X.mulP ▷ X.P) =
      X.mulP ≫ d.adjoint X.mulP := by
  have U2 := tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary
  have Hc := (X.rel_mul he).adjoint U2 X.chiL_dictUnitary
  have H1 := (Hc.whiskerLeft X.chiL).comp ((Rel.assoc_inv X.chiL X.chiL X.chiL).comp
    ((X.rel_mul he).whiskerRight X.chiL))
  have H2 := (X.rel_mul he).comp Hc
  exact Rel.eq_of_eq U2 (A.whiskerLeft_injective he) H1 H2 X.DF.frobenius

/-- **The descended probe `P` as a special dagger Frobenius algebra** (Lemma 15.16). -/
def toFrobeniusP' (he : A.EvNorm) : FrobeniusAlgebra d :=
  X.toFrobeniusP he (X.mulProgram_unit he) (X.mulProgram_assoc he) (X.frobenius_p he)

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
