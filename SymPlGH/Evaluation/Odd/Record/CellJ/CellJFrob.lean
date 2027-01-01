module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJModule

/-!
# The Frobenius identity of the comparison code on a cut (Lemma 15.17)

Lemma 15.17 (the Frobenius identities hold summand by summand; faithful descent transfers
these identities), Lemma 15.17 (the twisted product of special Frobenius algebras).

* `FrobeniusAlgebra.closedRange_frobenius`: the restricted product `(P ⊗ P) m P` on the range of a self-adjoint
  idempotent `P` of a dagger Frobenius algebra, closed for the left action of its range (`(P ⊗ 1) m P = (P ⊗ P) m`),
  satisfies the Frobenius identity on the range (the argument of `RangeClosure.frobenius_under`, which uses no Gram);
* `CutVacuumCentre.jRangeMul_frobenius`: **the product on the range `J′` satisfies the Frobenius identity**, the
  range being a left module of the pair algebra of the braided host (`jUncutRange_pairMul_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} (A : FrobeniusAlgebra d) {P : A.obj ⟶ A.obj}

private theorem adjoint_tensorHom_range {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

/-- **The Frobenius identity of a closed range** (Lemma 15.17): for a self-adjoint idempotent `P` of a dagger Frobenius
algebra with `(P ⊗ 1) m P = (P ⊗ P) m`, the restricted product `(P ⊗ P) m P` satisfies the Frobenius identity on
the range. -/
theorem closedRange_frobenius (idem : P ≫ P = P) (sa : d.adjoint P = P)
    (closed : (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul) :
    (P ⊗ₘ d.adjoint ((P ⊗ₘ P) ≫ A.mul ≫ P)) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
        (((P ⊗ₘ P) ≫ A.mul ≫ P) ⊗ₘ P) = ((P ⊗ₘ P) ≫ A.mul ≫ P) ≫ d.adjoint ((P ⊗ₘ P) ≫ A.mul ≫ P) := by
  have pp_idem : (P ⊗ₘ P) ≫ (P ⊗ₘ P) = P ⊗ₘ P := by rw [tensorHom_comp_tensorHom, idem]
  have rmul_eq : (P ⊗ₘ P) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul := by
    calc (P ⊗ₘ P) ≫ A.mul ≫ P
        = ((𝟙 A.obj ⊗ₘ P) ≫ (P ⊗ₘ 𝟙 A.obj)) ≫ A.mul ≫ P := by
          rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      _ = (𝟙 A.obj ⊗ₘ P) ≫ ((P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P) := by rw [Category.assoc]
      _ = ((𝟙 A.obj ⊗ₘ P) ≫ (P ⊗ₘ P)) ≫ A.mul := by rw [closed, Category.assoc]
      _ = (P ⊗ₘ P) ≫ A.mul := by rw [tensorHom_comp_tensorHom, Category.id_comp, idem]
  have rmul_left : (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul ≫ P := by rw [closed, rmul_eq]
  have pp_rmul : (P ⊗ₘ P) ≫ ((P ⊗ₘ P) ≫ A.mul ≫ P) = (P ⊗ₘ P) ≫ A.mul ≫ P := by
    rw [← Category.assoc, pp_idem]
  have adjoint_rmul : d.adjoint ((P ⊗ₘ P) ≫ A.mul ≫ P) = P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by
    rw [d.adjoint_comp, d.adjoint_comp, sa, adjoint_tensorHom_range, sa, Category.assoc]
  have e1 : (P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ (P ⊗ₘ (P ⊗ₘ P)) =
      (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (P ⊗ₘ (P ⊗ₘ P)) := by
    have l : (P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ (P ⊗ₘ (P ⊗ₘ P)) =
        P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P)) := by
      rw [tensorHom_comp_tensorHom, idem, Category.assoc, Category.assoc, pp_idem]
    have r : (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (P ⊗ₘ (P ⊗ₘ P)) =
        P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P)) := by
      rw [← MonoidalCategory.id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id, idem, Category.assoc]
    rw [l, r]
  have e2 : (P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv =
      (α_ A.obj A.obj A.obj).inv ≫ ((P ⊗ₘ P) ⊗ₘ P) := associator_inv_naturality P P P
  have e3 : ((P ⊗ₘ P) ⊗ₘ P) ≫ (((P ⊗ₘ P) ≫ A.mul ≫ P) ⊗ₘ P) =
      ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj) ≫ ((A.mul ≫ P) ⊗ₘ P) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, pp_rmul, idem, Category.id_comp, ← rmul_left]
  have e4 : (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫
      ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj) =
        (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv := by
    have n1 : (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj) =
        (P ▷ A.obj) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv := by
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
        ← associator_inv_naturality_left, ← Category.assoc, whisker_exchange, Category.assoc]
    rw [n1, ← Category.assoc (P ⊗ₘ P), ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, idem,
      Category.comp_id]
  have frob_left : (P ⊗ₘ d.adjoint ((P ⊗ₘ P) ≫ A.mul ≫ P)) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
        (((P ⊗ₘ P) ≫ A.mul ≫ P) ⊗ₘ P) =
      (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) ≫
        (P ⊗ₘ P) := by
    rw [adjoint_rmul]
    calc (P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
          (((P ⊗ₘ P) ≫ A.mul ≫ P) ⊗ₘ P)
        = ((P ⊗ₘ (P ≫ d.adjoint A.mul ≫ (P ⊗ₘ P))) ≫ (P ⊗ₘ (P ⊗ₘ P))) ≫
            (α_ A.obj A.obj A.obj).inv ≫ (((P ⊗ₘ P) ≫ A.mul ≫ P) ⊗ₘ P) := by simp only [Category.assoc]
      _ = (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ A.obj A.obj A.obj).inv) ≫
            (((P ⊗ₘ P) ≫ A.mul ≫ P) ⊗ₘ P) := by rw [e1]; simp only [Category.assoc]
      _ = (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫
            (((P ⊗ₘ P) ⊗ₘ P) ≫ (((P ⊗ₘ P) ≫ A.mul ≫ P) ⊗ₘ P)) := by rw [e2]; simp only [Category.assoc]
      _ = ((P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫
            ((P ⊗ₘ 𝟙 A.obj) ⊗ₘ 𝟙 A.obj)) ≫ ((A.mul ≫ P) ⊗ₘ P) := by
          rw [e3]; simp only [Category.assoc]
      _ = (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) ≫
            (P ⊗ₘ P) := by
          rw [e4, show (A.mul ≫ P) ⊗ₘ P = (A.mul ▷ A.obj) ≫ (P ⊗ₘ P) by
            rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]]
          simp only [Category.assoc]
  rw [frob_left]
  have hf : (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) =
      A.mul ≫ d.adjoint A.mul := A.frobenius
  calc (P ⊗ₘ P) ≫ (A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) ≫ (P ⊗ₘ P)
      = (P ⊗ₘ P) ≫ ((A.obj ◁ d.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj)) ≫
          (P ⊗ₘ P) := by simp only [Category.assoc]
    _ = ((P ⊗ₘ P) ≫ A.mul) ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by rw [hf]; simp only [Category.assoc]
    _ = ((P ⊗ₘ P) ≫ A.mul ≫ P) ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by rw [rmul_eq]
    _ = ((P ⊗ₘ P) ≫ A.mul ≫ (P ≫ P)) ≫ d.adjoint A.mul ≫ (P ⊗ₘ P) := by rw [idem]
    _ = ((P ⊗ₘ P) ≫ A.mul ≫ P) ≫ d.adjoint ((P ⊗ₘ P) ≫ A.mul ≫ P) := by
        rw [adjoint_rmul]; simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The product on the range `J′` satisfies the Frobenius identity** (Lemma 15.17), given that the total-zero
pairs of the strands pass in the passing slot: `J′` is a left module of the pair algebra of the braided host. -/
theorem jRangeMul_frobenius (hP : Cr.PairsPass) :
    (W.jUncutRange ⊗ₘ D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange)) ≫
        ((W.jUncutRange ⊗ₘ (W.jUncutRange ⊗ₘ W.jUncutRange)) ≫
          (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).inv) ≫
        (((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ⊗ₘ W.jUncutRange) =
      ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
        D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) := by
  rw [Cr.pairMulRaw_eq_pairMul]
  exact FrobeniusAlgebra.closedRange_frobenius Cr.braidedHost.pairAlgebra W.jUncutRange_idem W.jUncutRange_adjoint
    (by have h := W.jUncutRange_pairMul_left hP; rwa [Cr.pairMulRaw_eq_pairMul] at h)

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
