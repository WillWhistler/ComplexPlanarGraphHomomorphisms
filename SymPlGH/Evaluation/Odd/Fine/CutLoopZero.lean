module

public import SymPlGH.Evaluation.Odd.Fine.CutLoopProducts
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRange

/-!
# The loop projection of the vacuum piece of the host is the centre projection of the vacuum (Lemma 15.17)

See Lemma 15.17.

At a cut with the vacuum `W : CutVacuumCentre Cr`, the piece of grade `0` of the host is the vacuum `B` itself, with
the actions `k (P ⊗ P) μ` and the passage `(P ⊗ P) c`: its loop projection `Λ_0` is the separability projection of
the vacuum, `sepMorW m η s`, its centre projection `Z` (`piece_zero_loopProjH`). On two host letters the range `J′`
before the end cuts, cut to grade `0` on the first letter, is `Z ⊗ Z` (`jUncutRange_gradeZero`): the grade-zero part
of `J′` is spanned by the pairs of units of the centre (Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **`Λ_0 = Z`**: the loop projection of the piece of grade `0` of the host is the centre projection of the vacuum
(Lemma 15.17). -/
theorem piece_zero_loopProjH : (W.piece 0).loopProjH = sepMorW D W.V.mul W.V.unit W.V.self := by
  rw [RangeBimodule.loopProjH_eq]
  simp only [RangeBimodule.crossH, piece, bimodule_left, bimodule_right, bimodule_pass, cutLeft, cutRight,
    cutPass, ← W.e_proj_zero, sepMorW, W.vac_mul_eq, W.self_eq_in, Category.assoc]

/-- The total-zero projection cut to grade `0` on the first letter is `Π_0 ⊗ Π_0`. -/
theorem totalZero_gradeZero : K.totalZero ≫ (K.hostProj 0 ▷ K.hostObj) = K.hostProj 0 ⊗ₘ K.hostProj 0 := by
  unfold CutStrands.totalZero
  rw [Preadditive.sum_comp, Finset.sum_eq_single 0]
  · rw [tensor_comp_whiskerRight, K.hostProj_idem, neg_zero]
  · intro g _ hg
    rw [tensor_comp_whiskerRight, K.hostProj_comp_ite, ite_eq_right hg, MonoidalCategory.tensorHom_def,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  · intro h
    exact absurd (Finset.mem_univ 0) h

/-- **The grade-zero part of the range `J′` is `Z ⊗ Z`** (Lemma 15.17): `J′ (Π_0 ⊗ 1) = Z ⊗ Z`. -/
theorem jUncutRange_gradeZero :
    W.jUncutRange ≫ (K.hostProj 0 ▷ K.hostObj) =
      sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self := by
  unfold jUncutRange
  rw [Category.assoc, totalZero_gradeZero, tensorHom_comp_tensorHom, ← W.piece_loopProjH_eq',
    W.piece_zero_loopProjH]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
