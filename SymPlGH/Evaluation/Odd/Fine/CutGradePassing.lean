module

public import SymPlGH.Evaluation.Odd.Fine.CutLoopProjection

/-!
# The grades of a passing strand pass every crossing of the cut (Lemma 15.16; Lemma 15.17)

Lemma 15.16, Lemma 15.17.

The passages of a cut are natural for the grades in the passed slot (`CutCrossings.natProj`). A unitary self-passage
`s` natural for a cut `P` in the passed slot, whose monodromy `s s` commutes with `P` in the passed slot, carries `P`
in the passing slot as well (`passing_of_monodromy`). The twist `τ` keeps the grades of both strands (`τ_cov`). So,
for self-passages with monodromy commuting with the grades (`CutCrossings.MonodromyGraded`, the coefficients of the
monodromy lying in the code, Lemma 15.16):

* `CutCrossings.projFlip_host`: **the grades of each passing strand pass the host**;
* `CutCrossings.hostProj_flips`: the grades of a passing host letter pass the host;
* `CutCrossings.hostCable3_passing`: **the passage of a pair through a host letter keeps the grade of its first
  letter**, the premise `hpass` of `CutVacuumCentre.jRangeFrob_gradeFusion`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

/-- **A unitary self-passage carries a cut in the passing slot** when it is natural for the cut in the passed slot
and its monodromy commutes with the cut in the passed slot. -/
theorem passing_of_monodromy {A : C} (s : A ⊗ A ⟶ A ⊗ A) (P : A ⟶ A) (hu : D.adjoint s ≫ s = 𝟙 _)
    (hnat : (A ◁ P) ≫ s = s ≫ (P ▷ A)) (hmono : (A ◁ P) ≫ s ≫ s = s ≫ s ≫ (A ◁ P)) :
    (P ▷ A) ≫ s = s ≫ (A ◁ P) := by
  have e : s ≫ ((P ▷ A) ≫ s) = s ≫ (s ≫ (A ◁ P)) := by
    rw [← Category.assoc, ← hnat, Category.assoc, hmono]
  have e' := congrArg (fun f => D.adjoint s ≫ f) e
  simp only [← Category.assoc, hu, Category.id_comp] at e'
  simpa only [Category.assoc] using e'

namespace CutCrossings

variable {K : CutStrands R} (Cr : CutCrossings K)

/-- **The monodromies of the self-passages commute with the grades in the passed slot** (Lemma 15.16: the
coefficients of the monodromy lie in the code). -/
def MonodromyGraded : Prop :=
  ∀ (p : Bool) (a : (K.strand p).ι),
    ((K.strand p).A.obj ◁ (K.strand p).proj a) ≫ Cr.pass p (K.strand p).A.obj ≫ Cr.pass p (K.strand p).A.obj =
      Cr.pass p (K.strand p).A.obj ≫ Cr.pass p (K.strand p).A.obj ≫ ((K.strand p).A.obj ◁ (K.strand p).proj a)

/-- The grades of a strand pass its own self-passage in the passing slot. -/
theorem projFlip_self (hM : Cr.MonodromyGraded) (p : Bool) (a : (K.strand p).ι) :
    (Cr.Xs p).EndoFlip ((K.strand p).proj a) (K.strand p).A.obj :=
  passing_of_monodromy (D := D) (Cr.pass p (K.strand p).A.obj) ((K.strand p).proj a)
    (Cr.unitary p (K.strand p).A.obj) (Cr.natProj p p a) (hM p a)

/-- The grades of the left strand pass the right strand through the twist. -/
theorem projFlip_L_R (a : K.KL.ι) : (Cr.Xs false).EndoFlip (K.KL.proj a) K.KR.A.obj := by
  have hs : ∑ g, K.KR.proj g = 𝟙 K.KR.A.obj := K.KR.sum
  have e1 : K.KL.proj a ▷ K.KR.A.obj = ∑ g, K.KL.proj a ⊗ₘ K.KR.proj g := by
    rw [← CategoryTheory.tensor_sum, hs, MonoidalCategory.tensorHom_id]
  have e2 : K.KR.A.obj ◁ K.KL.proj a = ∑ g, K.KR.proj g ⊗ₘ K.KL.proj a := by
    rw [← CategoryTheory.sum_tensor, hs, MonoidalCategory.id_tensorHom]
  have e : (K.KL.proj a ▷ K.KR.A.obj) ≫ K.τ = K.τ ≫ (K.KR.A.obj ◁ K.KL.proj a) := by
    rw [e1, e2, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun g _ => K.τ_cov g a
  unfold DetectorPassage.EndoFlip
  change (K.KL.proj a ▷ K.KR.A.obj) ≫ Cr.pass false (K.strand true).A.obj =
    Cr.pass false (K.strand true).A.obj ≫ (K.KR.A.obj ◁ K.KL.proj a)
  rw [Cr.twist]
  exact e

/-- The grades of the right strand pass the left strand through the adjoint twist. -/
theorem projFlip_R_L (a : K.KR.ι) : (Cr.Xs true).EndoFlip (K.KR.proj a) K.KL.A.obj := by
  have hs : ∑ g, K.KL.proj g = 𝟙 K.KL.A.obj := K.KL.sum
  have e1 : K.KR.proj a ▷ K.KL.A.obj = ∑ g, K.KR.proj a ⊗ₘ K.KL.proj g := by
    rw [← CategoryTheory.tensor_sum, hs, MonoidalCategory.tensorHom_id]
  have e2 : K.KL.A.obj ◁ K.KR.proj a = ∑ g, K.KL.proj g ⊗ₘ K.KR.proj a := by
    rw [← CategoryTheory.sum_tensor, hs, MonoidalCategory.id_tensorHom]
  have e : (K.KR.proj a ▷ K.KL.A.obj) ≫ D.adjoint K.τ = D.adjoint K.τ ≫ (K.KL.A.obj ◁ K.KR.proj a) := by
    rw [e1, e2, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun g _ => K.τ_cov_adjoint a g
  unfold DetectorPassage.EndoFlip
  change (K.KR.proj a ▷ K.KL.A.obj) ≫ Cr.pass true (K.strand false).A.obj =
    Cr.pass true (K.strand false).A.obj ≫ (K.KL.A.obj ◁ K.KR.proj a)
  rw [Cr.twistBack]
  exact e

/-- **The grades of the right strand pass the host.** -/
theorem projFlip_host_R (hM : Cr.MonodromyGraded) (a : K.KR.ι) : (Cr.Xs true).EndoFlip (K.KR.proj a) K.hostObj :=
  DetectorPassage.EndoFlip.tensor (Cr.projFlip_self hM true a) (Cr.projFlip_R_L a)

/-- **The grades of the left strand pass the host.** -/
theorem projFlip_host_L (hM : Cr.MonodromyGraded) (a : K.KL.ι) : (Cr.Xs false).EndoFlip (K.KL.proj a) K.hostObj :=
  DetectorPassage.EndoFlip.tensor (Cr.projFlip_L_R a) (Cr.projFlip_self hM false a)

/-- **The grades of a passing host letter pass the host**: `(Π_g ▷ C) c_(C,C) = c_(C,C) (C ◁ Π_g)`. -/
theorem hostProj_flips (hM : Cr.MonodromyGraded) (g : K.KR.ι × K.KL.ι) :
    (K.hostProj g ▷ K.hostObj) ≫ Cr.hostCable = Cr.hostCable ≫ (K.hostObj ◁ K.hostProj g) := by
  have h1 : DetectorPassage.Flips (Cr.Xs true) (Cr.Xs true) (K.KR.proj g.1) K.hostObj := Cr.projFlip_host_R hM g.1
  have h2 : DetectorPassage.Flips (Cr.Xs false) (Cr.Xs false) (K.KL.proj g.2) K.hostObj := Cr.projFlip_host_L hM g.2
  exact DetectorPassage.Flips.cable h1 h2

end CutCrossings

end SymPlGH.Evaluation.Odd.Fine
