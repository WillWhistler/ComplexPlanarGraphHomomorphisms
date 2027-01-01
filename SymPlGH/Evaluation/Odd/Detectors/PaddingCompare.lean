module

public import SymPlGH.Evaluation.Odd.Detectors.PaddedVacuum
public import SymPlGH.Evaluation.Odd.Detectors.BentReduction

/-!
# Squares of a sub-object compared through the padded readings (Section 15)

Lemma 15.16 and its proof: the padding (for an isometric inclusion `i` with projection `i i^*`, each presentation
is restricted by inserting `i` and then the adjoint coordinate inclusion), and the two ordinary passages
`D ⊗ pY → pY ⊗ D` at the cut `p`, which agree on every total-zero word on `D`; cancelling the faithful tensoring
gives the equation on the whole object.

For padded presentations `P'` of an object `X'` and an isometric sub-object `ι : X → X'` whose range projection both
presentations read as the range projection `Φ = u^* u` of a coordinate isometry `u` (`PaddingPresentations.restrict`;
the restricted presentations read the compression `(ι ⊗ 1) F (1 ⊗ ι^*)` of a square as the compression of its reading
by `u`, `PaddingPresentations.restrict_readSq_compress`):

* `CarrierReduces.eq_compress`: a passage reduced from a larger one along a coisometry `J` is the compression
  `(1 ⊗ J^*) m (J ⊗ 1)`;
* `PaddingPresentations.restrict_square_eq`: **two squares of `X'` whose readings reduce along one coisometry to
  passages with equal `Φ`-compressions have equal compressions to `X`** (the comparison of Lemma 15.16 read back through
  the injective reading of squares, Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure

universe u v

/-- **A reduced passage is the compression of the larger one** along a coisometry `J`: `m' = (1 ⊗ J^*) m (J ⊗ 1)`. -/
theorem CarrierReduces.eq_compress {Xo Z K : Coord} {m' : Xo ⊗ K ⟶ K ⊗ Xo} {m : Xo ⊗ Z ⟶ Z ⊗ Xo} {J : Z ⟶ K}
    (h : CarrierReduces m' m J) (hJ : Coord.dagger.adjoint J ≫ J = 𝟙 K) :
    m' = (Xo ◁ Coord.dagger.adjoint J) ≫ m ≫ (J ▷ Xo) := by
  have h' : (Xo ◁ J) ≫ m' = m ≫ (J ▷ Xo) := h
  calc m' = (Xo ◁ (Coord.dagger.adjoint J ≫ J)) ≫ m' := by
        rw [hJ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = (Xo ◁ Coord.dagger.adjoint J) ≫ ((Xo ◁ J) ≫ m') := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h']

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

namespace PaddingPresentations

variable {X X' : C} (P' : PaddingPresentations κ M H X') (ι : X ⟶ X') (iso : ι ≫ d.adjoint ι = 𝟙 X)
  {Xo : Coord} (u : Xo ⟶ P'.Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
  (hL : ∀ A, κ.map ((M ◁ ((d.adjoint ι ≫ ι) ▷ A)) ▷ H) =
    (P'.presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ (P'.presL A).inv)
  (hR : ∀ A, κ.map ((M ◁ (A ◁ (d.adjoint ι ≫ ι))) ▷ H) =
    (P'.presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ (P'.presR A).inv)

include iso uiso hL hR in
/-- **Two squares with comparable reduced readings have equal compressions** (Lemma 15.16, read back through the
injective reading of squares, Lemma 15.16): if the readings of two squares `F₁`, `F₂` of `X'` reduce
along one coisometry
`J` to passages `m₁`, `m₂` with equal compressions by the range projection `Φ = u^* u`, then the compressions
`(ι ⊗ 1) Fᵢ (1 ⊗ ι^*)` to the sub-object are equal. -/
theorem restrict_square_eq {A : C} (F₁ F₂ : X' ⊗ A ⟶ A ⊗ X') {Z : Coord} (J : Z ⟶ P'.toPaddingData.padObj A)
    (hJ : Coord.dagger.adjoint J ≫ J = 𝟙 _) (m₁ m₂ : P'.Xo ⊗ Z ⟶ Z ⊗ P'.Xo)
    (h₁ : CarrierReduces (P'.toPaddingData.readSq F₁) m₁ J) (h₂ : CarrierReduces (P'.toPaddingData.readSq F₂) m₂ J)
    (hm : ((Coord.dagger.adjoint u ≫ u) ▷ Z) ≫ m₁ ≫ (Z ◁ (Coord.dagger.adjoint u ≫ u)) =
      ((Coord.dagger.adjoint u ≫ u) ▷ Z) ≫ m₂ ≫ (Z ◁ (Coord.dagger.adjoint u ≫ u))) :
    (ι ▷ A) ≫ F₁ ≫ (A ◁ d.adjoint ι) = (ι ▷ A) ≫ F₂ ≫ (A ◁ d.adjoint ι) := by
  have hu : u ≫ Coord.dagger.adjoint u ≫ u = u := by rw [← Category.assoc, uiso, Category.id_comp]
  have hu' : (Coord.dagger.adjoint u ≫ u) ≫ Coord.dagger.adjoint u = Coord.dagger.adjoint u := by
    rw [Category.assoc, uiso, Category.comp_id]
  have compress : ∀ m : P'.Xo ⊗ Z ⟶ Z ⊗ P'.Xo,
      (u ▷ _) ≫ ((P'.Xo ◁ Coord.dagger.adjoint J) ≫ m ≫ (J ▷ P'.Xo)) ≫ (_ ◁ Coord.dagger.adjoint u) =
        (Xo ◁ Coord.dagger.adjoint J) ≫ (u ▷ Z) ≫
          (((Coord.dagger.adjoint u ≫ u) ▷ Z) ≫ m ≫ (Z ◁ (Coord.dagger.adjoint u ≫ u))) ≫
            (Z ◁ Coord.dagger.adjoint u) ≫ (J ▷ Xo) := by
    intro m
    have l : (u ▷ P'.toPaddingData.padObj A) ≫ (P'.Xo ◁ Coord.dagger.adjoint J) =
        (Xo ◁ Coord.dagger.adjoint J) ≫ (u ▷ Z) ≫ ((Coord.dagger.adjoint u ≫ u) ▷ Z) := by
      rw [← comp_whiskerRight, hu, whisker_exchange]
    have r : (J ▷ P'.Xo) ≫ (P'.toPaddingData.padObj A ◁ Coord.dagger.adjoint u) =
        (Z ◁ (Coord.dagger.adjoint u ≫ u)) ≫ (Z ◁ Coord.dagger.adjoint u) ≫ (J ▷ Xo) := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hu', ← whisker_exchange]
    simp only [Category.assoc]
    rw [reassoc_of% l, r]
  apply (P'.restrict ι iso u uiso hL hR).toPaddingData.readSq_injective
  rw [P'.restrict_readSq_compress ι iso u uiso hL hR, P'.restrict_readSq_compress ι iso u uiso hL hR,
    CarrierReduces.eq_compress h₁ hJ, CarrierReduces.eq_compress h₂ hJ]
  exact (compress m₁).trans ((congrArg (fun t => (Xo ◁ Coord.dagger.adjoint J) ≫ (u ▷ Z) ≫ t ≫
    (Z ◁ Coord.dagger.adjoint u) ≫ (J ▷ Xo)) hm).trans (compress m₂).symm)

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
