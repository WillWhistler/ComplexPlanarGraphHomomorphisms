module

public import SymPlGH.Evaluation.Odd.Record.LetterActMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairCups
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The contractions of the host are mirrors of each other (Lemma 15.17)

Lemma 15.17 (the action of a code on the physical pair), Lemma 15.17.

For tensor products of pairings the mate of a tensor product of maps is the tensor product of the mates in the
reversed order (`rightAdjointMate_tensorHom`), and so is the adjoint of the mate (`mateAdjoint_tensorHom`). For a
pairing of `X` with `Y` and one of `Y` with `X` whose cup is adjoint to the cap of the first, the adjoint of the mate of
the cap of the first is itself (`mateAdjoint_evaluation`). The right contraction of a host of four pairs `[d, dᵛ]` on
the letter `dᵛ` is a composite of tensor products of caps and identities; so, when the caps of the letter pairings are
the adjoints of the cups of the reversed pairings, the adjoint of its mate is the left contraction on the letter `d`
(`RecordDatum.sideContractL_mirror`), and conversely, the adjoint of the mate being an involution
(`RecordDatum.RecordVacua.hostSideMirror_of_pairings`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_comp)

section Mates

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Bending a tensor product of maps through the cap of tensor products of pairings**: if `a` bends like `g`
and `b` like `f`, then `a ⊗ b` bends like `f ⊗ g`. -/
theorem tensorHom_evaluation_tensor {X₁ Y₁ X₂ Y₂ Z₁ W₁ Z₂ W₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    [ExactPairing Z₁ W₁] [ExactPairing Z₂ W₂] (f : X₁ ⟶ Z₁) (g : X₂ ⟶ Z₂) (a : W₂ ⟶ Y₂) (b : W₁ ⟶ Y₁)
    (ha : a ▷ X₂ ≫ ε_ X₂ Y₂ = W₂ ◁ g ≫ ε_ Z₂ W₂) (hb : b ▷ X₁ ≫ ε_ X₁ Y₁ = W₁ ◁ f ≫ ε_ Z₁ W₁) :
    (a ⊗ₘ b) ▷ (X₁ ⊗ X₂) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (W₂ ⊗ W₁) ◁ (f ⊗ₘ g) ≫ ε_ (Z₁ ⊗ Z₂) (W₂ ⊗ W₁) := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation, MonoidalCategory.tensorHom_def,
    MonoidalCategory.tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ a ▷ ((W₁ ⊗ X₁) ⊗ X₂) ⊗≫ Y₂ ◁ ((b ▷ X₁ ≫ ε_ X₁ Y₁) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ (W₁ ⊗ X₁) ≫ Y₂ ◁ (W₁ ◁ f ≫ ε_ Z₁ W₁)) ▷ X₂ ⊗≫ ε_ X₂ Y₂ := by
        rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ (W₂ ◁ (W₁ ◁ f ≫ ε_ Z₁ W₁) ≫ a ▷ 𝟙_ C) ▷ X₂ ⊗≫ ε_ X₂ Y₂ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ W₂ ◁ ((W₁ ◁ f ≫ ε_ Z₁ W₁) ▷ X₂) ⊗≫ (a ▷ X₂ ≫ ε_ X₂ Y₂) := by monoidal
    _ = 𝟙 _ ⊗≫ ((W₂ ◁ (W₁ ◁ f ≫ ε_ Z₁ W₁)) ▷ X₂ ≫ (W₂ ⊗ 𝟙_ C) ◁ g) ⊗≫ ε_ Z₂ W₂ := by
        rw [ha]; monoidal
    _ = 𝟙 _ ⊗≫ ((W₂ ⊗ (W₁ ⊗ X₁)) ◁ g ≫ (W₂ ◁ (W₁ ◁ f ≫ ε_ Z₁ W₁)) ▷ Z₂) ⊗≫ ε_ Z₂ W₂ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

/-- **The mate of a tensor product of maps** for tensor products of pairings: `(f ⊗ g)ᘁ = gᘁ ⊗ fᘁ`. -/
theorem rightAdjointMate_tensorHom {X₁ Y₁ X₂ Y₂ Z₁ W₁ Z₂ W₂ : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) (q₁ : ExactPairing Z₁ W₁) (q₂ : ExactPairing Z₂ W₂) (f : X₁ ⟶ Z₁) (g : X₂ ⟶ Z₂) :
    @rightAdjointMate C _ _ (X₁ ⊗ X₂) (Z₁ ⊗ Z₂)
        (@HasRightDual.mk C _ _ _ (Y₂ ⊗ Y₁) (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂))
        (@HasRightDual.mk C _ _ _ (W₂ ⊗ W₁) (@ExactPairing.tensor C _ _ Z₁ Z₂ W₁ W₂ q₁ q₂)) (f ⊗ₘ g) =
      @rightAdjointMate C _ _ X₂ Z₂ (@HasRightDual.mk C _ _ _ Y₂ p₂) (@HasRightDual.mk C _ _ _ W₂ q₂) g ⊗ₘ
        @rightAdjointMate C _ _ X₁ Z₁ (@HasRightDual.mk C _ _ _ Y₁ p₁) (@HasRightDual.mk C _ _ _ W₁ q₁) f :=
  (@eq_rightAdjointMate_of_evaluation_hom C _ _ (X₁ ⊗ X₂) (Z₁ ⊗ Z₂)
    (@HasRightDual.mk C _ _ _ (Y₂ ⊗ Y₁) (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂))
    (@HasRightDual.mk C _ _ _ (W₂ ⊗ W₁) (@ExactPairing.tensor C _ _ Z₁ Z₂ W₁ W₂ q₁ q₂)) (f ⊗ₘ g) _
    (@tensorHom_evaluation_tensor C _ _ X₁ Y₁ X₂ Y₂ Z₁ W₁ Z₂ W₂ p₁ p₂ q₁ q₂ f g _ _
      (@rightAdjointMate_comp_evaluation C _ _ X₂ Z₂ (@HasRightDual.mk C _ _ _ Y₂ p₂)
        (@HasRightDual.mk C _ _ _ W₂ q₂) g)
      (@rightAdjointMate_comp_evaluation C _ _ X₁ Z₁ (@HasRightDual.mk C _ _ _ Y₁ p₁)
        (@HasRightDual.mk C _ _ _ W₁ q₁) f))).symm

variable [Preadditive C] [Linear ℂ C] (dg : MonoidalDagger C)

/-- **The adjoint of the mate of a tensor product of maps** for tensor products of pairings: the tensor product of
the adjoints of the mates in the reversed order. -/
theorem mateAdjoint_tensorHom {X₁ Y₁ X₂ Y₂ Z₁ W₁ Z₂ W₂ : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) (q₁ : ExactPairing Z₁ W₁) (q₂ : ExactPairing Z₂ W₂) (f : X₁ ⟶ Z₁) (g : X₂ ⟶ Z₂) :
    mateAdjoint dg (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) (@ExactPairing.tensor C _ _ Z₁ Z₂ W₁ W₂ q₁ q₂)
        (f ⊗ₘ g) = mateAdjoint dg p₂ q₂ g ⊗ₘ mateAdjoint dg p₁ q₁ f := by
  unfold mateAdjoint
  rw [rightAdjointMate_tensorHom, MonoidalCategory.tensorHom_def, dg.adjoint_comp]
  erw [dg.adjoint_whiskerRight, dg.adjoint_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

/-- **The adjoint of the mate of an identity is the identity.** -/
theorem mateAdjoint_id {X Y : C} (p : ExactPairing X Y) : mateAdjoint dg p p (𝟙 X) = 𝟙 Y := by
  unfold mateAdjoint
  rw [@rightAdjointMate_id C _ _ X (@HasRightDual.mk C _ _ _ Y p)]
  exact dg.adjoint_id Y

omit [Preadditive C] [Linear ℂ C] in
/-- **The mate of a cap** for the nested pairing with a reversed pairing is the cup of the reversed pairing. -/
theorem rightAdjointMate_evaluation {X Y : C} (p : ExactPairing X Y) (q : ExactPairing Y X) :
    @rightAdjointMate C _ _ (Y ⊗ X) (𝟙_ C)
        (@HasRightDual.mk C _ _ _ (Y ⊗ X) (@ExactPairing.tensor C _ _ Y X X Y q p))
        (@HasRightDual.mk C _ _ _ (𝟙_ C) exactPairingUnit) p.evaluation' = q.coevaluation' := by
  let _ : ExactPairing X Y := p
  let _ : ExactPairing Y X := q
  let _ : HasRightDual (Y ⊗ X) := ⟨Y ⊗ X⟩
  let _ : HasRightDual (𝟙_ C) := ⟨𝟙_ C⟩
  symm
  refine eq_rightAdjointMate_of_evaluation_hom (X := Y ⊗ X) (Y := 𝟙_ C) ?_
  change η_ Y X ▷ (Y ⊗ X) ≫ ε_ (Y ⊗ X) (Y ⊗ X) = 𝟙_ C ◁ ε_ X Y ≫ (ρ_ (𝟙_ C)).hom
  rw [ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ (η_ Y X ▷ Y ⊗≫ Y ◁ ε_ Y X) ▷ X ⊗≫ ε_ X Y := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- **The adjoint of the mate of a cap** for the nested pairing with a reversed pairing whose cup is adjoint to the
cap is the cap. -/
theorem mateAdjoint_evaluation {X Y : C} (p : ExactPairing X Y) (q : ExactPairing Y X)
    (h : dg.adjoint q.coevaluation' = p.evaluation') :
    mateAdjoint dg (@ExactPairing.tensor C _ _ Y X X Y q p) exactPairingUnit p.evaluation' = p.evaluation' := by
  unfold mateAdjoint
  rw [rightAdjointMate_evaluation, h]

omit [Preadditive C] [Linear ℂ C] in
/-- The cup of the tensor product of two pairings, spelled out. -/
theorem tensor_coevaluation_eq {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂) :
    (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂).coevaluation' =
      p₁.coevaluation' ≫ (ρ_ X₁).inv ▷ Y₁ ≫ (X₁ ◁ p₂.coevaluation') ▷ Y₁ ≫ (α_ X₁ (X₂ ⊗ Y₂) Y₁).hom ≫
        X₁ ◁ (α_ X₂ Y₂ Y₁).hom ≫ (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv := by
  let _ : ExactPairing X₁ Y₁ := p₁
  let _ : ExactPairing X₂ Y₂ := p₂
  change η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ≫ _
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- **The cap of a tensor product of pairings is the adjoint of the cup of the reversed tensor product** when the
caps of the factors are the adjoints of the cups of the reversed factors. -/
theorem tensor_evaluation_eq_adjoint {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (q₁ : ExactPairing Y₁ X₁) (q₂ : ExactPairing Y₂ X₂) (h₁ : p₁.evaluation' = dg.adjoint q₁.coevaluation')
    (h₂ : p₂.evaluation' = dg.adjoint q₂.coevaluation') :
    (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂).evaluation' =
      dg.adjoint (@ExactPairing.tensor C _ _ Y₂ Y₁ X₂ X₁ q₂ q₁).coevaluation' := by
  have ai : ∀ X Y Z : C, dg.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
    rw [← dg.adjoint_associator, dg.adjoint_adjoint]
  have ri : ∀ X : C, dg.adjoint (ρ_ X).inv = (ρ_ X).hom := fun X => by
    rw [← dg.adjoint_rightUnitor, dg.adjoint_adjoint]
  rw [tensor_coevaluation_eq]
  simp only [dg.adjoint_comp, dg.adjoint_whiskerLeft, dg.adjoint_whiskerRight, dg.adjoint_associator, ai, ri,
    ← h₁, ← h₂]
  let _ : ExactPairing X₁ Y₁ := p₁
  let _ : ExactPairing X₂ Y₂ := p₂
  change ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = _
  rw [ExactPairing.tensor_evaluation]
  monoidal

omit [Preadditive C] [Linear ℂ C] in
/-- **A pairing transported along identities of its objects is itself.** -/
theorem exactPairingCongr_eqToIso_self {X Y : C} (P : ExactPairing X Y) (h₁ : X = X) (h₂ : Y = Y) :
    @exactPairingCongr C _ _ X X Y Y P (eqToIso h₁) (eqToIso h₂) = P := by
  refine exactPairing_ext_of_coevaluation ?_
  change (P.coevaluation' ≫ X ◁ (eqToIso h₂).inv) ≫ (eqToIso h₁).inv ▷ Y = P.coevaluation'
  simp

end Mates

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### The coherence maps of words are identities -/

/-- The associator of words is the transport along the associativity of juxtaposition. -/
theorem word_assoc_hom (X Y Z : WordCat laws) :
    (α_ X Y Z).hom = eqToHom (WordCat.ext (List.append_assoc X.word Y.word Z.word)) := rfl

/-- The inverse associator of words is the transport along the associativity of juxtaposition. -/
theorem word_assoc_inv (X Y Z : WordCat laws) :
    (α_ X Y Z).inv = eqToHom (WordCat.ext (List.append_assoc X.word Y.word Z.word)).symm := rfl

/-- The left unitor of words is the transport along the empty word on the left. -/
theorem word_leftUnitor_hom (X : WordCat laws) :
    (λ_ X).hom = eqToHom (WordCat.ext (List.nil_append X.word)) := rfl

/-- The inverse left unitor of words is the transport along the empty word on the left. -/
theorem word_leftUnitor_inv (X : WordCat laws) :
    (λ_ X).inv = eqToHom (WordCat.ext (List.nil_append X.word)).symm := rfl

/-- The right unitor of words is the transport along the empty word on the right. -/
theorem word_rightUnitor_hom (X : WordCat laws) :
    (ρ_ X).hom = eqToHom (WordCat.ext (List.append_nil X.word)) := rfl

/-- The inverse right unitor of words is the transport along the empty word on the right. -/
theorem word_rightUnitor_inv (X : WordCat laws) :
    (ρ_ X).inv = eqToHom (WordCat.ext (List.append_nil X.word)).symm := rfl

set_option linter.unusedSimpArgs false

/-- Reduce the coherence maps between words to transports along equalities of words. -/
macro "word_glue" : tactic => `(tactic| (simp only [monoidalComp, MonoidalCoherence.assoc_iso,
  MonoidalCoherence.assoc'_iso, MonoidalCoherence.whiskerLeft_iso, MonoidalCoherence.whiskerRight_iso,
  MonoidalCoherence.left_iso, MonoidalCoherence.left'_iso, MonoidalCoherence.right_iso,
  MonoidalCoherence.right'_iso, MonoidalCoherence.refl_iso, MonoidalCoherence.tensor_right_iso,
  MonoidalCoherence.tensor_right'_iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
  Iso.refl_hom, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
  Category.comp_id, word_assoc_hom, word_assoc_inv, word_leftUnitor_hom, word_leftUnitor_inv,
  word_rightUnitor_hom, word_rightUnitor_inv, MonoidalCategory.whiskerLeft_eqToHom,
  MonoidalCategory.eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]))

section Mirror

variable (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
  (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩) (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)

open scoped Notation.𝔻_𝔼 Notation.n

set_option hygiene false in
local notation "pU" => (exactPairingUnit : ExactPairing (𝟙_ (WordCat laws)) (𝟙_ (WordCat laws)))

set_option hygiene false in
local notation "pZ" => (P₁ ⊠ P₂)

set_option hygiene false in
local notation "pW" => (pZ ⊠ (pZ ⊠ (pZ ⊠ pZ)))

variable {d hdd P₁ P₂}

/-- **The nested pairing of the host word is the adjoint of its own cup**, when the caps of the letter pairings are
the adjoints of the cups of the reversed pairings. -/
theorem hostWord_evaluation_eq_adjoint
    (hη₁ : (wordDagger laws).adjoint P₁.coevaluation' = P₂.evaluation')
    (hη₂ : (wordDagger laws).adjoint P₂.coevaluation' = P₁.evaluation') :
    (pW).evaluation' = (wordDagger laws).adjoint (pW).coevaluation' := by
  have hZ := tensor_evaluation_eq_adjoint (wordDagger laws) P₁ P₂ P₂ P₁ hη₂.symm hη₁.symm
  have h2 := tensor_evaluation_eq_adjoint (wordDagger laws) pZ pZ pZ pZ hZ hZ
  have h3 := tensor_evaluation_eq_adjoint (wordDagger laws) pZ (pZ ⊠ pZ) pZ (pZ ⊠ pZ) hZ h2
  have h4 := tensor_evaluation_eq_adjoint (wordDagger laws) pZ (pZ ⊠ (pZ ⊠ pZ)) pZ ((pZ ⊠ pZ) ⊠ pZ) hZ h3
  have hrev : ((((pZ ⊠ pZ) ⊠ pZ) ⊠ pZ) :) = (pW :) := by
    refine exactPairing_ext_of_coevaluation ?_
    refine (?_ : _ = (pW).coevaluation' ⊗≫ 𝟙 _).trans ?_
    · simp only [tensor_coevaluation_eq]
      monoidal
    · word_glue
      exact Category.comp_id _
  rw [hrev] at h4
  exact h4

end Mirror

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {hdd : R.dual (R.dual d) = d}
  {P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩} {P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩}

open scoped Notation.𝔻_𝔼 Notation.n

set_option hygiene false in
local notation "pZ" => (P₁ ⊠ P₂)

set_option hygiene false in
local notation "pW" => (pZ ⊠ (pZ ⊠ (pZ ⊠ pZ)))

/-- The nested pairing of the host transported to a word equal to the host word is the adjoint of its cup. -/
theorem hostPairing_evaluation_aux (hη₁ : (wordDagger laws).adjoint P₁.coevaluation' = P₂.evaluation')
    (hη₂ : (wordDagger laws).adjoint P₂.coevaluation' = P₁.evaluation') (h : List (Fin R.letters))
    (hH : h = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    (@exactPairingCongr (WordCat laws) _ _ ⟨h⟩ _ ⟨h⟩ _ pW (eqToIso (congrArg WordCat.mk hH))
        (eqToIso (congrArg WordCat.mk hH))).evaluation' =
      (wordDagger laws).adjoint (@exactPairingCongr (WordCat laws) _ _ ⟨h⟩ _ ⟨h⟩ _ pW
        (eqToIso (congrArg WordCat.mk hH)) (eqToIso (congrArg WordCat.mk hH))).coevaluation' := by
  subst hH
  erw [exactPairingCongr_eqToIso_self]
  exact hostWord_evaluation_eq_adjoint hη₁ hη₂

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
