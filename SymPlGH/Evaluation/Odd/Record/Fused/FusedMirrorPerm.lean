module

public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The mirror of the fused actions with a permutation of the blocks (Section 15)

Lemma 15.17 (each selected piece has its own pair of blocks), Theorem 15.20 (the genuine dual piece of a
slot is the mate of its piece).

When the adjoint of the mate of each block cut of the host is the block cut of the block `σ j` for a permutation `σ`
of the blocks (`RecordVacua.HostCutMirrorPerm`), and the contractions of the host are mirrors of each other, the
adjoint of the mate of the right letter contraction of the block `j` is the left letter contraction of `σ j`, and
conversely (`RecordVacua.letterActMirror_perm_of_parts`); so the adjoint of the mate of the right fused action of `j`
on the side `true` is the left fused action of `σ j`, and conversely (`RecordVacua.fusedActMirror_true_perm`). The
mirror of the fused actions in the form `∀ i ∃ j` follows with `j = σ⁻¹ i` (`RecordVacua.fusedActMirror_of_perm`).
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

/-- **The associator bends to the associator** through the caps of nested tensor products of pairings. -/
theorem associator_evaluation_tensor {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    [ExactPairing X₃ Y₃] :
    (α_ Y₃ Y₂ Y₁).hom ▷ ((X₁ ⊗ X₂) ⊗ X₃) ≫ ε_ ((X₁ ⊗ X₂) ⊗ X₃) (Y₃ ⊗ (Y₂ ⊗ Y₁)) =
      ((Y₃ ⊗ Y₂) ⊗ Y₁) ◁ (α_ X₁ X₂ X₃).hom ≫ ε_ (X₁ ⊗ (X₂ ⊗ X₃)) ((Y₃ ⊗ Y₂) ⊗ Y₁) := by
  simp only [ExactPairing.tensor_evaluation]
  monoidal

variable [Preadditive C] [Linear ℂ C] (dg : MonoidalDagger C)

/-- **The adjoint of the mate of the associator** for nested tensor products of pairings is the inverse
associator of the duals. -/
theorem mateAdjoint_associator_hom {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} (p : ExactPairing X₁ Y₁) (q : ExactPairing X₂ Y₂)
    (r : ExactPairing X₃ Y₃) :
    mateAdjoint dg (@ExactPairing.tensor C _ _ _ _ _ _ (@ExactPairing.tensor C _ _ _ _ _ _ p q) r)
      (@ExactPairing.tensor C _ _ _ _ _ _ p (@ExactPairing.tensor C _ _ _ _ _ _ q r)) (α_ X₁ X₂ X₃).hom =
      (α_ Y₃ Y₂ Y₁).inv := by
  unfold mateAdjoint
  rw [← (@eq_rightAdjointMate_of_evaluation_hom C _ _ ((X₁ ⊗ X₂) ⊗ X₃) (X₁ ⊗ (X₂ ⊗ X₃))
    (@HasRightDual.mk C _ _ _ (Y₃ ⊗ (Y₂ ⊗ Y₁))
      (@ExactPairing.tensor C _ _ _ _ _ _ (@ExactPairing.tensor C _ _ _ _ _ _ p q) r))
    (@HasRightDual.mk C _ _ _ ((Y₃ ⊗ Y₂) ⊗ Y₁)
      (@ExactPairing.tensor C _ _ _ _ _ _ p (@ExactPairing.tensor C _ _ _ _ _ _ q r))) _ _
    (@associator_evaluation_tensor C _ _ X₁ Y₁ X₂ Y₂ X₃ Y₃ p q r)), dg.adjoint_associator]

/-- **The adjoint of the mate of a map on the second factor** acts on the first factor of the dual. -/
theorem mateAdjoint_whiskerLeft' {X₁ Y₁ X₂ Y₂ Z₂ W₂ : C} (p : ExactPairing X₁ Y₁) (q : ExactPairing X₂ Y₂)
    (q' : ExactPairing Z₂ W₂) (g : X₂ ⟶ Z₂) :
    mateAdjoint dg (@ExactPairing.tensor C _ _ _ _ _ _ p q) (@ExactPairing.tensor C _ _ _ _ _ _ p q') (X₁ ◁ g) =
      mateAdjoint dg q q' g ▷ Y₁ := by
  rw [← MonoidalCategory.id_tensorHom, mateAdjoint_tensorHom, mateAdjoint_id, MonoidalCategory.tensorHom_id]

/-- **The adjoint of the mate of a map on the first factor** acts on the second factor of the dual. -/
theorem mateAdjoint_whiskerRight' {X₁ Y₁ Z₁ W₁ X₂ Y₂ : C} (p : ExactPairing X₁ Y₁) (p' : ExactPairing Z₁ W₁)
    (q : ExactPairing X₂ Y₂) (f : X₁ ⟶ Z₁) :
    mateAdjoint dg (@ExactPairing.tensor C _ _ _ _ _ _ p q) (@ExactPairing.tensor C _ _ _ _ _ _ p' q) (f ▷ X₂) =
      Y₂ ◁ mateAdjoint dg p p' f := by
  rw [← MonoidalCategory.tensorHom_id, mateAdjoint_tensorHom, mateAdjoint_id, MonoidalCategory.id_tensorHom]

end Mates

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)

variable {X d hdd}

open scoped Notation.𝔻_𝔼 Notation.n

set_option hygiene false in
local notation "PH" => X.hostSelfPairing d P₁ P₂ v hH

variable (X d) in
/-- **The passages of the host are mirrors of each other** (Lemma 15.17): for the letter pairings and the nested pairing
of the host, the adjoint of the mate of the adjoint passage over `d` is the passage over `dᵛ`, and the adjoint of the
mate of the passage over `dᵛ` is the adjoint passage over `d`. -/
def PassMirror (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) : Prop :=
  mateAdjoint (wordDagger laws) (@ExactPairing.tensor (WordCat laws) _ _ 𝔻 (X.rH v) 𝔼 (X.rH v) P₁ PH)
      (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) 𝔻 (X.rH v) 𝔼 PH P₁) ((wordDagger laws).adjoint (X.rP v d)) =
    X.rP v (R.dual d) ∧
  mateAdjoint (wordDagger laws) (@ExactPairing.tensor (WordCat laws) _ _ (X.rH v) 𝔼 (X.rH v) 𝔻 PH P₂)
      (@ExactPairing.tensor (WordCat laws) _ _ 𝔼 (X.rH v) 𝔻 (X.rH v) P₂ PH) (X.rP v (R.dual d)) =
    (wordDagger laws).adjoint (X.rP v d)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
