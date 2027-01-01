module

public import SymPlGH.Evaluation.Symmetric.ReadingSub

/-!
# The reading of a diagram, constructor by constructor

Lemma 17.16: a reading of the generated maps of an alphabet is a tensor functor on the
diagrams. For chosen maps of an alphabet, the reading of a diagram of the palette they generate is computed constructor
by constructor (`GeneratedReading.diag`): a generator reads as its chosen map, composition and tensor as composition and
tensor through the tensor comparisons, the coherence diagrams as the coherence isomorphisms through the comparisons, and
the adjoint diagram as the adjoint. The reading of the matrix of a diagram is this reading (`GeneratedReading.G_read'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix

universe u v

namespace GeneratedReading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {Gen : Word L → Word L → Type}
  (read : ∀ {X Y : Word L}, Gen X Y → F.homSpan X Y)

/-- **The reading of a diagram of chosen maps**, constructor by constructor. -/
def diag : ∀ {X Y : Word L}, Diagram Gen X Y → (R.w X ⟶ R.w Y)
  | _, _, .gen g => R.G (read g)
  | _, _, .id _ => 𝟙 _
  | _, _, .assoc X Y Z => (R.e (.tensor X Y) Z).hom ≫ ((R.e X Y).hom ▷ R.w Z) ≫ (α_ (R.w X) (R.w Y) (R.w Z)).hom ≫
      (R.w X ◁ (R.e Y Z).inv) ≫ (R.e X (.tensor Y Z)).inv
  | _, _, .unitL X => (R.e .empty X).hom ≫ (R.e₀.hom ▷ R.w X) ≫ (λ_ (R.w X)).hom
  | _, _, .unitR X => (R.e X .empty).hom ≫ (R.w X ◁ R.e₀.hom) ≫ (ρ_ (R.w X)).hom
  | _, _, .comp g h => diag g ≫ diag h
  | _, _, .tensor (X := X) (Y := Y) (Z := Z) (W := W') g h => (R.e X Z).hom ≫ (diag g ⊗ₘ diag h) ≫ (R.e Y W').inv
  | _, _, .adjoint g => d.adjoint (diag g)

/-- The reading of a generator diagram is the realization of the reading of the generator. -/
theorem diag_gen {X Y : Word L} (g : Gen X Y) : R.diag read (.gen g) = R.G (read g) :=
  rfl

/-- The reading of an identity diagram is the identity. -/
theorem diag_id (X : Word L) : R.diag read (.id X) = 𝟙 _ :=
  rfl

/-- The reading of a composite diagram is the composite of the readings. -/
theorem diag_comp {X Y Z : Word L} (g : Diagram Gen X Y) (h : Diagram Gen Y Z) :
    R.diag read (.comp g h) = R.diag read g ≫ R.diag read h :=
  rfl

/-- **The reading of the matrix of a diagram of chosen maps is its reading constructor by constructor.** -/
theorem G_read' : ∀ {X Y : Word L} (D : Diagram Gen X Y),
    R.G ⟨(subPalette F Gen read).read' D, subPalette_homSpan_le F Gen read X Y ((subPalette F Gen read).read_mem D)⟩ =
      R.diag read D
  | _, _, .gen g => rfl
  | _, _, .id X => R.G_one X
  | _, _, .assoc X Y Z => R.G_assoc X Y Z
  | _, _, .unitL X => R.G_unitL X
  | _, _, .unitR X => R.G_unitR X
  | _, _, .comp g h => by
    rw [diag, ← G_read' g, ← G_read' h, ← R.G_comp]
    rfl
  | _, _, .tensor g h => by
    rw [diag, ← G_read' g, ← G_read' h, ← R.G_tensor]
    rfl
  | _, _, .adjoint g => by
    rw [diag, ← G_read' g, ← R.G_adjoint]
    rfl

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
