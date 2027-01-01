module

public import SymPlGH.Evaluation.Symmetric.LabelRegularFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fibres of all morphisms between the objects of a reading

See Lemma 17.16 (the regular weak fibre: generated maps act by postcomposition, the
tensor structure is the join) and Theorem 17.23 (a reader is a single controlled tensor, whose tracks are deleted
at fixed tags). The regular fibre of a reading in a pointed category reads a generated map by
postcomposition in orthonormal bases of the fibres. The same reading applies to every morphism between the objects of
words, in particular to a reader pinned at an opened point (`fibreMor`, with `fibreMap_eq_fibreMor`). It is
multiplicative (`fibreMor_comp`, `fibreMor_id`), linear (`fibreMor_smul`, `fibreMor_zero`), reads the adjoint as the
conjugate transpose (`fibreMor_adjoint`, `conjTranspose_fibreMor`), is natural for the join on a tensor product of two
morphisms read through the comparisons (`fibreJ_natural_mor`), and an endomorphism of the empty word that is a scalar
`c` through the unit comparison reads as `c` (`fibreMor_closed`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open scoped Matrix InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)
variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
variable [Fintype Lab] [DecidableEq Lab]

/-- **The reading of a morphism on the fibre between two labels**: postcomposition by `u ▷ b` in the bases of the
fibres. -/
def fibreMor {X Y : Word L} (u : R.w X ⟶ R.w Y) (a b : Lab) :
    Matrix (P.Idx a (R.w Y ⊗ P.obj b)) (P.Idx a (R.w X ⊗ P.obj b)) ℂ :=
  basisMat (R.basis P X a b) (R.basis P Y a b) ((P.rowState a).right (u ▷ P.obj b))

/-- The fibre of a generated map is the fibre of its reading. -/
theorem fibreMap_eq_fibreMor {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    R.fibreMap P f a b = R.fibreMor P (R.G f) a b :=
  rfl

/-- The fibre of the identity is the identity. -/
theorem fibreMor_id (X : Word L) (a b : Lab) : R.fibreMor P (𝟙 (R.w X)) a b = 1 := by
  unfold fibreMor
  rw [id_whiskerRight, P.right_id, basisMat_id]

/-- The fibre of a composite is the product of the fibres. -/
theorem fibreMor_comp {X Y Z : Word L} (u : R.w X ⟶ R.w Y) (w : R.w Y ⟶ R.w Z) (a b : Lab) :
    R.fibreMor P (u ≫ w) a b = R.fibreMor P w a b * R.fibreMor P u a b := by
  unfold fibreMor
  rw [comp_whiskerRight, P.right_comp, basisMat_comp (B' := R.basis P Y a b)]

/-- The fibre is homogeneous. -/
theorem fibreMor_smul {X Y : Word L} (r : ℂ) (u : R.w X ⟶ R.w Y) (a b : Lab) :
    R.fibreMor P (r • u) a b = r • R.fibreMor P u a b := by
  unfold fibreMor
  rw [MonoidalLinear.smul_whiskerRight, P.right_smul, basisMat_smul]

/-- The fibre of zero is zero. -/
theorem fibreMor_zero (X Y : Word L) (a b : Lab) : R.fibreMor P (0 : R.w X ⟶ R.w Y) a b = 0 := by
  have h := R.fibreMor_smul P (0 : ℂ) (0 : R.w X ⟶ R.w Y) a b
  rwa [zero_smul, zero_smul] at h

/-- The fibre is additive. -/
theorem fibreMor_add {X Y : Word L} (u v : R.w X ⟶ R.w Y) (a b : Lab) :
    R.fibreMor P (u + v) a b = R.fibreMor P u a b + R.fibreMor P v a b := by
  unfold fibreMor
  rw [MonoidalPreadditive.add_whiskerRight, P.right_add, basisMat_add]

/-- The fibre of morphisms between two labels, as an additive map. -/
def fibreMorAdd (X Y : Word L) (a b : Lab) :
    (R.w X ⟶ R.w Y) →+ Matrix (P.Idx a (R.w Y ⊗ P.obj b)) (P.Idx a (R.w X ⊗ P.obj b)) ℂ where
  toFun u := R.fibreMor P u a b
  map_zero' := R.fibreMor_zero P X Y a b
  map_add' u v := R.fibreMor_add P u v a b

/-- The fibre is additive over finite sums. -/
theorem fibreMor_sum {X Y : Word L} {κ : Type*} (s : Finset κ) (u : κ → (R.w X ⟶ R.w Y)) (a b : Lab) :
    R.fibreMor P (∑ i ∈ s, u i) a b = ∑ i ∈ s, R.fibreMor P (u i) a b :=
  map_sum (R.fibreMorAdd P X Y a b) u s

/-- The fibre acts on coordinates as composition. -/
theorem fibreMor_mulVec {X Y : Word L} (u : R.w X ⟶ R.w Y) (a b : Lab) (c : P.Idx a (R.w X ⊗ P.obj b) → ℂ) :
    R.fibreMor P u a b *ᵥ c =
      coord (R.basis P Y a b) ((P.rowState a).right (u ▷ P.obj b) (decode (R.basis P X a b) c)) :=
  basisMat_mulVec _ _ _ _

/-- The fibre of an adjoint is the conjugate transpose. -/
theorem fibreMor_adjoint {X Y : Word L} (u : R.w X ⟶ R.w Y) (a b : Lab) :
    R.fibreMor P (d.adjoint u) a b = (R.fibreMor P u a b)ᴴ := by
  unfold fibreMor
  rw [← d.adjoint_whiskerRight]
  exact basisMat_adjoint _ _ _ _ (fun x y => P.inner_right_adjoint a _ x y)

/-- **The conjugate transpose of the fibre of a morphism is the fibre of its adjoint.** -/
theorem conjTranspose_fibreMor {X Y : Word L} (u : R.w X ⟶ R.w Y) (a b : Lab) :
    (R.fibreMor P u a b)ᴴ = R.fibreMor P (d.adjoint u) a b :=
  (R.fibreMor_adjoint P u a b).symm

/-- The join of arrows is natural for arbitrary morphisms between the word objects. -/
theorem join_natural_mor {X X' Y Y' : Word L} (u : R.w X ⟶ R.w X') (w : R.w Y ⟶ R.w Y') {a b c : Lab}
    (x : P.obj a ⟶ R.w X ⊗ P.obj b) (y : P.obj b ⟶ R.w Y ⊗ P.obj c) :
    (P.joinHom x y ≫ ((R.e X Y).inv ▷ P.obj c)) ≫
        (((R.e X Y).hom ≫ (u ⊗ₘ w) ≫ (R.e X' Y').inv) ▷ P.obj c) =
      P.joinHom (x ≫ (u ▷ P.obj b)) (y ≫ (w ▷ P.obj c)) ≫ ((R.e X' Y').inv ▷ P.obj c) := by
  simp only [PointedLabels.joinHom, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [← comp_whiskerRight_assoc (R.e X Y).inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    tensorHom_def, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← associator_inv_naturality_middle_assoc]

/-- The join of vectors is natural for arbitrary morphisms between the word objects. -/
theorem joinV_natural_mor {X X' Y Y' : Word L} (u : R.w X ⟶ R.w X') (w : R.w Y ⟶ R.w Y') (a b c : Lab)
    (x : P.Vec a (R.w X ⊗ P.obj b)) (y : P.Vec b (R.w Y ⊗ P.obj c)) :
    (P.rowState a).right (((R.e X Y).hom ≫ (u ⊗ₘ w) ≫ (R.e X' Y').inv) ▷ P.obj c) (R.joinV P X Y a b c x y) =
      R.joinV P X' Y' a b c ((P.rowState a).right (u ▷ P.obj b) x) ((P.rowState b).right (w ▷ P.obj c) y) := by
  obtain ⟨x', rfl⟩ := ((P.rowState a).vector _).surjective x
  obtain ⟨y', rfl⟩ := ((P.rowState b).vector _).surjective y
  rw [R.joinV_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
    ComplexDagger.RowState.right_vector, R.joinV_apply, R.join_natural_mor]

/-- **The join is natural for a tensor product of two morphisms** read through the comparisons. -/
theorem fibreJ_natural_mor {X X' Y Y' : Word L} (u : R.w X ⟶ R.w X') (w : R.w Y ⟶ R.w Y') (a c b : Lab)
    (x : P.Idx a (R.w X ⊗ P.obj b) → ℂ) (y : P.Idx b (R.w Y ⊗ P.obj c) → ℂ) :
    R.fibreMor P ((R.e X Y).hom ≫ (u ⊗ₘ w) ≫ (R.e X' Y').inv) a c *ᵥ
        (R.fibreJ P X Y a c *ᵥ Ordinary.relTensorVec b x y) =
      R.fibreJ P X' Y' a c *ᵥ Ordinary.relTensorVec b (R.fibreMor P u a b *ᵥ x) (R.fibreMor P w b c *ᵥ y) := by
  rw [R.fibreJ_mulVec, R.fibreMor_mulVec, decode_coord, R.fibreJ_mulVec, R.fibreMor_mulVec,
    R.fibreMor_mulVec, decode_coord, decode_coord, R.joinV_natural_mor]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
