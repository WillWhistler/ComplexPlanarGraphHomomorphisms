module

public import SymPlGH.Evaluation.Ordinary.Record.Kronecker

/-!
# The tensor structure of the labelled fibre as matrices

Lemma 17.16: the tensor structure `J` of the labelled fibre is natural and associative.
The fibre axioms state these on relative tensor products of vectors (`relTensorVec`); here
they are restated as identities of matrices on the relative tensor product
`RelIdx X Y a c = Σ b, Idx X a b × Idx Y b c`, where the relative tensor product of two
label-block families is the block-diagonal Kronecker product (`relKron`).

* `J_natural_matrix`: `F'(f ⊗ g) J = J (F'(f) ⊗_{k^{J₀}} F'(g))`.
* `map_unitary`: the fibre of a generated unitary is unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary
open Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

/-- The relative tensor product of two families of label blocks, at the outer labels `a, c`. -/
def relKron {X Y X' Y' : Word L} (A : ∀ a b, Matrix (Φ.Idx X' a b) (Φ.Idx X a b) ℂ)
    (B : ∀ a b, Matrix (Φ.Idx Y' a b) (Φ.Idx Y a b) ℂ) (a c : J₀) :
    Matrix (RelIdx Φ X' Y' a c) (RelIdx Φ X Y a c) ℂ :=
  blockDiagonal' fun b => A a b ⊗ₖ B b c

/-- The relative tensor of two basis vectors is the basis vector at the pair. -/
theorem relTensorVec_single {X Y : Word L} {a c : J₀} (b : J₀) (i : Φ.Idx X a b) (j : Φ.Idx Y b c) :
    relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b
      (Pi.single i 1) (Pi.single j 1) = Pi.single (⟨b, (i, j)⟩ : RelIdx Φ X Y a c) 1 := by
  funext ⟨b', i', j'⟩
  by_cases h : b' = b
  · subst h
    simp only [relTensorVec, ↓reduceDIte]
    by_cases hi : i' = i
    · by_cases hj : j' = j
      · subst hi hj
        simp
      · simp [Pi.single_apply, hj]
    · simp [Pi.single_apply, hi]
  · simp only [relTensorVec, h, ↓reduceDIte]
    have h' : ¬ (⟨b', (i', j')⟩ : RelIdx Φ X Y a c) = ⟨b, (i, j)⟩ :=
      fun e => h (Sigma.mk.inj_iff.mp e).1
    rw [Pi.single_apply]
    simp only [h', ↓reduceIte]

/-- The relative Kronecker product applied to a basis vector is the relative tensor of the images. -/
theorem relKron_mulVec_single {X Y X' Y' : Word L} (A : ∀ a b, Matrix (Φ.Idx X' a b) (Φ.Idx X a b) ℂ)
    (B : ∀ a b, Matrix (Φ.Idx Y' a b) (Φ.Idx Y a b) ℂ) {a c : J₀} (b : J₀) (i : Φ.Idx X a b)
    (j : Φ.Idx Y b c) :
    relKron Φ A B a c *ᵥ Pi.single (⟨b, (i, j)⟩ : RelIdx Φ X Y a c) 1 =
      relTensorVec (I₁ := fun m => Φ.Idx X' a m) (I₂ := fun m => Φ.Idx Y' m c) b
        (A a b *ᵥ Pi.single i 1) (B b c *ᵥ Pi.single j 1) := by
  funext ⟨b', i', j'⟩
  rw [mulVec_single_one]
  by_cases h : b' = b
  · subst h
    simp [relKron, relTensorVec, blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply]
  · simp [relKron, relTensorVec, blockDiagonal'_apply_ne _ _ _ h, h]

omit [DecidableEq J₀] in
/-- Matrices agreeing on all basis vectors are equal. -/
theorem ext_of_mulVec_single {m k : Type} [Fintype k] [DecidableEq k] {M N : Matrix m k ℂ}
    (h : ∀ j, M *ᵥ Pi.single j 1 = N *ᵥ Pi.single j 1) : M = N := by
  ext r j
  have := congrFun (h j) r
  simpa [mulVec_single_one] using this

/-- **Naturality of `J` as a matrix identity** (Lemma 17.16). -/
theorem J_natural_matrix {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c : J₀) :
    Φ.map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c * Φ.J X Y a c =
      Φ.J X' Y' a c * relKron Φ (fun a b => Φ.map f a b) (fun a b => Φ.map g a b) a c := by
  refine ext_of_mulVec_single fun ⟨b, (i, j)⟩ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, relKron_mulVec_single, ← relTensorVec_single]
  exact Φ.j_natural f g a c b _ _

/-- The fibre of a generated map whose matrix is unitary is unitary. -/
theorem map_unitary {X Y : Word L} (u : F.homSpan X Y) (hu : u.1ᴴ * u.1 = 1) (hu' : u.1 * u.1ᴴ = 1)
    (a b : J₀) :
    (Φ.map u a b)ᴴ * Φ.map u a b = 1 ∧ Φ.map u a b * (Φ.map u a b)ᴴ = 1 := by
  constructor
  · rw [← Φ.map_adjoint, ← Φ.map_comp]
    have : (⟨u.1ᴴ * u.1, F.comp_mem u.2 (F.adjoint_mem u.2)⟩ : F.homSpan X X) = ⟨1, F.one_mem X⟩ :=
      Subtype.ext hu
    rw [this, Φ.map_one]
  · rw [← Φ.map_adjoint, ← Φ.map_comp]
    have : (⟨u.1 * u.1ᴴ, F.comp_mem (F.adjoint_mem u.2) u.2⟩ : F.homSpan Y Y) = ⟨1, F.one_mem Y⟩ :=
      Subtype.ext hu'
    rw [this, Φ.map_one]

end SymPlGH.Evaluation.Ordinary.TypedRecord
