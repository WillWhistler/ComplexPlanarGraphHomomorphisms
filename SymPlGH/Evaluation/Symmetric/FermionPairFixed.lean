module

public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre
public import SymPlGH.Evaluation.Ordinary.FermionJ0Fibre

/-!
# Maps fixing the fibre over the pairs

A generated map whose reading fixes, by whiskering, every arrow
from a first label `(b, false)` into the word followed by a label of the same pair, is the identity on the fibre over
the pairs at `(b, b)` (`GeneratedReading.pairFibre_map_eq_one`). In particular, when the reading of the map is the
range projection `ι† ι` of an isometry whose range fixes these arrows (the support condition of the neutral frame at
the cut), the map is the identity there (`GeneratedReading.pairFibre_map_eq_one_of_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (RegularFermionFibre)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε)

namespace GeneratedReading

variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **A map whose reading fixes the arrows from the first label of a pair is the identity on the fibre over the
pairs** at that pair. -/
theorem pairFibre_map_eq_one {X : Word L} (g : F.homSpan X X) (b : J₀)
    (hfix : ∀ (s : Bool) (h : P.obj (b, false) ⟶ R.w X ⊗ P.obj (b, s)), h ≫ (R.G g ▷ P.obj (b, s)) = h) :
    (R.fermionFibre Mv).pairFibre.map g b b = 1 := by
  rw [RegularFermionFibre.pairFibre_map]
  have h1 : ∀ s : Bool, (R.fermionFibre Mv).map g (b, false) (b, s) = 1 := fun s => by
    have hid : (P.rowState (b, false)).right (R.G g ▷ P.obj (b, s)) = LinearMap.id := by
      ext x
      obtain ⟨u, rfl⟩ := ((P.rowState (b, false)).vector _).surjective x
      rw [ComplexDagger.RowState.right_vector, hfix s u, LinearMap.id_apply]
    show basisMat (R.basis P X (b, false) (b, s)) (R.basis P X (b, false) (b, s))
      ((P.rowState (b, false)).right (R.G g ▷ P.obj (b, s))) = 1
    rw [hid, basisMat_id]
  simp only [h1]
  exact Matrix.blockDiagonal'_one

/-- **A map read as the range projection of an isometry fixing the arrows from the first label of a pair is the
identity on the fibre over the pairs** at that pair. -/
theorem pairFibre_map_eq_one_of_range {X : Word L} (g : F.homSpan X X) {N : Q} (ι : N ⟶ R.w X)
    (hg : R.G g = d.adjoint ι ≫ ι) (b : J₀)
    (hsupp : ∀ (s : Bool) (h : P.obj (b, false) ⟶ R.w X ⊗ P.obj (b, s)),
      h ≫ ((d.adjoint ι ≫ ι) ▷ P.obj (b, s)) = h) :
    (R.fermionFibre Mv).pairFibre.map g b b = 1 :=
  R.pairFibre_map_eq_one Mv g b fun s h => by rw [hg]; exact hsupp s h

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
