module

public import SymPlGH.Evaluation.Symmetric.OpenedRouting
public import SymPlGH.Evaluation.Symmetric.ReadingTensorPoints

/-!
# The routing of two code legs as a diagram

See Lemma 17.27. The routing of two code legs
(`routeCode`: the second code leg passed back across the first strand) is the reading of one diagram of chosen maps
(`routeDiag`): the associator, the passage back, and the inverse associators. Read constructor by constructor through
the tensor comparisons, the diagram is the routing of the readings (`diag_routeDiag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.GeneratedReading

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {Gen : Word L → Word L → Type}
  (read : ∀ {X Y : Word L}, Gen X Y → F.homSpan X Y)

/-- **The routing of two code legs as a diagram**: `(K A) (K A) → (K K) (A A)`, the second code leg passed back
across the first strand by `hb`. -/
def routeDiag (K A : Word L) (hb : Diagram Gen (.tensor A K) (.tensor K A)) :
    Diagram Gen (.tensor (.tensor K A) (.tensor K A)) (.tensor (.tensor K K) (.tensor A A)) :=
  .comp (.assoc K A (.tensor K A))
    (.comp (.tensor (.id K) (.adjoint (.assoc A K A)))
      (.comp (.tensor (.id K) (.tensor hb (.id A)))
        (.comp (.tensor (.id K) (.assoc K A A)) (.adjoint (.assoc K K (.tensor A A))))))

/-- **The reading of the routing diagram is the routing of the readings** through the tensor comparisons. -/
theorem diag_routeDiag (K A : Word L) (hb : Diagram Gen (.tensor A K) (.tensor K A)) :
    R.diag read (routeDiag K A hb) =
      (R.e (.tensor K A) (.tensor K A)).hom ≫ ((R.e K A).hom ⊗ₘ (R.e K A).hom) ≫
        routeCode ((R.e A K).inv ≫ R.diag read hb ≫ (R.e K A).hom) ≫
          ((R.e K K).inv ⊗ₘ (R.e A A).inv) ≫ (R.e (.tensor K K) (.tensor A A)).inv := by
  simp only [routeDiag, diag, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, R.e_unitary,
    adjoint_e_inv, d.adjoint_associator, Category.assoc, id_tensorHom, tensorHom_id]
  simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc]
  unfold routeCode
  simp only [Category.assoc]
  rw [tensorHom_def (R.e K A).hom, tensorHom_def' (R.e K K).inv]
  simp only [Category.assoc]
  congr 1
  monoidal

end SymPlGH.Evaluation.Symmetric.GeneratedReading
