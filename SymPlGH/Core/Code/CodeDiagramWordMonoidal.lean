module

public import SymPlGH.Core.Code.CodeDiagramWordCategory
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal structure on ordered code words

Tensor products concatenate the ordered words. The associator and
unitors rebracket those same coordinates. Their coherence is the
coherence of the reindexings of one ordered finite tuple.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramWord

open CategoryTheory
open scoped Matrix

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem eq_of_length_eq {X Y : CodeDiagramWord S} (h : X.length = Y.length) : X = Y := by
  cases X
  cases Y
  congr

/-- The associator keeps the original left-to-right wire order. -/
def assocIso (X Y Z : CodeDiagramWord S) :
    tensorObj S (tensorObj S X Y) Z ≅ tensorObj S X (tensorObj S Y Z) :=
  eqToIso (eq_of_length_eq S (Nat.add_assoc X.length Y.length Z.length))

/-- Remove the empty word on the left. -/
def leftUnitIso (X : CodeDiagramWord S) : tensorObj S (empty S) X ≅ X :=
  eqToIso (eq_of_length_eq S (Nat.zero_add X.length))

/-- Remove the empty word on the right. -/
def rightUnitIso (X : CodeDiagramWord S) : tensorObj S X (empty S) ≅ X :=
  eqToIso (eq_of_length_eq S (Nat.add_zero X.length))

/-- Precomposing with a transport along an equality of words reindexes the matrix reading. -/
theorem matrixRead_eqToHom_comp {X Y Z : CodeDiagramWord S} (h : X = Y) (f : Y ⟶ Z)
    (y : CodeWordIndex I Z.length) (x : CodeWordIndex I X.length) :
    matrixRead S X Z (eqToHom h ≫ f) y x =
      matrixRead S Y Z f y (x ∘ Fin.cast (congrArg CodeDiagramWord.length h.symm)) := by
  subst Y
  simp

/-- Postcomposing with a transport along an equality of words reindexes the matrix reading. -/
theorem matrixRead_comp_eqToHom {X Y Z : CodeDiagramWord S} (h : Y = Z) (f : X ⟶ Y)
    (y : CodeWordIndex I Z.length) (x : CodeWordIndex I X.length) :
    matrixRead S X Z (f ≫ eqToHom h) y x =
      matrixRead S X Y f (y ∘ Fin.cast (congrArg CodeDiagramWord.length h)) x := by
  subst Z
  simp

/-- The tensor product of two transports is the transport along the tensor product of the
    equalities. -/
theorem tensorHom_eqToHom {X X' Y Y' : CodeDiagramWord S} (h : X = X') (k : Y = Y') :
    tensorHom S (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ (tensorObj S) h k) := by
  subst X' Y'
  simpa only [eqToHom_refl] using tensorHom_id S X Y

omit [Fintype I] [DecidableEq I] in
private theorem append_associated {a b c : ℕ}
    (x : CodeWordIndex I a) (y : CodeWordIndex I b) (z : CodeWordIndex I c) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm =
      Fin.append x (Fin.append y z) := by
  funext i
  rw [Function.comp_apply, Fin.append_assoc, Function.comp_apply]
  exact congrArg _ (Fin.ext rfl)

theorem CodeDiagramWordMonoidal.assocIso_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CodeDiagramWord S}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) :
    tensorHom S (tensorHom S f g) h ≫ (assocIso S Y₁ Y₂ Y₃).hom =
      (assocIso S X₁ X₂ X₃).hom ≫ tensorHom S f (tensorHom S g h) := by
  apply matrixRead_injective S _ _
  ext y x
  obtain ⟨⟨y₁, y₂₃⟩, rfl⟩ := (Fin.appendEquiv Y₁.length (Y₂.length + Y₃.length)).surjective y
  obtain ⟨⟨y₂, y₃⟩, rfl⟩ := (Fin.appendEquiv Y₂.length Y₃.length).surjective y₂₃
  obtain ⟨⟨x₁₂, x₃⟩, rfl⟩ := (Fin.appendEquiv (X₁.length + X₂.length) X₃.length).surjective x
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (Fin.appendEquiv X₁.length X₂.length).surjective x₁₂
  simp only [assocIso, eqToIso.hom]
  refine (matrixRead_comp_eqToHom S _ _ _ _).trans ?_
  refine Eq.trans ?_ (matrixRead_eqToHom_comp S _ _ _ _).symm
  change
    codeWordKronecker (codeWordKronecker (matrixRead S _ _ f) (matrixRead S _ _ g))
      (matrixRead S _ _ h)
      (Fin.append y₁ (Fin.append y₂ y₃) ∘ Fin.cast (Nat.add_assoc _ _ _))
      (Fin.append (Fin.append x₁ x₂) x₃) =
    codeWordKronecker (matrixRead S _ _ f)
      (codeWordKronecker (matrixRead S _ _ g) (matrixRead S _ _ h))
      (Fin.append y₁ (Fin.append y₂ y₃))
      (Fin.append (Fin.append x₁ x₂) x₃ ∘ Fin.cast (Nat.add_assoc _ _ _).symm)
  rw [← Fin.append_assoc y₁ y₂ y₃, append_associated]
  simp only [codeWordKronecker_append, mul_assoc]
open CodeDiagramWordMonoidal

theorem CodeDiagramWordMonoidal.leftUnitIso_natural {X Y : CodeDiagramWord S} (f : X ⟶ Y) :
    tensorHom S (𝟙 (empty S)) f ≫ (leftUnitIso S Y).hom =
      (leftUnitIso S X).hom ≫ f := by
  apply matrixRead_injective S _ _
  ext y x
  obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv 0 X.length).surjective x
  obtain rfl : u = (Fin.elim0 : CodeWordIndex I 0) := funext fun i => i.elim0
  simp only [leftUnitIso, eqToIso.hom]
  refine (matrixRead_comp_eqToHom S _ _ _ _).trans ?_
  refine Eq.trans ?_ (matrixRead_eqToHom_comp S _ _ _ _).symm
  change codeWordKronecker (1 : CodeWordMatrix I 0 0) (matrixRead S _ _ f)
    (y ∘ Fin.cast (Nat.zero_add Y.length)) (Fin.append Fin.elim0 v) =
      matrixRead S _ _ f y (Fin.append Fin.elim0 v ∘ Fin.cast (Nat.zero_add X.length).symm)
  rw [← Fin.elim0_append y, codeWordKronecker_append, Matrix.one_apply_eq, one_mul, Fin.elim0_append]
  congr 1

theorem CodeDiagramWordMonoidal.rightUnitIso_natural {X Y : CodeDiagramWord S} (f : X ⟶ Y) :
    tensorHom S f (𝟙 (empty S)) ≫ (rightUnitIso S Y).hom =
      (rightUnitIso S X).hom ≫ f := by
  apply matrixRead_injective S _ _
  ext y x
  obtain ⟨⟨v, u⟩, rfl⟩ := (Fin.appendEquiv X.length 0).surjective x
  obtain rfl : u = (Fin.elim0 : CodeWordIndex I 0) := funext fun i => i.elim0
  simp only [rightUnitIso, eqToIso.hom]
  refine (matrixRead_comp_eqToHom S _ _ _ _).trans ?_
  refine Eq.trans ?_ (matrixRead_eqToHom_comp S _ _ _ _).symm
  change codeWordKronecker (matrixRead S _ _ f) (1 : CodeWordMatrix I 0 0)
    (y ∘ Fin.cast (Nat.add_zero Y.length)) (Fin.append v Fin.elim0) =
      matrixRead S _ _ f y (Fin.append v Fin.elim0 ∘ Fin.cast (Nat.add_zero X.length).symm)
  rw [← Fin.append_elim0 y, codeWordKronecker_append, Matrix.one_apply_eq, mul_one, Fin.append_elim0]
  congr 1

instance : MonoidalCategoryStruct (CodeDiagramWord S) where
  tensorObj := tensorObj S
  whiskerLeft := fun X {_ _} f => tensorHom S (𝟙 X) f
  whiskerRight := fun {_ _} f Y => tensorHom S f (𝟙 Y)
  tensorHom := tensorHom S
  tensorUnit := empty S
  associator := assocIso S
  leftUnitor := leftUnitIso S
  rightUnitor := rightUnitIso S

instance : MonoidalCategory (CodeDiagramWord S) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id S)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (tensorHom_comp S f₁ g₁ f₂ g₂).symm)
    (associator_naturality := assocIso_natural S)
    (leftUnitor_naturality := leftUnitIso_natural S)
    (rightUnitor_naturality := rightUnitIso_natural S)
    (pentagon := fun W X Y Z => by
      change tensorHom S (assocIso S W X Y).hom (𝟙 Z) ≫
        (assocIso S W (tensorObj S X Y) Z).hom ≫ tensorHom S (𝟙 W) (assocIso S X Y Z).hom =
        (assocIso S (tensorObj S W X) Y Z).hom ≫ (assocIso S W X (tensorObj S Y Z)).hom
      simp only [assocIso, eqToIso.hom, ← eqToHom_refl, tensorHom_eqToHom, eqToHom_trans])
    (triangle := fun X Y => by
      change (assocIso S X (empty S) Y).hom ≫ tensorHom S (𝟙 X) (leftUnitIso S Y).hom =
        tensorHom S (rightUnitIso S X).hom (𝟙 Y)
      simp only [assocIso, leftUnitIso, rightUnitIso, eqToIso.hom, ← eqToHom_refl,
        tensorHom_eqToHom, eqToHom_trans])

end SymPlGH.CodeDiagramWord
