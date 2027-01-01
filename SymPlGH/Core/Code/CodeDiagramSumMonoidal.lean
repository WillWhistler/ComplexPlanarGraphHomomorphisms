module

public import SymPlGH.Core.Code.CodeDiagramSumTensorObjects
public import SymPlGH.Core.Code.CodeDiagramWordMonoidal

/-!
# Monoidal finite sums of code words

Rebracketing the lexicographic indices rebrackets the corresponding
code words. Naturality is tested at each pair of original summand
addresses and reduces there to the word associator or unitor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory

private theorem heq_of_comp_eqToHom_eq {C : Type} [SmallCategory C]
    {X X' Y Y' : C} (hx : X = X') (hy : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (same : f ≫ eqToHom hy = eqToHom hx ≫ g) :
    HEq f g := by
  subst X' Y'
  exact heq_of_eq (by simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using same)

namespace NumberedMatrixSum

private theorem eqToHom_natural_of_entries {C : Type} [SmallCategory C] [Preadditive C]
    {X X' Y Y' : NumberedMatrixSum C} (hx : X = X') (hy : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'}
    (same : ∀ i j, HEq (entry f i j)
      (entry g (finCongr (congrArg size hx) i) (finCongr (congrArg size hy) j))) :
    f ≫ eqToHom hy = eqToHom hx ≫ g := by
  subst X' Y'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact hom_ext fun i j => eq_of_heq (same i j)

end NumberedMatrixSum

namespace CodeDiagramWord

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

private theorem tensorHom_heq
    {X X' Y Y' Z Z' W W' : CodeDiagramWord S} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Z ⟶ W} {g' : Z' ⟶ W'}
    (hx : X = X') (hy : Y = Y') (hz : Z = Z') (hw : W = W')
    (left : HEq f f') (right : HEq g g') :
    HEq (tensorHom S f g) (tensorHom S f' g') := by
  subst X' Y' Z' W'
  exact heq_of_eq (congrArg₂ (tensorHom S) (eq_of_heq left) (eq_of_heq right))

private theorem tensorHom_assoc_heq {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CodeDiagramWord S}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) :
    HEq (tensorHom S (tensorHom S f g) h) (tensorHom S f (tensorHom S g h)) :=
  heq_of_comp_eqToHom_eq
    (congrArg (CodeDiagramWord.mk (S := S)) (Nat.add_assoc X₁.length X₂.length X₃.length))
    (congrArg (CodeDiagramWord.mk (S := S)) (Nat.add_assoc Y₁.length Y₂.length Y₃.length))
    (MonoidalCategory.associator_naturality f g h)

private theorem tensorHom_leftUnit_heq {X Y : CodeDiagramWord S} (f : X ⟶ Y) :
    HEq (tensorHom S (𝟙 (empty S)) f) f :=
  heq_of_comp_eqToHom_eq
    (congrArg (CodeDiagramWord.mk (S := S)) (Nat.zero_add X.length))
    (congrArg (CodeDiagramWord.mk (S := S)) (Nat.zero_add Y.length))
    (MonoidalCategory.leftUnitor_naturality f)

private theorem tensorHom_rightUnit_heq {X Y : CodeDiagramWord S} (f : X ⟶ Y) :
    HEq (tensorHom S f (𝟙 (empty S))) f :=
  heq_of_comp_eqToHom_eq
    (congrArg (CodeDiagramWord.mk (S := S)) (Nat.add_zero X.length))
    (congrArg (CodeDiagramWord.mk (S := S)) (Nat.add_zero Y.length))
    (MonoidalCategory.rightUnitor_naturality f)

end CodeDiagramWord

namespace CodeDiagramSum

open NumberedMatrixSum

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

private theorem entry_tensorHom_heq {X Y Z W : CodeDiagramSum S} (f : X ⟶ Y) (g : Z ⟶ W)
    (i : Fin X.size) (j : Fin Y.size) (k : Fin Z.size) (l : Fin W.size) :
    HEq (entry (tensorHom S f g) (summandProduct S X Z (i, k)) (summandProduct S Y W (j, l)))
      (CodeDiagramWord.tensorHom S (entry f i j) (entry g k l)) := by
  let p := (summandProduct S X Z).symm (summandProduct S X Z (i, k))
  let q := (summandProduct S Y W).symm (summandProduct S Y W (j, l))
  change HEq (CodeDiagramWord.tensorHom S (entry f p.1 q.1) (entry g p.2 q.2)) _
  have hp : p = (i, k) := Equiv.symm_apply_apply _ _
  have hq : q = (j, l) := Equiv.symm_apply_apply _ _
  rw [hp, hq]

/-- The sum associator retains the lexicographic order of all summands. -/
def assocIso (X Y Z : CodeDiagramSum S) :
    tensorObj S (tensorObj S X Y) Z ≅ tensorObj S X (tensorObj S Y Z) :=
  eqToIso (tensorObj_assoc S X Y Z)

/-- The left unit is the one-summand sum of the empty word. -/
def leftUnitIso (X : CodeDiagramSum S) : tensorObj S (tensorUnit S) X ≅ X :=
  eqToIso (tensorObj_leftUnit S X)

/-- The right unit is the one-summand sum of the empty word. -/
def rightUnitIso (X : CodeDiagramSum S) : tensorObj S X (tensorUnit S) ≅ X :=
  eqToIso (tensorObj_rightUnit S X)

omit [Fintype I] [DecidableEq I] in
private theorem tensorAssoc_address {X Y Z : CodeDiagramSum S}
    (i : Fin X.size) (j : Fin Y.size) (k : Fin Z.size) :
    finCongr (congrArg size (tensorObj_assoc S X Y Z))
      (summandProduct S (tensorObj S X Y) Z (summandProduct S X Y (i, j), k)) =
    summandProduct S X (tensorObj S Y Z) (i, summandProduct S Y Z (j, k)) := by
  apply Fin.ext
  change k.val + Z.size * (j.val + Y.size * i.val) =
    (k.val + Z.size * j.val) + (Y.size * Z.size) * i.val
  ring

theorem CodeDiagramSumMonoidal.assocIso_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CodeDiagramSum S}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) :
    tensorHom S (tensorHom S f g) h ≫ (assocIso S Y₁ Y₂ Y₃).hom =
      (assocIso S X₁ X₂ X₃).hom ≫ tensorHom S f (tensorHom S g h) := by
  refine NumberedMatrixSum.eqToHom_natural_of_entries (tensorObj_assoc S X₁ X₂ X₃)
    (tensorObj_assoc S Y₁ Y₂ Y₃) ?_
  intro i j
  obtain ⟨⟨i₁₂, i₃⟩, rfl⟩ := (summandProduct S (tensorObj S X₁ X₂) X₃).surjective i
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (summandProduct S X₁ X₂).surjective i₁₂
  obtain ⟨⟨j₁₂, j₃⟩, rfl⟩ := (summandProduct S (tensorObj S Y₁ Y₂) Y₃).surjective j
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (summandProduct S Y₁ Y₂).surjective j₁₂
  rw [tensorAssoc_address S i₁ i₂ i₃, tensorAssoc_address S j₁ j₂ j₃]
  exact (entry_tensorHom_heq S (tensorHom S f g) h _ _ _ _).trans
    ((CodeDiagramWord.tensorHom_heq S (tensorObj_summand S X₁ X₂ _ _)
      (tensorObj_summand S Y₁ Y₂ _ _) rfl rfl (entry_tensorHom_heq S f g _ _ _ _) HEq.rfl).trans
      ((CodeDiagramWord.tensorHom_assoc_heq S _ _ _).trans
        ((entry_tensorHom_heq S f (tensorHom S g h) _ _ _ _).trans
          (CodeDiagramWord.tensorHom_heq S rfl rfl (tensorObj_summand S X₂ X₃ _ _)
            (tensorObj_summand S Y₂ Y₃ _ _) HEq.rfl (entry_tensorHom_heq S g h _ _ _ _))).symm))
open CodeDiagramSumMonoidal

theorem CodeDiagramSumMonoidal.leftUnitIso_natural {X Y : CodeDiagramSum S} (f : X ⟶ Y) :
    tensorHom S (𝟙 (tensorUnit S)) f ≫ (leftUnitIso S Y).hom =
      (leftUnitIso S X).hom ≫ f := by
  refine NumberedMatrixSum.eqToHom_natural_of_entries (tensorObj_leftUnit S X)
    (tensorObj_leftUnit S Y) ?_
  intro i j
  obtain ⟨⟨u, i⟩, rfl⟩ := (summandProduct S (tensorUnit S) X).surjective i
  obtain ⟨⟨v, j⟩, rfl⟩ := (summandProduct S (tensorUnit S) Y).surjective j
  have equalUnitSlots : v = u := @Subsingleton.elim (Fin 1) _ v u
  subst v
  have source : finCongr (congrArg size (tensorObj_leftUnit S X))
      (summandProduct S (tensorUnit S) X (u, i)) = i := by
    apply Fin.ext
    change i.val + X.size * u.val = i.val
    rw [Fin.eq_zero (u : Fin 1)]
    simp
  have target : finCongr (congrArg size (tensorObj_leftUnit S Y))
      (summandProduct S (tensorUnit S) Y (u, j)) = j := by
    apply Fin.ext
    change j.val + Y.size * u.val = j.val
    rw [Fin.eq_zero (u : Fin 1)]
    simp
  rw [source, target]
  refine (entry_tensorHom_heq S (𝟙 (tensorUnit S)) f _ _ _ _).trans ?_
  have unitEntry := entry_id_self (tensorUnit S) u
  change entry (𝟙 (tensorUnit S)) u u = 𝟙 (CodeDiagramWord.empty S) at unitEntry
  exact (heq_of_eq (congrArg (fun F => CodeDiagramWord.tensorHom S F (entry f i j)) unitEntry)).trans
    (CodeDiagramWord.tensorHom_leftUnit_heq S (entry f i j))

theorem CodeDiagramSumMonoidal.rightUnitIso_natural {X Y : CodeDiagramSum S} (f : X ⟶ Y) :
    tensorHom S f (𝟙 (tensorUnit S)) ≫ (rightUnitIso S Y).hom =
      (rightUnitIso S X).hom ≫ f := by
  refine NumberedMatrixSum.eqToHom_natural_of_entries (tensorObj_rightUnit S X)
    (tensorObj_rightUnit S Y) ?_
  intro i j
  obtain ⟨⟨i, u⟩, rfl⟩ := (summandProduct S X (tensorUnit S)).surjective i
  obtain ⟨⟨j, v⟩, rfl⟩ := (summandProduct S Y (tensorUnit S)).surjective j
  have equalUnitSlots : v = u := @Subsingleton.elim (Fin 1) _ v u
  subst v
  have source : finCongr (congrArg size (tensorObj_rightUnit S X))
      (summandProduct S X (tensorUnit S) (i, u)) = i := by
    apply Fin.ext
    change u.val + 1 * i.val = i.val
    rw [Fin.eq_zero (u : Fin 1)]
    simp
  have target : finCongr (congrArg size (tensorObj_rightUnit S Y))
      (summandProduct S Y (tensorUnit S) (j, u)) = j := by
    apply Fin.ext
    change u.val + 1 * j.val = j.val
    rw [Fin.eq_zero (u : Fin 1)]
    simp
  rw [source, target]
  refine (entry_tensorHom_heq S f (𝟙 (tensorUnit S)) _ _ _ _).trans ?_
  have unitEntry := entry_id_self (tensorUnit S) u
  change entry (𝟙 (tensorUnit S)) u u = 𝟙 (CodeDiagramWord.empty S) at unitEntry
  exact (heq_of_eq (congrArg (CodeDiagramWord.tensorHom S (entry f i j)) unitEntry)).trans
    (CodeDiagramWord.tensorHom_rightUnit_heq S (entry f i j))

theorem CodeDiagramSumMonoidal.tensorHom_eqToHom {X X' Y Y' : CodeDiagramSum S} (h : X = X') (k : Y = Y') :
    tensorHom S (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ (tensorObj S) h k) := by
  subst X' Y'
  simpa only [eqToHom_refl] using tensorHom_id S X Y

instance : MonoidalCategoryStruct (CodeDiagramSum S) where
  tensorObj := tensorObj S
  whiskerLeft := fun X {_ _} f => tensorHom S (𝟙 X) f
  whiskerRight := fun {_ _} f Y => tensorHom S f (𝟙 Y)
  tensorHom := tensorHom S
  tensorUnit := tensorUnit S
  associator := assocIso S
  leftUnitor := leftUnitIso S
  rightUnitor := rightUnitIso S

instance : MonoidalCategory (CodeDiagramSum S) :=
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
      change (assocIso S X (tensorUnit S) Y).hom ≫ tensorHom S (𝟙 X) (leftUnitIso S Y).hom =
        tensorHom S (rightUnitIso S X).hom (𝟙 Y)
      simp only [assocIso, leftUnitIso, rightUnitIso, eqToIso.hom, ← eqToHom_refl,
        tensorHom_eqToHom, eqToHom_trans])

end CodeDiagramSum

end SymPlGH
