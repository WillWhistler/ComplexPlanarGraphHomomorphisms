module

public import Mathlib.Tactic

/-!
# Ordering three disjoint blocks of a finite coordinate type

Two disjoint coordinate predicates and their complement give an
explicit equivalence from an initial finite block, a second finite
block, and a hidden suffix to the original coordinate type. This is
used to project a primitive-positive operation-table relation onto
the two blocks governing the Mal'tsev identities.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

/-- Two disjoint visible coordinate blocks in a finite index type;
all other coordinates form the hidden block. -/
structure FiniteCoordinatePartition (I : Type*) where
  left : I → Prop
  right : I → Prop
  disjoint : ∀ i, ¬ (left i ∧ right i)

namespace FiniteCoordinatePartition

variable {I : Type*} [Fintype I]
    (partition : FiniteCoordinatePartition I)

/-- The coordinates of the left block. -/
abbrev Left := {i : I // partition.left i}
/-- The coordinates of the right block. -/
abbrev Right := {i : I // partition.right i}
/-- The coordinates in neither the left nor the right block. -/
abbrev Hidden := {i : I //
  ¬ partition.left i ∧ ¬ partition.right i}

/-- Classify each coordinate into its unique block. -/
noncomputable def classify (i : I) :
    Left partition ⊕ Right partition ⊕ Hidden partition :=
  if hleft : partition.left i then
    Sum.inl ⟨i, hleft⟩
  else if hright : partition.right i then
    Sum.inr (Sum.inl ⟨i, hright⟩)
  else Sum.inr (Sum.inr ⟨i, hleft, hright⟩)

/-- The coordinate of an element of one of the three blocks. -/
noncomputable def unclassify :
    Left partition ⊕ Right partition ⊕ Hidden partition → I
  | .inl i => i.1
  | .inr (.inl i) => i.1
  | .inr (.inr i) => i.1

omit [Fintype I] in
/-- Unclassifying a classified index recovers it. -/
theorem unclassify_classify (i : I) :
    partition.unclassify (partition.classify i) = i := by
  by_cases hleft : partition.left i
  · simp [classify, unclassify, hleft]
  · by_cases hright : partition.right i
    · simp [classify, unclassify, hleft, hright]
    · simp [classify, unclassify, hleft, hright]

omit [Fintype I] in
/-- Classifying an unclassified index recovers it. -/
theorem classify_unclassify
    (i : Left partition ⊕ Right partition ⊕ Hidden partition) :
    partition.classify (partition.unclassify i) = i := by
  rcases i with i | i
  · simp [classify, unclassify, i.property]
  rcases i with i | i
  · have hnotLeft : ¬ partition.left i.1 := by
      intro hleft
      exact partition.disjoint i.1 ⟨hleft, i.property⟩
    simp [classify, unclassify, hnotLeft, i.property]
  · simp [classify, unclassify,
      i.property.1, i.property.2]

/-- The coordinates are the disjoint union of the three blocks. -/
noncomputable def classifyEquiv :
    I ≃ Left partition ⊕ Right partition ⊕ Hidden partition where
  toFun := partition.classify
  invFun := partition.unclassify
  left_inv := partition.unclassify_classify
  right_inv := partition.classify_unclassify

/-- Order the left, right, and hidden blocks consecutively. -/
noncomputable def orderedEquiv :
    Fin ((Fintype.card (Left partition) +
      Fintype.card (Right partition)) +
        Fintype.card (Hidden partition)) ≃ I := by
  let a := Fintype.card (Left partition)
  let b := Fintype.card (Right partition)
  let c := Fintype.card (Hidden partition)
  let outer : Fin ((a + b) + c) ≃
      Fin (a + b) ⊕ Fin c := finSumFinEquiv.symm
  let inner : Fin (a + b) ⊕ Fin c ≃
      (Fin a ⊕ Fin b) ⊕ Fin c :=
    Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)
  let typed : (Fin a ⊕ Fin b) ⊕ Fin c ≃
      (Left partition ⊕ Right partition) ⊕
        Hidden partition :=
    Equiv.sumCongr
      (Equiv.sumCongr
        (Fintype.equivFin (Left partition)).symm
        (Fintype.equivFin (Right partition)).symm)
      (Fintype.equivFin (Hidden partition)).symm
  exact (((outer.trans inner).trans typed).trans
    (Equiv.sumAssoc (Left partition)
      (Right partition) (Hidden partition))).trans
    partition.classifyEquiv.symm

/-- The ordered equivalence sends the `i`-th index of the left block, placed first, to the `i`-th
    left coordinate. -/
theorem orderedEquiv_left
    (i : Fin (Fintype.card (Left partition))) :
    partition.orderedEquiv
      (Fin.castAdd (Fintype.card (Hidden partition))
        (Fin.castAdd (Fintype.card (Right partition)) i)) =
      ((Fintype.equivFin (Left partition)).symm i).1 := by
  simp [orderedEquiv, finSumFinEquiv_symm_apply_castAdd,
    unclassify, classifyEquiv]

/-- The ordered equivalence sends the `i`-th index of the right block, placed after the left block,
    to the `i`-th right coordinate. -/
theorem orderedEquiv_right
    (i : Fin (Fintype.card (Right partition))) :
    partition.orderedEquiv
      (Fin.castAdd (Fintype.card (Hidden partition))
        (Fin.natAdd (Fintype.card (Left partition)) i)) =
      ((Fintype.equivFin (Right partition)).symm i).1 := by
  simp [orderedEquiv, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,
    unclassify, classifyEquiv]

variable {D : Type*}

/-- Values of a full assignment on the left block, in finite order. -/
noncomputable def leftValues (assignment : I → D) :
    Fin (Fintype.card (Left partition)) → D :=
  fun i => assignment
    (partition.orderedEquiv
      (Fin.castAdd (Fintype.card (Hidden partition))
        (Fin.castAdd (Fintype.card (Right partition)) i)))

/-- Values of a full assignment on the right block. -/
noncomputable def rightValues (assignment : I → D) :
    Fin (Fintype.card (Right partition)) → D :=
  fun i => assignment
    (partition.orderedEquiv
      (Fin.castAdd (Fintype.card (Hidden partition))
        (Fin.natAdd (Fintype.card (Left partition)) i)))

/-- Values of a full assignment on the hidden block. -/
noncomputable def hiddenValues (assignment : I → D) :
    Fin (Fintype.card (Hidden partition)) → D :=
  fun i => assignment
    (partition.orderedEquiv
      (Fin.natAdd
        (Fintype.card (Left partition) +
          Fintype.card (Right partition)) i))

/-- Assemble three ordered coordinate blocks into a full assignment. -/
noncomputable def assemble
    (left : Fin (Fintype.card (Left partition)) → D)
    (right : Fin (Fintype.card (Right partition)) → D)
    (hidden : Fin (Fintype.card (Hidden partition)) → D) :
    I → D :=
  (Fin.append (Fin.append left right) hidden) ∘
    partition.orderedEquiv.symm

/-- The left values of an assembled assignment are the given left values. -/
@[simp] theorem leftValues_assemble
    (left : Fin (Fintype.card (Left partition)) → D)
    (right : Fin (Fintype.card (Right partition)) → D)
    (hidden : Fin (Fintype.card (Hidden partition)) → D) :
    partition.leftValues
      (partition.assemble left right hidden) = left := by
  funext i
  simp [leftValues, assemble]

/-- The right values of an assembled assignment are the given right values. -/
@[simp] theorem rightValues_assemble
    (left : Fin (Fintype.card (Left partition)) → D)
    (right : Fin (Fintype.card (Right partition)) → D)
    (hidden : Fin (Fintype.card (Hidden partition)) → D) :
    partition.rightValues
      (partition.assemble left right hidden) = right := by
  funext i
  simp [rightValues, assemble]

/-- The hidden values of an assembled vector are the hidden part. -/
@[simp] theorem hiddenValues_assemble
    (left : Fin (Fintype.card (Left partition)) → D)
    (right : Fin (Fintype.card (Right partition)) → D)
    (hidden : Fin (Fintype.card (Hidden partition)) → D) :
    partition.hiddenValues
      (partition.assemble left right hidden) = hidden := by
  funext i
  simp [hiddenValues, assemble]

/-- Assembling the left and right values of an assignment recovers it. -/
theorem assemble_values (assignment : I → D) :
    partition.assemble
      (partition.leftValues assignment)
      (partition.rightValues assignment)
      (partition.hiddenValues assignment) = assignment := by
  let ordered := assignment ∘ partition.orderedEquiv
  have hinner :
      Fin.append
        (partition.leftValues assignment)
        (partition.rightValues assignment) =
      fun i : Fin (Fintype.card (Left partition) +
          Fintype.card (Right partition)) =>
        ordered (Fin.castAdd
          (Fintype.card (Hidden partition)) i) := by
    unfold leftValues rightValues
    simpa only [ordered, Function.comp_apply] using
      (Fin.append_castAdd_natAdd
        (f := fun i : Fin
          (Fintype.card (Left partition) +
            Fintype.card (Right partition)) =>
          ordered (Fin.castAdd
            (Fintype.card (Hidden partition)) i)))
  have houter :
      Fin.append
        (Fin.append
          (partition.leftValues assignment)
          (partition.rightValues assignment))
        (partition.hiddenValues assignment) = ordered := by
    rw [hinner]
    unfold hiddenValues
    simpa only [ordered, Function.comp_apply] using
      (Fin.append_castAdd_natAdd (f := ordered))
  funext i
  have h := congrFun houter (partition.orderedEquiv.symm i)
  simpa only [assemble, Function.comp_apply, ordered,
    Equiv.apply_symm_apply] using h

end FiniteCoordinatePartition
end SymPlGH
