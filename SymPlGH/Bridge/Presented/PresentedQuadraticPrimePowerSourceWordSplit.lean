module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerMixedOrderSpanning

/-!
# Source coefficient words at a paid cyclic or pair pivot

A current mixed-order Smith generator word may be redundant. The
physical pivot deletes one or two named coordinates, and the
corresponding coordinate insertion equivalence transports the
original surjective source word into the selected-block-plus-
survivors form used by the unit-Gram spanning theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open SymPlGH.Encoding.FinRemoval
open scoped Classical

/-- The unique coordinate of a one-generator block, as an additive
equivalence. -/
def groupCopyFinOneScalarAddEquiv
    {R : Type*} [AddCommGroup R] :
    (Fin 1 → R) ≃+ R where
  toEquiv := {
    toFun := fun word => word 0
    invFun := fun value _ => value
    left_inv := by
      intro word
      funext i
      fin_cases i
      rfl
    right_inv := by
      intro value
      rfl
  }
  map_add' := by
    intro x y
    rfl

/-- A selected one-generator block followed by the ordered survivor
coordinates, in the actual one-index deletion order. -/
def groupCopyCyclicVectorInsertAddEquiv
    {R : Type*} [AddCommGroup R]
    (n : ℕ) (pivot : Fin (n + 1)) :
    ((Fin 1 → R) × (Fin n → R)) ≃+
      (Fin (n + 1) → R) :=
  ((groupCopyFinOneScalarAddEquiv :
      (Fin 1 → R) ≃+ R).prodCongr
      (AddEquiv.refl _)).trans
    (groupCopyInsertNthAddEquiv n pivot)

/-- The insertion equivalence inserts the block entry at the pivot. -/
@[simp] theorem groupCopyCyclicVectorInsertAddEquiv_apply
    {R : Type*} [AddCommGroup R]
    (n : ℕ) (pivot : Fin (n + 1))
    (block : Fin 1 → R) (rest : Fin n → R) :
    groupCopyCyclicVectorInsertAddEquiv n pivot
      (block, rest) =
        Fin.insertNth pivot (block 0) rest := rfl

/-- Inserting the unit block gives the unit vector at the pivot. -/
@[simp] theorem groupCopyCyclicVectorInsert_unit_pivot
    (modulus n : ℕ) (pivot : Fin (n + 1)) :
    groupCopyCyclicVectorInsertAddEquiv n pivot
      (groupCopyCyclicUnit modulus 1 0,
        (0 : Fin n → ZMod modulus)) =
      groupCopyCyclicUnit modulus (n + 1) pivot := by
  rw [groupCopyCyclicVectorInsertAddEquiv_apply]
  simpa [groupCopyCyclicUnit] using
    cyclicUnit_insertNth_pivot modulus n pivot

/-- Inserting a unit of the rest gives the unit vector at the survivor. -/
@[simp] theorem groupCopyCyclicVectorInsert_unit_survivor
    (modulus n : ℕ) (pivot : Fin (n + 1))
    (i : Fin n) :
    groupCopyCyclicVectorInsertAddEquiv n pivot
      ((0 : Fin 1 → ZMod modulus),
        groupCopyCyclicUnit modulus n i) =
      groupCopyCyclicUnit modulus (n + 1)
        ((removeOneEquivOfIndex pivot).symm i).val := by
  rw [groupCopyCyclicVectorInsertAddEquiv_apply]
  rw [removeOne_symm_succAbove]
  exact
    cyclicUnit_insertNth_survivor modulus n pivot i

/-- Transport an arbitrary surjective printed generator word across
the selected cyclic coordinate split. -/
def primePowerCyclicSourceWord
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ) (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod modulus) →+ A) :
    ((Fin 1 → ZMod modulus) ×
      (Fin n → ZMod modulus)) →+ A :=
  generatorMap.comp
    (groupCopyCyclicVectorInsertAddEquiv
      n pivot).toAddMonoidHom

/-- The cyclic source word map is surjective. -/
theorem primePowerCyclicSourceWord_surjective
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ) (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod modulus) →+ A)
    (hsurj : Function.Surjective generatorMap) :
    Function.Surjective
      (primePowerCyclicSourceWord
        modulus n pivot generatorMap) := by
  intro value
  obtain ⟨word, rfl⟩ := hsurj value
  refine ⟨(groupCopyCyclicVectorInsertAddEquiv
    n pivot).symm word, ?_⟩
  simp [primePowerCyclicSourceWord]

/-- The source word at a cyclic pivot is the image of the pivot generator. -/
@[simp] theorem primePowerCyclicSourceWord_pivot
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ) (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod modulus) →+ A) :
    primePowerCyclicSourceWord
      modulus n pivot generatorMap
      (groupCopyCyclicUnit modulus 1 0,
        (0 : Fin n → ZMod modulus)) =
      generatorMap
        (groupCopyCyclicUnit modulus (n + 1) pivot) := by
  change generatorMap
    (groupCopyCyclicVectorInsertAddEquiv n pivot
      (groupCopyCyclicUnit modulus 1 0,
        (0 : Fin n → ZMod modulus))) = _
  rw [groupCopyCyclicVectorInsert_unit_pivot]

/-- On the zero pivot value and the `i`-th unit vector, the cyclic source word is the generator map
    at the unit vector of the index that `removeOneEquivOfIndex pivot` sends to `i`. -/
@[simp] theorem primePowerCyclicSourceWord_survivor
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ) (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod modulus) →+ A)
    (i : Fin n) :
    primePowerCyclicSourceWord
      modulus n pivot generatorMap
      ((0 : Fin 1 → ZMod modulus),
        groupCopyCyclicUnit modulus n i) =
      generatorMap
        (groupCopyCyclicUnit modulus (n + 1)
          ((removeOneEquivOfIndex pivot).symm i).val) := by
  change generatorMap
    (groupCopyCyclicVectorInsertAddEquiv n pivot
      ((0 : Fin 1 → ZMod modulus),
        groupCopyCyclicUnit modulus n i)) = _
  rw [groupCopyCyclicVectorInsert_unit_survivor]

/-- Transport the same source generator word across a selected
two-generator block and the ordered two-index survivors. -/
def primePowerPairSourceWord
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod modulus) →+ A) :
    ((Fin 2 → ZMod modulus) ×
      (Fin n → ZMod modulus)) →+ A :=
  generatorMap.comp
    (groupCopyPairInsertAddEquiv
      n first second hdistinct).toAddMonoidHom

/-- The pair source word map is surjective. -/
theorem primePowerPairSourceWord_surjective
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod modulus) →+ A)
    (hsurj : Function.Surjective generatorMap) :
    Function.Surjective
      (primePowerPairSourceWord
        modulus n first second hdistinct generatorMap) := by
  intro value
  obtain ⟨word, rfl⟩ := hsurj value
  refine ⟨(groupCopyPairInsertAddEquiv
    n first second hdistinct).symm word, ?_⟩
  simp [primePowerPairSourceWord]

/-- The first source word at a pair pivot is the image of the first pivot generator. -/
@[simp] theorem primePowerPairSourceWord_first
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod modulus) →+ A) :
    primePowerPairSourceWord
      modulus n first second hdistinct generatorMap
      (groupCopyCyclicUnit modulus 2 0,
        (0 : Fin n → ZMod modulus)) =
      generatorMap
        (groupCopyCyclicUnit modulus (n + 2) first) := by
  change generatorMap
    (groupCopyPairInsertAddEquiv n first second hdistinct
      (groupCopyCyclicUnit modulus 2 0,
        (0 : Fin n → ZMod modulus))) = _
  rw [pairInsert_unit_first]

/-- The second source word at a pair pivot is the image of the second pivot generator. -/
@[simp] theorem primePowerPairSourceWord_second
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod modulus) →+ A) :
    primePowerPairSourceWord
      modulus n first second hdistinct generatorMap
      (groupCopyCyclicUnit modulus 2 1,
        (0 : Fin n → ZMod modulus)) =
      generatorMap
        (groupCopyCyclicUnit modulus (n + 2) second) := by
  change generatorMap
    (groupCopyPairInsertAddEquiv n first second hdistinct
      (groupCopyCyclicUnit modulus 2 1,
        (0 : Fin n → ZMod modulus))) = _
  rw [pairInsert_unit_second]

/-- The pair source word at the unit of a surviving coordinate, with zero on the pair, is the
    generator map at the corresponding unit. -/
@[simp] theorem primePowerPairSourceWord_survivor
    {A : Type*} [AddCommGroup A]
    (modulus n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod modulus) →+ A)
    (i : Fin n) :
    primePowerPairSourceWord
      modulus n first second hdistinct generatorMap
      ((0 : Fin 2 → ZMod modulus),
        groupCopyCyclicUnit modulus n i) =
      generatorMap
        (groupCopyCyclicUnit modulus (n + 2)
          ((removeTwoEquivOfDistinct
            first second hdistinct).symm i).val) := by
  change generatorMap
    (groupCopyPairInsertAddEquiv n first second hdistinct
      ((0 : Fin 2 → ZMod modulus),
        groupCopyCyclicUnit modulus n i)) = _
  rw [pairInsert_unit_survivor]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
