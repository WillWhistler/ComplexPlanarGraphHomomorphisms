module

public import SymPlGH.Core.Finite.FiniteZModBasisShiftHom
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhysicalStateSemantic
/-!
# Additive Schur shifts printed by a physical prime-power step

The paid step writes one cyclic correction or a pair of corrections
for each surviving generator. These rows extend canonically to
additive maps on all coefficient words. The basis equations are the
exact shift premises in the local quadratic sum factorization.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Encoding.FinRemoval
open scoped Classical BigOperators

/-- Removing one index inverts inserting it. -/
theorem removeOne_symm_succAbove
    (n : ℕ) (pivot : Fin (n + 1)) (i : Fin n) :
    ((removeOneEquivOfIndex pivot).symm i).val =
      pivot.succAbove i := by
  rfl

/-- Inserting zero at the pivot into the unit vector of a survivor gives the unit vector at the
    corresponding index of the full width. -/
theorem cyclicUnit_insertNth_survivor
    (modulus n : ℕ) (pivot : Fin (n + 1))
    (i : Fin n) :
    Fin.insertNth pivot (0 : ZMod modulus)
      (groupCopyCyclicUnit modulus n i) =
    groupCopyCyclicUnit modulus (n + 1)
      (pivot.succAbove i) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove pivot j with h | ⟨k, h⟩
  · subst j
    simp [groupCopyCyclicUnit]
  · subst j
    simp [groupCopyCyclicUnit]

/-- Inserting a unit at the pivot puts `1` at the pivot. -/
theorem cyclicUnit_insertNth_pivot
    (modulus n : ℕ) (pivot : Fin (n + 1)) :
    Fin.insertNth pivot (1 : ZMod modulus)
      (0 : Fin n → ZMod modulus) =
    groupCopyCyclicUnit modulus (n + 1) pivot := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove pivot j with h | ⟨k, h⟩
  · subst j
    simp [groupCopyCyclicUnit]
  · subst j
    simp [groupCopyCyclicUnit]

/-- An ordered pair of selected coordinates followed by the
survivors, in the actual two-index deletion order. -/
def groupCopyPairInsertAddEquiv
    {R : Type*} [AddCommGroup R]
    (n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second) :
    ((Fin 2 → R) × (Fin n → R)) ≃+
      (Fin (n + 2) → R) :=
  let pairBasis : (Fin 2 → R) ≃+ R × R := {
    toEquiv := {
      toFun := fun v => (v 0, v 1)
      invFun := fun pair => ![pair.1, pair.2]
      left_inv := by
        intro v
        funext i
        fin_cases i <;> rfl
      right_inv := by
        intro pair
        cases pair
        rfl
    }
    map_add' := by
      intro x y
      apply Prod.ext <;> rfl
  }
  ((pairBasis.prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc).trans
      (((AddEquiv.refl R).prodCongr
        (groupCopyInsertNthAddEquiv n
          (afterRemovingFirst first second hdistinct))).trans
        (groupCopyInsertNthAddEquiv (n + 1) first))

/-- The pair insertion equivalence inserts the two pair entries at their positions. -/
@[simp] theorem groupCopyPairInsertAddEquiv_apply
    {R : Type*} [AddCommGroup R]
    (n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (pair : Fin 2 → R) (rest : Fin n → R) :
    groupCopyPairInsertAddEquiv n first second hdistinct
      (pair, rest) =
    Fin.insertNth first (pair 0)
      (Fin.insertNth
        (afterRemovingFirst first second hdistinct)
        (pair 1) rest) := rfl

private theorem first_succAbove_afterRemovingFirst
    (n : ℕ) (first second : Fin (n + 2))
    (hdistinct : first ≠ second) :
    first.succAbove
      (afterRemovingFirst first second hdistinct) =
        second := by
  exact congrArg Subtype.val
    ((finSuccAboveEquiv first).apply_symm_apply
      ⟨second, hdistinct.symm⟩)

private theorem removeTwo_symm_double_succAbove
    (n : ℕ) (first second : Fin (n + 2))
    (hdistinct : first ≠ second) (i : Fin n) :
    ((removeTwoEquivOfDistinct first second hdistinct).symm i).val =
      first.succAbove
        ((afterRemovingFirst first second hdistinct).succAbove i) := by
  rfl

/-- The pair insertion sends the first unit of the pair block, with zero elsewhere, to the unit at
    the first index. -/
theorem pairInsert_unit_first
    (modulus n : ℕ) (first second : Fin (n + 2))
    (hdistinct : first ≠ second) :
    groupCopyPairInsertAddEquiv n first second hdistinct
      (groupCopyCyclicUnit modulus 2 0,
        (0 : Fin n → ZMod modulus)) =
      groupCopyCyclicUnit modulus (n + 2) first := by
  rw [groupCopyPairInsertAddEquiv_apply]
  simp only [groupCopyCyclicUnit, ite_true,
    show (0 : Fin 2) ≠ 1 by decide, ite_false]
  have hzero : (Fin.insertNth
      (afterRemovingFirst first second hdistinct)
      (0 : ZMod modulus)
      (0 : Fin n → ZMod modulus) :
        Fin (n + 1) → ZMod modulus) = 0 := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove
      (afterRemovingFirst first second hdistinct) j with h | ⟨k, h⟩
    · subst j; simp
    · subst j; simp
  rw [hzero]
  exact cyclicUnit_insertNth_pivot modulus (n + 1) first

/-- The pair insertion sends the second unit of the pair block, with zero elsewhere, to the unit at
    the second index. -/
theorem pairInsert_unit_second
    (modulus n : ℕ) (first second : Fin (n + 2))
    (hdistinct : first ≠ second) :
    groupCopyPairInsertAddEquiv n first second hdistinct
      (groupCopyCyclicUnit modulus 2 1,
        (0 : Fin n → ZMod modulus)) =
      groupCopyCyclicUnit modulus (n + 2) second := by
  rw [groupCopyPairInsertAddEquiv_apply]
  simp only [groupCopyCyclicUnit,
    show (1 : Fin 2) ≠ 0 by decide,
    ite_false, ite_true]
  rw [cyclicUnit_insertNth_pivot modulus n
    (afterRemovingFirst first second hdistinct)]
  rw [cyclicUnit_insertNth_survivor modulus (n + 1) first
    (afterRemovingFirst first second hdistinct)]
  rw [first_succAbove_afterRemovingFirst]

/-- The pair insertion sends the unit at a surviving index, with zero on the pair, to the unit at
    the corresponding index of the full group. -/
theorem pairInsert_unit_survivor
    (modulus n : ℕ) (first second : Fin (n + 2))
    (hdistinct : first ≠ second) (i : Fin n) :
    groupCopyPairInsertAddEquiv n first second hdistinct
      ((0 : Fin 2 → ZMod modulus),
        groupCopyCyclicUnit modulus n i) =
      groupCopyCyclicUnit modulus (n + 2)
        ((removeTwoEquivOfDistinct
          first second hdistinct).symm i).val := by
  rw [groupCopyPairInsertAddEquiv_apply]
  simp only [Pi.zero_apply]
  rw [cyclicUnit_insertNth_survivor modulus n
    (afterRemovingFirst first second hdistinct) i]
  rw [cyclicUnit_insertNth_survivor modulus (n + 1) first
    ((afterRemovingFirst first second hdistinct).succAbove i)]
  rw [removeTwo_symm_double_succAbove]

/-- The physical cyclic shift row, read in the same surviving order
as the paid one-index deletion. -/
def primePowerPhysicalCyclicShiftHom
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ) (pivot : Fin (n + 1))
    (gram : List (List ℕ)) :
    (Fin n → ZMod (p ^ a)) →+ ZMod (p ^ a) :=
  groupCopyZModBasisShiftHom (p ^ a) n
    (fun i =>
      (primePowerSchurShiftValue p a hp ha
        (primePowerGramRead gram pivot.val pivot.val)
        (primePowerGramRead gram
          ((removeOneEquivOfIndex pivot).symm i).val
          pivot.val) : ZMod (p ^ a)))

/-- The cyclic shift homomorphism sends the unit vector of a survivor to the Schur shift value of
    the pivot entry and that survivor's entry against the pivot. -/
@[simp] theorem primePowerPhysicalCyclicShiftHom_basis
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ) (pivot : Fin (n + 1))
    (gram : List (List ℕ)) (i : Fin n) :
    primePowerPhysicalCyclicShiftHom p a hp ha n pivot
      gram (groupCopyCyclicUnit (p ^ a) n i) =
      (primePowerSchurShiftValue p a hp ha
        (primePowerGramRead gram pivot.val pivot.val)
        (primePowerGramRead gram
          ((removeOneEquivOfIndex pivot).symm i).val
          pivot.val) : ZMod (p ^ a)) := by
  exact groupCopyZModBasisShiftHom_basis (p ^ a) n _ i

/-- The physical pair shift row in the same surviving order as the
paid two-index deletion. -/
def primePowerPhysicalPairShiftHom
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (gram : List (List ℕ)) :
    (Fin n → ZMod (p ^ a)) →+
      (Fin 2 → ZMod (p ^ a)) :=
  groupCopyZModBasisShiftHom (p ^ a) n
    (fun i =>
      let old := ((removeTwoEquivOfDistinct
        first second hdistinct).symm i).val
      let shifts := primePowerPairSchurShiftValue
        p a hp ha
        (primePowerGramRead gram first.val first.val)
        (primePowerGramRead gram first.val second.val)
        (primePowerGramRead gram second.val second.val)
        (primePowerGramRead gram old first.val)
        (primePowerGramRead gram old second.val)
      ![(shifts.1 : ZMod (p ^ a)),
        (shifts.2 : ZMod (p ^ a))])

/-- The pair shift homomorphism sends the unit vector of a survivor to the two pair Schur shift
    values computed from the pivot block and that survivor's entries against the two pivots. -/
@[simp] theorem primePowerPhysicalPairShiftHom_basis
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (gram : List (List ℕ)) (i : Fin n) :
    primePowerPhysicalPairShiftHom p a hp ha n
      first second hdistinct gram
      (groupCopyCyclicUnit (p ^ a) n i) =
      (let old := ((removeTwoEquivOfDistinct
        first second hdistinct).symm i).val
       let shifts := primePowerPairSchurShiftValue
         p a hp ha
         (primePowerGramRead gram first.val first.val)
         (primePowerGramRead gram first.val second.val)
         (primePowerGramRead gram second.val second.val)
         (primePowerGramRead gram old first.val)
         (primePowerGramRead gram old second.val)
       ![(shifts.1 : ZMod (p ^ a)),
         (shifts.2 : ZMod (p ^ a))]) := by
  exact groupCopyZModBasisShiftHom_basis (p ^ a) n _ i

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
