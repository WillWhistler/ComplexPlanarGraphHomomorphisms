module

public import SymPlGH.Paper.OrderEightFamily.Orbits
public import SymPlGH.Paper.OrderEightFamily.Invariance
public import SymPlGH.Paper.OrderEightFamily.DiagonalEnum

/-!
# The 32 matrices of the family in five classes

Each representative of a family class of the search is equivalent to a matrix of the family, and
each of the 32 matrices `C^{ε,j,k,l}` is equivalent to one of the five representatives: eight,
eight, eight, four and four of them.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

theorem equivalentHere_of_exponents {n : ℕ} [NeZero n] (A B : Fin n → Fin n → ZMod 4)
    (p : List (Fin n)) (sign t : ZMod 4) (hsign : sign = 1 ∨ sign = -1)
    (hinj : Function.Injective fun x : Fin n => p.getD x.val 0)
    (h : ∀ x y, A x y = sign * B (p.getD x.val 0) (p.getD y.val 0) + t) :
    EquivalentHere (ofExponents A) (ofExponents B) := by
  have hbij := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective _ hbij, cpow t, sign = -1, isFourthRoot_cpow t, fun x y => ?_⟩
  simp only [ofExponents, Equiv.ofBijective_apply, twist, h]
  rcases hsign with rfl | rfl
  · have h1 : ¬ ((1 : ZMod 4) = -1) := by decide
    simp [h1, ← cpow_add, add_comm]
  · simp [conj_cpow, ← cpow_add, add_comm, neg_mul, one_mul]

theorem familyClass1_equivalentHere : EquivalentHere (wordMatrix 8 familyClass1Word) (family 0 0 0 0) :=
  equivalentHere_of_exponents _ _ [0, 4, 2, 7, 5, 1, 3, 6] 3 0 (by decide) (by decide) (by decide)

theorem familyClass2_equivalentHere : EquivalentHere (wordMatrix 8 familyClass2Word) (family 0 3 0 0) :=
  equivalentHere_of_exponents _ _ [2, 6, 0, 5, 7, 3, 1, 4] 1 1 (by decide) (by decide) (by decide)

theorem familyClass3_equivalentHere : EquivalentHere (wordMatrix 8 familyClass3Word) (family 0 0 0 1) :=
  equivalentHere_of_exponents _ _ [0, 2, 6, 1, 3, 7, 4, 5] 1 0 (by decide) (by decide) (by decide)

theorem familyClass4_equivalentHere : EquivalentHere (wordMatrix 8 familyClass4Word) (family 1 0 0 1) :=
  equivalentHere_of_exponents _ _ [0, 1, 2, 6, 7, 3, 5, 4] 1 0 (by decide) (by decide) (by decide)

theorem familyClass5_equivalentHere : EquivalentHere (wordMatrix 8 familyClass5Word) (family 0 1 0 1) :=
  equivalentHere_of_exponents _ _ [0, 1, 2, 6, 5, 4, 7, 3] 1 0 (by decide) (by decide) (by decide)

theorem family_0_0_0_0_class : EquivalentHere (family 0 0 0 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 3, 7, 1, 5, 6, 2] 3 0 (by decide) (by decide) (by decide)

theorem family_0_0_0_1_class : EquivalentHere (family 0 0 0 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [0, 3, 1, 4, 6, 7, 2, 5] 1 0 (by decide) (by decide) (by decide)

theorem family_0_0_1_0_class : EquivalentHere (family 0 0 1 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 2, 3, 1, 5, 7, 6] 1 0 (by decide) (by decide) (by decide)

theorem family_0_0_1_1_class : EquivalentHere (family 0 0 1 1) (wordMatrix 8 familyClass4Word) :=
  equivalentHere_of_exponents _ _ [0, 6, 2, 4, 7, 1, 3, 5] 3 0 (by decide) (by decide) (by decide)

theorem family_0_1_0_0_class : EquivalentHere (family 0 1 0 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 5, 0, 7, 6, 4, 1] 1 3 (by decide) (by decide) (by decide)

theorem family_0_1_0_1_class : EquivalentHere (family 0 1 0 1) (wordMatrix 8 familyClass5Word) :=
  equivalentHere_of_exponents _ _ [0, 1, 2, 7, 5, 4, 3, 6] 1 0 (by decide) (by decide) (by decide)

theorem family_0_1_1_0_class : EquivalentHere (family 0 1 1 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 1, 5, 7, 6, 0, 4] 3 3 (by decide) (by decide) (by decide)

theorem family_0_1_1_1_class : EquivalentHere (family 0 1 1 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [0, 7, 4, 1, 6, 3, 5, 2] 1 0 (by decide) (by decide) (by decide)

theorem family_0_2_0_0_class : EquivalentHere (family 0 2 0 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 6, 2, 1, 5, 3, 7] 3 0 (by decide) (by decide) (by decide)

theorem family_0_2_0_1_class : EquivalentHere (family 0 2 0 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [1, 4, 3, 6, 2, 5, 7, 0] 1 3 (by decide) (by decide) (by decide)

theorem family_0_2_1_0_class : EquivalentHere (family 0 2 1 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 7, 6, 1, 5, 2, 3] 1 0 (by decide) (by decide) (by decide)

theorem family_0_2_1_1_class : EquivalentHere (family 0 2 1 1) (wordMatrix 8 familyClass5Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 6, 3, 5, 1, 7, 2] 1 0 (by decide) (by decide) (by decide)

theorem family_0_3_0_0_class : EquivalentHere (family 0 3 0 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 4, 1, 7, 6, 5, 0] 1 3 (by decide) (by decide) (by decide)

theorem family_0_3_0_1_class : EquivalentHere (family 0 3 0 1) (wordMatrix 8 familyClass4Word) :=
  equivalentHere_of_exponents _ _ [0, 1, 4, 2, 7, 6, 5, 3] 3 0 (by decide) (by decide) (by decide)

theorem family_0_3_1_0_class : EquivalentHere (family 0 3 1 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 0, 4, 7, 6, 1, 5] 3 3 (by decide) (by decide) (by decide)

theorem family_0_3_1_1_class : EquivalentHere (family 0 3 1 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [1, 5, 0, 7, 2, 4, 6, 3] 1 3 (by decide) (by decide) (by decide)

theorem family_1_0_0_0_class : EquivalentHere (family 1 0 0 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 3, 7, 1, 5, 6, 2] 3 0 (by decide) (by decide) (by decide)

theorem family_1_0_0_1_class : EquivalentHere (family 1 0 0 1) (wordMatrix 8 familyClass4Word) :=
  equivalentHere_of_exponents _ _ [0, 1, 2, 5, 7, 6, 3, 4] 1 0 (by decide) (by decide) (by decide)

theorem family_1_0_1_0_class : EquivalentHere (family 1 0 1 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 2, 3, 1, 5, 7, 6] 1 0 (by decide) (by decide) (by decide)

theorem family_1_0_1_1_class : EquivalentHere (family 1 0 1 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [0, 7, 1, 5, 6, 3, 2, 4] 3 0 (by decide) (by decide) (by decide)

theorem family_1_1_0_0_class : EquivalentHere (family 1 1 0 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 4, 1, 7, 6, 5, 0] 1 1 (by decide) (by decide) (by decide)

theorem family_1_1_0_1_class : EquivalentHere (family 1 1 0 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [1, 4, 0, 3, 2, 5, 6, 7] 3 1 (by decide) (by decide) (by decide)

theorem family_1_1_1_0_class : EquivalentHere (family 1 1 1 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 0, 4, 7, 6, 1, 5] 3 1 (by decide) (by decide) (by decide)

theorem family_1_1_1_1_class : EquivalentHere (family 1 1 1 1) (wordMatrix 8 familyClass4Word) :=
  equivalentHere_of_exponents _ _ [0, 6, 4, 3, 7, 1, 5, 2] 1 0 (by decide) (by decide) (by decide)

theorem family_1_2_0_0_class : EquivalentHere (family 1 2 0 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 6, 2, 1, 5, 3, 7] 3 0 (by decide) (by decide) (by decide)

theorem family_1_2_0_1_class : EquivalentHere (family 1 2 0 1) (wordMatrix 8 familyClass5Word) :=
  equivalentHere_of_exponents _ _ [0, 1, 6, 2, 5, 4, 7, 3] 3 0 (by decide) (by decide) (by decide)

theorem family_1_2_1_0_class : EquivalentHere (family 1 2 1 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 7, 6, 1, 5, 2, 3] 1 0 (by decide) (by decide) (by decide)

theorem family_1_2_1_1_class : EquivalentHere (family 1 2 1 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [1, 5, 3, 0, 2, 4, 7, 6] 3 1 (by decide) (by decide) (by decide)

theorem family_1_3_0_0_class : EquivalentHere (family 1 3 0 0) (wordMatrix 8 familyClass1Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 5, 0, 7, 6, 4, 1] 1 1 (by decide) (by decide) (by decide)

theorem family_1_3_0_1_class : EquivalentHere (family 1 3 0 1) (wordMatrix 8 familyClass3Word) :=
  equivalentHere_of_exponents _ _ [0, 3, 4, 2, 6, 7, 5, 1] 3 0 (by decide) (by decide) (by decide)

theorem family_1_3_1_0_class : EquivalentHere (family 1 3 1 0) (wordMatrix 8 familyClass2Word) :=
  equivalentHere_of_exponents _ _ [2, 3, 1, 5, 7, 6, 0, 4] 3 1 (by decide) (by decide) (by decide)

theorem family_1_3_1_1_class : EquivalentHere (family 1 3 1 1) (wordMatrix 8 familyClass5Word) :=
  equivalentHere_of_exponents _ _ [0, 4, 2, 6, 5, 1, 3, 7] 3 0 (by decide) (by decide) (by decide)

end SymPlGH.Paper.OrderEightFamily
