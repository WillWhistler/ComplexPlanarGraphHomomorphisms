module

public import SymPlGH.Paper.Section15StepsLiftsLaws
public import SymPlGH.Paper.Section15GradeZeroDualLetters

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the dual of a string of fine classes, its cups and the snake equations

The dual of a string `L` of copies of `F_L`, `F_R` and their duals is the reversed string of the dual letters
(`fineDualString`); its coordinates are those of `L` read backwards (`dualEquiv`), a dual letter having the coordinates
of its letter. The cups of a string are the vectors `Σ_x x ⊗ x̄` of `L ⊗ L̄` and `Σ_x x̄ ⊗ x` of `L̄ ⊗ L`
(`strCupVec`, `strCupVecD`), the cups of the letters nested. A map `A : L → L'` is carried across the cups to its
reversed transpose `Ā : L̄' → L̄` (`revT`, `strCupVec_transport`, `strCupVecD_transport`), and the cups satisfy the two
snake equations (`snake_zag`, `snake_zig`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The dual of a letter: the same side, the dual flag turned. -/
def dualLetter (l : FineLetter) : FineLetter := (l.1, !l.2)

@[simp] theorem dualLetter_fst (l : FineLetter) : (dualLetter l).1 = l.1 := rfl

theorem dualLetter_dualLetter (l : FineLetter) : dualLetter (dualLetter l) = l := by
  obtain ⟨b, du⟩ := l
  simp [dualLetter]

/-- **The dual of a string**: the reversed string of the dual letters. -/
def fineDualString : List FineLetter → List FineLetter
  | [] => []
  | l :: L => fineDualString L ++ [dualLetter l]

theorem fineDualString_append : ∀ L L' : List FineLetter, fineDualString (L ++ L') = fineDualString L' ++ fineDualString L
  | [], L' => by simp [fineDualString]
  | l :: L, L' => by
    simp only [List.cons_append, fineDualString, fineDualString_append L L', List.append_assoc]

theorem fineDualString_fineDualString : ∀ L : List FineLetter, fineDualString (fineDualString L) = L
  | [] => rfl
  | l :: L => by
    rw [fineDualString, fineDualString_append, fineDualString_fineDualString L]
    simp [fineDualString, dualLetter_dualLetter]

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The coordinates of the dual string**: those of the string read backwards. -/
def dualEquiv : (L : List FineLetter) → stringWire d L ≃ stringWire d (fineDualString L)
  | [] => Equiv.refl _
  | l :: L => ((Equiv.prodComm (fineWire d l.1) (stringWire d L)).trans
      (Equiv.prodCongr (dualEquiv L) (Equiv.prodPUnit (fineWire d l.1)).symm)).trans
      (stringAppendEquiv d (fineDualString L) [dualLetter l]).symm

variable {d}

/-- **The reversed transpose** `Ā : L̄' → L̄` of a map `A : L → L'`. -/
def revT {L L' : List FineLetter} (A : Matrix (stringWire d L') (stringWire d L) ℂ) :
    Matrix (stringWire d (fineDualString L)) (stringWire d (fineDualString L')) ℂ :=
  Matrix.of fun x y => A ((dualEquiv d L').symm y) ((dualEquiv d L).symm x)

theorem revT_apply {L L' : List FineLetter} (A : Matrix (stringWire d L') (stringWire d L) ℂ)
    (x : stringWire d (fineDualString L)) (y : stringWire d (fineDualString L')) :
    revT A x y = A ((dualEquiv d L').symm y) ((dualEquiv d L).symm x) := rfl

theorem revT_mul {L L' L'' : List FineLetter} (A : Matrix (stringWire d L'') (stringWire d L') ℂ)
    (B : Matrix (stringWire d L') (stringWire d L) ℂ) : revT (A * B) = revT B * revT A := by
  ext x y
  simp only [revT_apply, Matrix.mul_apply]
  rw [← (dualEquiv d L').symm.sum_comp]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem revT_one (L : List FineLetter) : revT (1 : Matrix (stringWire d L) (stringWire d L) ℂ) = 1 := by
  ext x y
  simp only [revT_apply, Matrix.one_apply, (dualEquiv d L).symm.injective.eq_iff]
  exact if_congr eq_comm rfl rfl

theorem revT_conjTranspose {L L' : List FineLetter} (A : Matrix (stringWire d L') (stringWire d L) ℂ) :
    revT Aᴴ = (revT A)ᴴ := by
  ext x y
  simp [revT_apply, Matrix.conjTranspose_apply]

theorem revT_add {L L' : List FineLetter} (A B : Matrix (stringWire d L') (stringWire d L) ℂ) :
    revT (A + B) = revT A + revT B := by
  ext x y; simp [revT_apply]

theorem revT_smul {L L' : List FineLetter} (c : ℂ) (A : Matrix (stringWire d L') (stringWire d L) ℂ) :
    revT (c • A) = c • revT A := by
  ext x y; simp [revT_apply]

theorem revT_injective {L L' : List FineLetter} {A B : Matrix (stringWire d L') (stringWire d L) ℂ}
    (h : revT A = revT B) : A = B := by
  ext y x
  have := congrFun (congrFun h (dualEquiv d L x)) (dualEquiv d L' y)
  simpa [revT_apply] using this

/-- The reversed transpose of a Hermitian idempotent is a Hermitian idempotent. -/
theorem revT_proj {L : List FineLetter} {P : Matrix (stringWire d L) (stringWire d L) ℂ} (hh : Pᴴ = P)
    (hi : P * P = P) : (revT P)ᴴ = revT P ∧ revT P * revT P = revT P :=
  ⟨by rw [← revT_conjTranspose, hh], by rw [← revT_mul, hi]⟩

variable (d)

/-- **The cup of a string**, `Σ_x x ⊗ x̄` on `L ⊗ L̄`: the cups of the letters nested. -/
def strCupVec (L : List FineLetter) : Matrix (stringWire d L × stringWire d (fineDualString L)) Unit ℂ :=
  Matrix.of fun p _ => if dualEquiv d L p.1 = p.2 then 1 else 0

/-- **The other cup of a string**, `Σ_x x̄ ⊗ x` on `L̄ ⊗ L`. -/
def strCupVecD (L : List FineLetter) : Matrix (stringWire d (fineDualString L) × stringWire d L) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = dualEquiv d L p.2 then 1 else 0

variable {d}

/-- **A map is carried across the cup to its reversed transpose**: `(A ⊗ 1) s_L = (1 ⊗ Ā) s_{L'}`. -/
theorem strCupVec_transport {L L' : List FineLetter} (A : Matrix (stringWire d L') (stringWire d L) ℂ) :
    (A ⊗ₖ (1 : Matrix (stringWire d (fineDualString L)) (stringWire d (fineDualString L)) ℂ)) * strCupVec d L =
      ((1 : Matrix (stringWire d L') (stringWire d L') ℂ) ⊗ₖ revT A) * strCupVec d L' := by
  ext ⟨y₁, y₂⟩ u
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, strCupVec, Matrix.of_apply,
    Matrix.one_apply, revT_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single ((dualEquiv d L).symm y₂)]
  · simp
  · intro z _ hz
    rw [if_neg]
    intro h
    exact hz (by rw [h]; simp)
  · simp

/-- **A map is carried across the other cup**: `(Ā ⊗ 1) s̄_{L'} = (1 ⊗ A) s̄_L`. -/
theorem strCupVecD_transport {L L' : List FineLetter} (A : Matrix (stringWire d L') (stringWire d L) ℂ) :
    (revT A ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) * strCupVecD d L' =
      ((1 : Matrix (stringWire d (fineDualString L)) (stringWire d (fineDualString L)) ℂ) ⊗ₖ A) * strCupVecD d L := by
  ext ⟨x, y⟩ u
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, strCupVecD, Matrix.of_apply,
    Matrix.one_apply, revT_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Equiv.symm_apply_apply]
  rw [← (dualEquiv d L).symm.sum_comp]
  simp [eq_comm]

/-- **The first snake equation**, on `L`: `(1 ⊗ s̄^*)(s ⊗ 1) = 1`, through the associator and the unitors. -/
theorem snake_zag (L : List FineLetter) :
    ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ (strCupVecD d L)ᴴ) *
        ((strCupVec d L ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)).submatrix
          (Equiv.prodAssoc (stringWire d L) (stringWire d (fineDualString L)) (stringWire d L)).symm id) =
      Matrix.of fun (x : stringWire d L × Unit) (y : Unit × stringWire d L) => if x.1 = y.2 then 1 else 0 := by
  ext ⟨x, u⟩ ⟨v, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, id_eq, Matrix.conjTranspose_apply, strCupVec, strCupVecD, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Complex.star_def, apply_ite (starRingEnd ℂ), (dualEquiv d L).injective.eq_iff]

/-- **The second snake equation**, on `L̄`: `(s̄^* ⊗ 1)(1 ⊗ s) = 1`, through the associator and the unitors. -/
theorem snake_zig (L : List FineLetter) :
    (((strCupVecD d L)ᴴ ⊗ₖ (1 : Matrix (stringWire d (fineDualString L)) (stringWire d (fineDualString L)) ℂ)).submatrix id
        (Equiv.prodAssoc (stringWire d (fineDualString L)) (stringWire d L) (stringWire d (fineDualString L))).symm) *
        ((1 : Matrix (stringWire d (fineDualString L)) (stringWire d (fineDualString L)) ℂ) ⊗ₖ strCupVec d L) =
      Matrix.of fun (x : Unit × stringWire d (fineDualString L)) (y : stringWire d (fineDualString L) × Unit) =>
        if x.2 = y.1 then 1 else 0 := by
  ext ⟨u, x⟩ ⟨y, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, id_eq, Matrix.conjTranspose_apply, strCupVec, strCupVecD, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Complex.star_def, apply_ite (starRingEnd ℂ), map_one, map_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  rw [← (dualEquiv d L).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact if_congr eq_comm rfl rfl

end Strings

end SymPlGH.Paper.Section15Steps
