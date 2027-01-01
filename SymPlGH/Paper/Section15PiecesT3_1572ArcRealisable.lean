module

public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# Lemma 15.76 ((T3) insertion): an operator carried past a wire

For a passage `c : Y ⊗ N → N ⊗ Y` (the passage of `𝒩`, or of the full lists, through a wire `Y`) and an operator `X`
from `N ⊗ T` to `N ⊗ T′`:

* `carryPast c X`: the operator `(c^* ⊗ 1)(1_Y ⊗ X)(c ⊗ 1)` from `(N ⊗ Y) ⊗ T` to `(N ⊗ Y) ⊗ T′`; on `N = 𝒩` it is
  `passOver c X`;
* `carryPast_mul`: it is multiplicative for a coisometric passage;
* `carryPast_kron_one`: `A ⊗ 1` carried past a passage natural for `A` is `(A ⊗ 1_Y) ⊗ 1`;
* `carryPast_intertwine`: two passages intertwined by `J` carry `X` and `(J ⊗ 1) X (J^* ⊗ 1)` to operators
  intertwined by `J ⊗ 1`;
* `carryPast_comm_of_blocks`: an operator commuting with the blocks `L_t ⊗ 1` of a left action, carried past a
  passage of left-multiplication type, commutes with that left action.

Paper: Lemma 15.76 (the proof: the arcs are placed between strings, `𝒩` carried past the doubled wires);
Lemma 15.75; Section 15.4.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### An operator carried past a wire -/

section Beside

variable {N N₁ Y T T' T'' : Type} [Fintype N] [DecidableEq N] [Fintype N₁] [DecidableEq N₁] [Fintype Y]
  [DecidableEq Y] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype T''] [DecidableEq T'']

/-- **An operator of `N ⊗ T` carried past a wire `Y`** by a passage `c : Y ⊗ N → N ⊗ Y`:
`(c^* ⊗ 1)(1_Y ⊗ X)(c ⊗ 1)` on `(N ⊗ Y) ⊗ T`. -/
def carryPast (c : Matrix (Y × N) (N × Y) ℂ) (X : Matrix (N × T') (N × T) ℂ) :
    Matrix ((N × Y) × T') ((N × Y) × T) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
    ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
    (c ⊗ₖ (1 : Matrix T T ℂ))

theorem passOver_eq_carryPast {k : ℕ} (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (X : Matrix (Fin k × T') (Fin k × T) ℂ) :
    passOver c X = carryPast c X := rfl

theorem carry_kron_one_mul {A B Cc : Type} [Fintype B] (X : Matrix A B ℂ) (Z : Matrix B Cc ℂ) (U : Type)
    [Fintype U] [DecidableEq U] :
    (X ⊗ₖ (1 : Matrix U U ℂ)) * (Z ⊗ₖ (1 : Matrix U U ℂ)) = (X * Z) ⊗ₖ (1 : Matrix U U ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem carry_one_kron_sub_mul {Na Nb Nc : Type} [Fintype Nb] [DecidableEq Nb] (X : Matrix (Na × T'') (Nb × T') ℂ)
    (X' : Matrix (Nb × T') (Nc × T) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y Na T'') (Equiv.prodAssoc Y Nb T') *
        ((1 : Matrix Y Y ℂ) ⊗ₖ X').submatrix (Equiv.prodAssoc Y Nb T') (Equiv.prodAssoc Y Nc T) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (X * X')).submatrix (Equiv.prodAssoc Y Na T'') (Equiv.prodAssoc Y Nc T) := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem carryPast_mul {c : Matrix (Y × N) (N × Y) ℂ} (hc : c * cᴴ = 1) (X : Matrix (N × T'') (N × T') ℂ)
    (X' : Matrix (N × T') (N × T) ℂ) :
    carryPast c X * carryPast c X' = carryPast c (X * X') := by
  unfold carryPast
  have h1 : (c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) = 1 := by
    rw [carry_kron_one_mul, hc, Matrix.one_kronecker_one]
  calc _ = (cᴴ ⊗ₖ (1 : Matrix T'' T'' ℂ)) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T'') (Equiv.prodAssoc Y N T') *
          ((c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ))) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ X').submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T)) *
        (c ⊗ₖ (1 : Matrix T T ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one, carry_one_kron_sub_mul]

/-- `(1_Y ⊗ (A ⊗ 1))` read on `(Y ⊗ N) ⊗ T` is `(1_Y ⊗ A) ⊗ 1`. -/
theorem carry_one_kron_kron_one {N' : Type} [Fintype N'] [DecidableEq N'] (A : Matrix N N' ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix T T ℂ))).submatrix (Equiv.prodAssoc Y N T) (Equiv.prodAssoc Y N' T) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix T T ℂ) := by
  ext ⟨⟨s, n⟩, x⟩ ⟨⟨s', n'⟩, x'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply]
  ring

/-- **An operator `A ⊗ 1` carried past a passage natural for `A`** is `(A ⊗ 1_Y) ⊗ 1`. -/
theorem carryPast_kron_one {c : Matrix (Y × N) (N × Y) ℂ} (hu : cᴴ * c = 1) (A : Matrix N N ℂ)
    (hA : c * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * c) :
    carryPast c (A ⊗ₖ (1 : Matrix T T ℂ)) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ) := by
  unfold carryPast
  rw [carry_one_kron_kron_one, carry_kron_one_mul, carry_kron_one_mul, Matrix.mul_assoc, ← hA,
    ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- **Two passages intertwined by `J`**: if `c₀ (J^* ⊗ 1) = (1 ⊗ J^*) c₁`, then `(J ⊗ 1) X (J^* ⊗ 1)` carried past
`c₁` is `X` carried past `c₀`, conjugated by `J ⊗ 1`. -/
theorem carryPast_intertwine {c₀ : Matrix (Y × N) (N × Y) ℂ} {c₁ : Matrix (Y × N₁) (N₁ × Y) ℂ} {J : Matrix N₁ N ℂ}
    (hJ : c₀ * (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * c₁) (X : Matrix (N × T') (N × T) ℂ) :
    ((J ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T' T' ℂ)) * carryPast c₀ X *
        ((Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
      carryPast c₁ ((J ⊗ₖ (1 : Matrix T' T' ℂ)) * X * (Jᴴ ⊗ₖ (1 : Matrix T T ℂ))) := by
  have hJ' : (J ⊗ₖ (1 : Matrix Y Y ℂ)) * c₀ᴴ = c₁ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ J) := by
    have e := congrArg Matrix.conjTranspose hJ
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using e
  have m1 : ((1 : Matrix Y Y ℂ) ⊗ₖ ((J ⊗ₖ (1 : Matrix T' T' ℂ)) * X * (Jᴴ ⊗ₖ (1 : Matrix T T ℂ)))).submatrix
      (Equiv.prodAssoc Y N₁ T') (Equiv.prodAssoc Y N₁ T) =
      (((1 : Matrix Y Y ℂ) ⊗ₖ J) ⊗ₖ (1 : Matrix T' T' ℂ)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← carry_one_kron_kron_one (Y := Y) (T := T') J, ← carry_one_kron_kron_one (Y := Y) (T := T) Jᴴ,
      carry_one_kron_sub_mul, carry_one_kron_sub_mul]
  unfold carryPast
  rw [m1]
  calc ((J ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T' T' ℂ)) *
        ((c₀ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
          (c₀ ⊗ₖ (1 : Matrix T T ℂ))) * ((Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ))
      = (((J ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T' T' ℂ)) * (c₀ᴴ ⊗ₖ (1 : Matrix T' T' ℂ))) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
          ((c₀ ⊗ₖ (1 : Matrix T T ℂ)) * ((Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (((J ⊗ₖ (1 : Matrix Y Y ℂ)) * c₀ᴴ) ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
          ((c₀ * (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) ⊗ₖ (1 : Matrix T T ℂ)) := by
        rw [carry_kron_one_mul, carry_kron_one_mul]
    _ = ((c₁ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ J)) ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
          ((((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * c₁) ⊗ₖ (1 : Matrix T T ℂ)) := by rw [hJ', hJ]
    _ = _ := by
        rw [← carry_kron_one_mul, ← carry_kron_one_mul]
        simp only [Matrix.mul_assoc]

/-- **An operator commuting with the blocks of a left action is carried past a passage commuting with it**: if
`c (A ⊗ 1) = (∑_t G_t ⊗ L_t) c` and `X` commutes with every `L_t ⊗ 1`, then `X` carried past `c` commutes with
`(A ⊗ 1) ⊗ 1`. -/
theorem carryPast_comm_of_blocks {c : Matrix (Y × N) (N × Y) ℂ} (hu : cᴴ * c = 1 ∧ c * cᴴ = 1) (A : Matrix N N ℂ)
    (G : N → Matrix Y Y ℂ) (L : N → Matrix N N ℂ)
    (hA : c * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = (∑ t, G t ⊗ₖ L t) * c) {X : Matrix (N × T') (N × T) ℂ}
    (hX : ∀ t, (L t ⊗ₖ (1 : Matrix T' T' ℂ)) * X = X * (L t ⊗ₖ (1 : Matrix T T ℂ))) :
    ((A ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T' T' ℂ)) * carryPast c X =
      carryPast c X * ((A ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) := by
  have hA' : A ⊗ₖ (1 : Matrix Y Y ℂ) = cᴴ * (∑ t, G t ⊗ₖ L t) * c := by
    rw [Matrix.mul_assoc, ← hA, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
  have hK : ∀ {U : Type} [Fintype U] [DecidableEq U], (∑ t, G t ⊗ₖ L t) ⊗ₖ (1 : Matrix U U ℂ) =
      ∑ t, (G t ⊗ₖ (L t ⊗ₖ (1 : Matrix U U ℂ))).submatrix (Equiv.prodAssoc Y N U) (Equiv.prodAssoc Y N U) := by
    intro U _ _
    ext ⟨⟨s, n⟩, x⟩ ⟨⟨s', n'⟩, x'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcomm : ((∑ t, G t ⊗ₖ L t) ⊗ₖ (1 : Matrix T' T' ℂ)) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
        ((∑ t, G t ⊗ₖ L t) ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [hK, hK, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hX t]
  have h1 : (c ⊗ₖ (1 : Matrix T' T' ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) = 1 := by
    rw [carry_kron_one_mul, hu.2, Matrix.one_kronecker_one]
  have h2 : (c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [carry_kron_one_mul, hu.2, Matrix.one_kronecker_one]
  rw [hA', ← carry_kron_one_mul, ← carry_kron_one_mul, ← carry_kron_one_mul, ← carry_kron_one_mul]
  unfold carryPast
  calc (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) * ((∑ t, G t ⊗ₖ L t) ⊗ₖ (1 : Matrix T' T' ℂ)) * (c ⊗ₖ (1 : Matrix T' T' ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
          (c ⊗ₖ (1 : Matrix T T ℂ)))
      = (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) * (((∑ t, G t ⊗ₖ L t) ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T)) *
          (c ⊗ₖ (1 : Matrix T T ℂ)) := by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (c ⊗ₖ _) (cᴴ ⊗ₖ _), h1, Matrix.mul_one]
    _ = (cᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Y N T') (Equiv.prodAssoc Y N T) *
          (c ⊗ₖ (1 : Matrix T T ℂ)) *
          ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((∑ t, G t ⊗ₖ L t) ⊗ₖ (1 : Matrix T T ℂ)) * (c ⊗ₖ (1 : Matrix T T ℂ))) := by
        rw [hcomm]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (c ⊗ₖ _) (cᴴ ⊗ₖ _), h2, Matrix.mul_one]

end Beside

end SymPlGH.Paper.Section15Steps
