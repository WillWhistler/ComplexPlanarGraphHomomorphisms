module

public import SymPlGH.Paper.Section15StepsLiftsTraces
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsLiftsPadBalanced

/-!
# Section 15.11, Lemma 15.43: the concatenation commutes with the right action; the padding is a
partial isometry onto the padded string

* `adjRight_cons_apply`: the right action on `𝒩 ⊗ b T`, in the coordinates of `T`, is the right action
  on `𝒩 ⊗ b` of the element `η` carried back through `T`.
* `strConcat_one_adjRight`: `ε_{V,T} (1 ⊗ r_T(η)) = r_{V T}(η) ε_{V,T}`.
* `padConc_gram`: `C^* C = (bal(r_V, l_T) ⊗ 1)(1 ⊗ bal(r_T, l_{Vᵛ}))` for the concatenation
  `C : M ⊗ (𝒩 ⊗ T) ⊗ H → 𝒩 ⊗ V T Vᵛ` of the padding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q)

section Concat

variable {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- The element `η` carried back to the left through `T`, from the coordinate `t'` to `t`. -/
def backThrough (T : List Bool) (t t' : strType q T) (η : G → ℂ) : G → ℂ :=
  fun H => ∑ c, star (F.framePassage (K.strCarrier T) sort (t', c) (H, t)) * η c

/-- **The right action on `𝒩 ⊗ b T`, in the coordinates of `T`.** -/
theorem adjRight_cons_apply (b : Bool) (T : List Bool) (η : G → ℂ) (g : G) (x : Fin q) (t : strType q T)
    (g₂ : G) (x₂ : Fin q) (t₂ : strType q T) :
    adjRight F sort (K.strCarrier (b :: T)) η (g, (x, t)) (g₂, (x₂, t₂)) =
      adjRight F sort (K.legCarrier b) (backThrough K sort T t t₂ η) (g, x) (g₂, x₂) := by
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, backThrough]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  change ∑ c, star (F.framePassage ((K.legCarrier b).tensor (K.strCarrier T)) sort ((x₂, t₂), c) (s, (x, t))) *
      η c = _
  simp only [framePassage_tensor_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A sum over a string `b :: T` is a double sum. -/
theorem sum_strCons (b : Bool) (T : List Bool) (f : strType q (b :: T) → ℂ) :
    ∑ t, f t = ∑ x : Fin q, ∑ t : strType q T, f (x, t) :=
  Fintype.sum_prod_type (f := f)

/-- The entries of the concatenation with one leg. -/
theorem strConcat_one_apply (T : List Bool) (g : G) (x : Fin q) (t : strType q T) (n : G) (x₀ : Fin q)
    (u₀ : strType q []) (n' : G) (t' : strType q T) :
    strConcatTo K sort [true] T (true :: T) rfl (g, (x, t)) ((n, (x₀, u₀)), (n', t')) =
      adjRight F sort (K.legCarrier true) (Pi.single n' 1) (g, x) (n, x₀) * (if t = t' then 1 else 0) := by
  change strConcat K sort [true] T (g, (x, t)) ((n, (x₀, u₀)), (n', t')) = _
  rw [strConcat_eq_submatrix, Matrix.submatrix_apply, concatSplit_apply]
  exact congrArg₂ (· * ·) (adjRight_single K sort true _ g x () n x₀ u₀) rfl

/-- **The concatenation with one leg commutes with the right action**:
`ε_{V,T} (1 ⊗ r_T(η)) = r_{V T}(η) ε_{V,T}`. -/
theorem strConcat_one_adjRight (T : List Bool) (η : G → ℂ) :
    strConcat K sort [true] T * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier T) η) =
    adjRight F sort (K.strCarrier ([true] ++ T)) η * strConcat K sort [true] T := by
  have hr := isRightActionOf_adjRight (Y := Fin q) (sort := sort) (K.legCarrier true)
  show strConcatTo K sort [true] T (true :: T) rfl * _ =
    adjRight F sort (K.strCarrier (true :: T)) η * strConcatTo K sort [true] T (true :: T) rfl
  ext ⟨g, y⟩ ⟨⟨n, s⟩, ⟨n', t'⟩⟩
  obtain ⟨x, t⟩ := y
  obtain ⟨x₀, u₀⟩ := s
  set rV := adjRight F sort (K.legCarrier true) with hrV
  set β := backThrough K sort T t t' η with hβ
  set γ := F.frameProd sort (Pi.single n' 1) β with hγ
  have hT : ∀ n₂, adjRight F sort (K.strCarrier T) η (n₂, t) (n', t') = γ n₂ := by
    intro n₂
    simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, hγ, hβ, backThrough,
      CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have lhs : (strConcatTo K sort [true] T (true :: T) rfl * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier T) η)) (g, (x, t)) ((n, (x₀, u₀)), (n', t')) =
      ∑ b, rV (Pi.single b 1) (g, x) (n, x₀) * γ b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((n, (x₀, u₀)) : G × strType q [true]) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single t (fun t₂ _ ht => by
      rw [Matrix.kroneckerMap_apply]; erw [strConcat_one_apply]; simp [Ne.symm ht]) (by simp)]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    erw [strConcat_one_apply]
    rw [if_pos rfl, mul_one, hT]
  have rhs : (adjRight F sort (K.strCarrier (true :: T)) η * strConcatTo K sort [true] T (true :: T) rfl)
      (g, (x, t)) ((n, (x₀, u₀)), (n', t')) = (rV β * rV (Pi.single n' 1)) (g, x) (n, x₀) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [sum_strCons true T]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_eq_single t' (fun t₂ _ ht => by simp [strConcat_one_apply, ht]) (by simp)]
    rw [strConcat_one_apply, if_pos rfl, mul_one]
    exact congrArg₂ (· * ·) (adjRight_cons_apply K sort true T η g x t g₂ x₂ t') rfl
  rw [lhs, rhs, ← hr.mul, ← hγ]
  conv_rhs => rw [hr.expand γ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem one_kron_kron_assoc {X Y Y' Z Z' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Y']
    [Fintype Z] [Fintype Z'] (A : Matrix Y Y' ℂ) (B : Matrix Z Z' ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ (A ⊗ₖ B)).submatrix (Equiv.prodAssoc X Y Z) (Equiv.prodAssoc X Y' Z') =
      ((1 : Matrix X X ℂ) ⊗ₖ A) ⊗ₖ B := by
  ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [mul_assoc]

end Concat

section Gram

variable {n : ℕ} (sort : Fin (n + 2) → Bool)

local notation "G" => F.Tup sort

/-- **The Gram matrix of the concatenation of the padding**: for
`C : M ⊗ (𝒩 ⊗ T) ⊗ H → 𝒩 ⊗ V T Vᵛ`, `C^* C = (bal(r_V, l_T) ⊗ 1)(1 ⊗ bal(r_T, l_{Vᵛ}))`. -/
theorem padConc_gram (T : List Bool) :
    (padConc K sort T)ᴴ * padConc K sort T =
      (balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft F sort) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
          balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft F sort)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
  set ε₁ : Matrix (G × strType q (true :: T)) ((G × strType q [true]) × (G × strType q T)) ℂ :=
    strConcatTo K sort [true] T (true :: T) rfl
  have h₂ : (strConcatTo K sort (true :: T) [false] (padded T) rfl)ᴴ *
      strConcatTo K sort (true :: T) [false] (padded T) rfl =
      balanceWith sort (adjRight F sort (K.strCarrier (true :: T))) (adjLeft F sort) := by
    have h := strConcat_adjoint_mul (K := K) (sort := sort) (true :: T) [false]
    exact h
  have h₁ : ε₁ᴴ * ε₁ = balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft F sort) :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] T
  have hc : ∀ η, adjRight F sort (K.strCarrier (true :: T)) η * ε₁ =
      ε₁ * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ adjRight F sort (K.strCarrier T) η) :=
    fun η => (strConcat_one_adjRight K sort T η).symm
  have e : (padConc K sort T)ᴴ * padConc K sort T =
      (ε₁ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))ᴴ *
        balanceWith sort (adjRight F sort (K.strCarrier (true :: T))) (adjLeft F sort) *
        (ε₁ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
    unfold padConc
    rw [← h₂, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have hb₁ : balanceWith sort (adjRight F sort (K.strCarrier (true :: T))) (adjLeft F sort) =
      ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p •
        (adjRight F sort (K.strCarrier (true :: T)) (Pi.single p.1 1) ⊗ₖ
          adjLeft (Y := strType q [false]) F sort (Pi.single p.2 1)) := rfl
  have hb₂ : balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft F sort) =
      ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p •
        (adjRight F sort (K.strCarrier T) (Pi.single p.1 1) ⊗ₖ
          adjLeft (Y := strType q [false]) F sort (Pi.single p.2 1)) := rfl
  rw [e, hb₁, hb₂, Matrix.mul_sum, Matrix.sum_mul, kronecker_sum_right]
  simp only [Matrix.kronecker_smul]
  rw [submatrix_sum_smul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    one_kron_kron_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, h₁]

end Gram

end SymPlGH.Paper.Section15Steps
