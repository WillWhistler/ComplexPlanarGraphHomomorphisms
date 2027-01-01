module

public import SymPlGH.Paper.Section13StepsNumbering
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# Numbers along a string of wires (Lemma 14.30)

The setting is that of Lemma 13.19 (adjoining a numbering) for the code `s` of a family `F` with
`n + 2` labels: the algebra of numberings `N` (the range of `p = O`, product `m`), the passage
`P_{NY}` of `N` through a wire `Y` passed by the label wire (`numPass`), and the two actions of `N` on
`N ⊗ Y` (`leftAct`, `rightAct`). A decomposition `θ` of `Y` by the label wire has the projections
`Π_a = θ(e_a ⊗ ·)` and the decompositions `Θ_i (η ⊗ y) = ∑_a η γ_i(e_a) ⊗ Π_a y` at the numbers `i`
(`Decomposition`, `Theta`).

* `passVec_prod`, `rightAct_mul`: the passage of `N` respects the product, so the right action is an
  action: `(ϱ · w') · w = ϱ · (w' w)`.
* `conj_rightMul`: `P_{NS}⁻¹ (1 ⊗ R_v) P_{NS}` is the right action of `v` on `N ⊗ S`.
* `thetaAfter` (`Θ^{(j)}_i` for the last wire `Y` of a string `S Y`):
  `P_{<j}⁻¹ (1 ⊗ Θ_i) P_{<j}` on `N ⊗ S ⊗ Y`.
* `thetaAfter_formula`: `Θ^{(j)}_i (ϱ ⊗ X) = ∑_g ϱ · γ_i(e_g) ⊗ Π_g X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumbers

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.NumberedWires SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

variable {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]

/-! ### The passage of `N` respects the product -/

/-- Moving the first of five sums to the end. -/
theorem sum5_cycle {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

theorem regularMul_OO : m * (O ⊗ₖ O) = m := by
  have e : (O ⊗ₖ O) = (O ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ O) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, ← Matrix.mul_assoc, regularMul_left, regularMul_right]

/-- The inverse passage of `N` and the product: `P⁻¹ (1 ⊗ m) = (m ⊗ 1) (P ⊗ P)⁻¹`, the two factors
passing back one after the other. -/
theorem numPass_adjoint_mul (P : F.Carrier S) :
    (numPass F s n (P.pass s))ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ m) =
      (m ⊗ₖ (1 : Matrix S S ℂ)) *
        (successiveCablePassage (numPass F s n (P.pass s)) (numPass F s n (P.pass s)))ᴴ := by
  obtain ⟨_, hcc, _, _, hnat⟩ := AdjoiningNumbering.numbering_passage F s n P
  have hO : Oᴴ = O := F.regularProjection_adjoint s n
  have hOO : O * O = O := F.regularProjection_idem s n
  have hQ : (O ⊗ₖ O)ᴴ = O ⊗ₖ O := by rw [Matrix.conjTranspose_kronecker, hO]
  have hQQ : (O ⊗ₖ O) * (O ⊗ₖ O) = O ⊗ₖ O := by rw [← Matrix.mul_kronecker_mul, hOO]
  have hcs : successiveCablePassage (numPass F s n (P.pass s)) (numPass F s n (P.pass s)) *
      (successiveCablePassage (numPass F s n (P.pass s)) (numPass F s n (P.pass s)))ᴴ =
      (1 : Matrix S S ℂ) ⊗ₖ (O ⊗ₖ O) := by
    have u := orderedCablePassage_unitary (P.pass s) (P.unitary s).1 (P.unitary s).2 (n + 2)
    have uu := successiveCablePassage_unitary _ _ u.1 u.2 u.1 u.2
    have e := successiveCablePassage_projectedMatrixPassage O O
      (orderedCablePassage (P.pass s) (n + 2)) (orderedCablePassage (P.pass s) (n + 2))
    unfold numPass
    rw [e]
    unfold projectedMatrixPassage
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQ,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ ((1 : Matrix S S ℂ) ⊗ₖ (O ⊗ₖ O)), uu.2,
      Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQQ]
  have hnat' : numPass F s n (P.pass s) * (m ⊗ₖ (1 : Matrix S S ℂ)) =
      ((1 : Matrix S S ℂ) ⊗ₖ m) *
        successiveCablePassage (numPass F s n (P.pass s)) (numPass F s n (P.pass s)) := hnat
  have hcc' : (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) =
      O ⊗ₖ (1 : Matrix S S ℂ) := hcc
  calc (numPass F s n (P.pass s))ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ m)
      = (numPass F s n (P.pass s))ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ m) *
          ((1 : Matrix S S ℂ) ⊗ₖ (O ⊗ₖ O)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, regularMul_OO]
    _ = (numPass F s n (P.pass s))ᴴ * (((1 : Matrix S S ℂ) ⊗ₖ m) *
          successiveCablePassage (numPass F s n (P.pass s)) (numPass F s n (P.pass s))) *
          (successiveCablePassage (numPass F s n (P.pass s)) (numPass F s n (P.pass s)))ᴴ := by
        rw [← hcs]; simp only [Matrix.mul_assoc]
    _ = ((numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s)) * (m ⊗ₖ (1 : Matrix S S ℂ)) *
          (successiveCablePassage (numPass F s n (P.pass s)) (numPass F s n (P.pass s)))ᴴ := by
        rw [← hnat']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcc', ← Matrix.mul_kronecker_mul, Matrix.one_mul, regularMul_output]

/-- **The passage of `N` respects the product, read on vectors**: `P⁻¹(y ⊗ w w')` is obtained by
letting `w'` and then `w` pass back. -/
theorem passVec_prod (P : F.Carrier S) (a y : S) (w w' : H → ℂ) :
    passVec F s n (P.pass s) a y (prod F s n w w') =
      ∑ y'', prod F s n (passVec F s n (P.pass s) y'' y w) (passVec F s n (P.pass s) a y'' w') := by
  have key := numPass_adjoint_mul F s n P
  set c := numPass F s n (P.pass s)
  have E1 : ∀ t h₁ h₂, ((cᴴ * ((1 : Matrix S S ℂ) ⊗ₖ m)) (t, a) (y, (h₁, h₂))) =
      ∑ h, cᴴ (t, a) (y, h) * m h (h₁, h₂) := by
    intro t h₁ h₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp
    · intro y₀ _ hy; simp [Matrix.one_apply, hy]
    · simp
  have E2 : ∀ t h₁ h₂, (((m ⊗ₖ (1 : Matrix S S ℂ)) * (successiveCablePassage c c)ᴴ) (t, a) (y, (h₁, h₂))) =
      ∑ k₁, ∑ k₂, m t (k₁, k₂) * ∑ y'', cᴴ (k₁, y'') (y, h₁) * cᴴ (k₂, a) (y'', h₂) := by
    intro t h₁ h₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one, Matrix.conjTranspose_apply,
        successiveCablePassage, passageBlock, Matrix.mul_apply, star_sum, star_mul']
    · intro a₀ _ ha; simp [Ne.symm ha]
    · simp
  funext t
  simp only [passVec, prod, Finset.sum_apply]
  calc ∑ h, cᴴ (t, a) (y, h) * ∑ a', ∑ b, m h (a', b) * w a' * w' b
      = ∑ a', ∑ b, w a' * w' b * ((cᴴ * ((1 : Matrix S S ℂ) ⊗ₖ m)) (t, a) (y, (a', b))) := by
        simp only [E1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ b, w a' * w' b * ∑ k₁, ∑ k₂, m t (k₁, k₂) *
          ∑ y'', cᴴ (k₁, y'') (y, a') * cᴴ (k₂, a) (y'', b) := by
        rw [key]; simp only [E2]
    _ = ∑ k₁, ∑ k₂, ∑ y'', ∑ a', ∑ b, w a' * w' b * (m t (k₁, k₂) *
          (cᴴ (k₁, y'') (y, a') * cᴴ (k₂, a) (y'', b))) := by
        simp only [Finset.mul_sum]
        rw [sum5_cycle, sum5_cycle]
    _ = ∑ y'', ∑ k₁, ∑ k₂, ∑ a', ∑ b, w a' * w' b * (m t (k₁, k₂) *
          (cᴴ (k₁, y'') (y, a') * cᴴ (k₂, a) (y'', b))) := by
        rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ y'', ∑ k₁, ∑ k₂, m t (k₁, k₂) * (∑ h, cᴴ (k₁, y'') (y, h) * w h) *
          (∑ h, cᴴ (k₂, a) (y'', h) * w' h) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The right action is an action**: `(ϱ · u') · u = ϱ · (u' u)`. -/
theorem rightAct_mul (P : F.Carrier S) (u u' : H → ℂ) :
    rightAct F s n (P.pass s) u * rightAct F s n (P.pass s) u' =
      rightAct F s n (P.pass s) (prod F s n u' u) := by
  refine block_ext F s n fun a b => ?_
  rw [block_mul]
  simp only [block_rightAct]
  rw [passVec_prod F s n P a b u' u]
  simp only [rightMulM_mul _ (regularMul_assoc F s n)]
  rw [← rightMulM_sum]
  rfl

/-- The passage of `N` through `S` is supported on `N`: `P = (1 ⊗ p) P`, in entries. -/
theorem numPass_entry_proj (P : F.Carrier S) (s₁ : S) (h' η : H) (b : S) :
    numPass F s n (P.pass s) (s₁, h') (η, b) =
      ∑ j, O h' j * numPass F s n (P.pass s) (s₁, j) (η, b) := by
  have e : ((1 : Matrix S S ℂ) ⊗ₖ O) * numPass F s n (P.pass s) = numPass F s n (P.pass s) := by
    unfold numPass projectedMatrixPassage
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, F.regularProjection_idem s n]
  have h := congrFun (congrFun e (s₁, h')) (η, b)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s₁] at h
  · rw [← h]; simp
  · intro s₀ _ hs; simp [Matrix.one_apply, Ne.symm hs]
  · simp

/-- `P⁻¹ P = p ⊗ 1`, in entries. -/
theorem numPass_adjoint_mul_self_entry (P : F.Carrier S) (α : H) (s₂ : S) (η : H) (b : S) :
    ∑ s₁, ∑ h, (numPass F s n (P.pass s))ᴴ (α, s₂) (s₁, h) * numPass F s n (P.pass s) (s₁, h) (η, b) =
      if s₂ = b then O α η else 0 := by
  have hcc : (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) = O ⊗ₖ (1 : Matrix S S ℂ) :=
    (AdjoiningNumbering.numbering_passage F s n P).2.1
  have h := congrFun (congrFun hcc (α, s₂)) (η, b)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [h]
  simp [Matrix.one_apply]

/-- `∑_{s₁, j} P⁻¹(y ⊗ o_j) P(s₁, j)` with the columns `o_j` of `p`: the identity on `N`. -/
theorem passVec_columns (P : F.Carrier S) (s₂ : S) (α η : H) (b : S) :
    ∑ s₁, ∑ j, passVec F s n (P.pass s) s₂ s₁ (fun x => O x j) α *
        numPass F s n (P.pass s) (s₁, j) (η, b) = if s₂ = b then O α η else 0 := by
  rw [← numPass_adjoint_mul_self_entry F s n P α s₂ η b]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  calc ∑ j, passVec F s n (P.pass s) s₂ s₁ (fun x => O x j) α * numPass F s n (P.pass s) (s₁, j) (η, b)
      = ∑ h, (numPass F s n (P.pass s))ᴴ (α, s₂) (s₁, h) *
          ∑ j, O h j * numPass F s n (P.pass s) (s₁, j) (η, b) := by
        simp only [passVec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_congr rfl fun h _ => by rw [← numPass_entry_proj F s n P s₁ h η b]

/-- **Conjugating a right multiplication by the passage of `N`**: `P⁻¹ (1 ⊗ R_v) P` is the right
action of `v` on `N ⊗ S`. -/
theorem conj_rightMul (P : F.Carrier S) (v : H → ℂ) :
    (numPass F s n (P.pass s))ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM m v) * numPass F s n (P.pass s) =
      rightAct F s n (P.pass s) v := by
  ext ⟨k, a⟩ ⟨η, b⟩
  have colj : ∀ h j, ∑ h', rightMulM m v h h' * O h' j = prod F s n (fun x => O x j) v h := by
    intro h j
    simp only [rightMulM, prod, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc (((numPass F s n (P.pass s))ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ rightMulM m v)) *
        numPass F s n (P.pass s)) (k, a) (η, b)
      = ∑ s₁, ∑ h', (∑ h, (numPass F s n (P.pass s))ᴴ (k, a) (s₁, h) * rightMulM m v h h') *
          numPass F s n (P.pass s) (s₁, h') (η, b) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun h' _ => ?_
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
        · simp
        · intro s₀ _ hs; simp [hs]
        · simp
    _ = ∑ s₁, ∑ j, passVec F s n (P.pass s) a s₁ (prod F s n (fun x => O x j) v) k *
          numPass F s n (P.pass s) (s₁, j) (η, b) := by
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_congr rfl fun h' _ => by rw [numPass_entry_proj F s n P s₁ h' η b]]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [passVec, ← colj, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s₁, ∑ j, ∑ s₂, ∑ α, ∑ β, m k (α, β) * passVec F s n (P.pass s) a s₂ v β *
          (passVec F s n (P.pass s) s₂ s₁ (fun x => O x j) α * numPass F s n (P.pass s) (s₁, j) (η, b)) := by
        refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun j _ => ?_
        rw [passVec_prod F s n P a s₁]
        simp only [Finset.sum_apply, prod, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s₂, ∑ α, ∑ β, m k (α, β) * passVec F s n (P.pass s) a s₂ v β *
          (∑ s₁, ∑ j, passVec F s n (P.pass s) s₂ s₁ (fun x => O x j) α *
            numPass F s n (P.pass s) (s₁, j) (η, b)) := by
        rw [sum5_cycle, sum5_cycle]
        simp only [Finset.mul_sum]
    _ = ∑ β, m k (η, β) * passVec F s n (P.pass s) a b v β := by
        simp only [passVec_columns F s n P, mul_ite, mul_zero]
        rw [Finset.sum_eq_single b]
        · simp only [ite_true]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← regularMul_left_apply F s n k η β, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · intro s₂ _ hs; simp [hs]
        · simp
    _ = _ := by
        simp only [rightAct, rightActM, Matrix.of_apply, passVec]

/-! ### The decomposition at a number after a string `S` -/

/-- The image `γ_i(e_a)` of a label at a number, as an element of `N`. -/
def gam (i : Fin (n + 2)) (a : F.X s) : H → ℂ := fun k => F.slotImage s n i a k ()

theorem gam_inN (i : Fin (n + 2)) (a : F.X s) : InN F s n (gam F s n i a) := slotImage_inN F s n i a

theorem kron_one_kron_submatrix {A B C D E : Type} (M : Matrix A B ℂ) (N : Matrix C D ℂ) [DecidableEq E] :
    ((1 : Matrix E E ℂ) ⊗ₖ (M ⊗ₖ N)).submatrix (Equiv.prodAssoc E A C) (Equiv.prodAssoc E B D) =
      ((1 : Matrix E E ℂ) ⊗ₖ M) ⊗ₖ N := by
  ext ⟨⟨e, a⟩, c⟩ ⟨⟨e', b⟩, d⟩
  simp [kroneckerMap_apply, mul_assoc]

theorem submatrix_finset_sum {ι A B A' B' : Type} [Fintype ι] (M : ι → Matrix A B ℂ) (f : A' → A)
    (g : B' → B) : (∑ i, M i).submatrix f g = ∑ i, (M i).submatrix f g := by
  ext a b
  simp [Matrix.sum_apply]

/-- **The decomposition at the number `i` of the wire `Y` after the string `S`**:
`Θ^{(j)}_i = P_{<j}⁻¹ (1 ⊗ Θ_i) P_{<j}` on `N ⊗ S ⊗ Y`, where `P_{<j}` is the passage of `N` through
`S` and `Θ_i` is formed for `Y`. -/
def thetaAfter (PS : F.Carrier S) {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2)) :
    Matrix ((H × S) × Y) ((H × S) × Y) ℂ :=
  ((numPass F s n (PS.pass s))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
    ((1 : Matrix S S ℂ) ⊗ₖ Theta F s n D i).submatrix (Equiv.prodAssoc S H Y) (Equiv.prodAssoc S H Y) *
    (numPass F s n (PS.pass s) ⊗ₖ (1 : Matrix Y Y ℂ))

/-- **The formula of Lemma 14.30**: `Θ^{(j)}_i (ϱ ⊗ X) = ∑_g ϱ · γ_i(e_g) ⊗ Π_g X` for `ϱ ∈ N ⊗ S`
and `X ∈ Y`. -/
theorem thetaAfter_formula (PS : F.Carrier S) {P : F.Carrier Y} (D : Decomposition F s P)
    (i : Fin (n + 2)) :
    thetaAfter F s n PS D i = ∑ a, rightAct F s n (PS.pass s) (gam F s n i a) ⊗ₖ D.Q F s a := by
  unfold thetaAfter Theta
  rw [numKron_sum, submatrix_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kron_one_kron_submatrix, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  congr 1
  exact conj_rightMul F s n PS (gam F s n i a)

/-- `Θ^{(j)}_i`, for each `j`, are projections, pairwise orthogonal, with sum `p ⊗ 1`. -/
theorem thetaAfter_projections (full : Fintype.card (F.X s) = n + 2) (PS : F.Carrier S)
    {P : F.Carrier Y} (D : Decomposition F s P) :
    (∀ i, (thetaAfter F s n PS D i)ᴴ = thetaAfter F s n PS D i) ∧
      (∀ i j, thetaAfter F s n PS D i * thetaAfter F s n PS D j =
        if i = j then thetaAfter F s n PS D i else 0) ∧
      ∑ i, thetaAfter F s n PS D i = (O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  obtain ⟨hcb, hherm, horth, hsum⟩ := theta_numberedParts F s n full P D
  obtain ⟨_, hcc, hcc', _, _⟩ := AdjoiningNumbering.numbering_passage F s n PS
  set c := numPass F s n (PS.pass s)
  have h_vv : (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (c ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; exact congrArg (· ⊗ₖ (1 : Matrix Y Y ℂ)) hcc
  have hVV' : (c ⊗ₖ (1 : Matrix Y Y ℂ)) * (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix S S ℂ) ⊗ₖ O) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; exact congrArg (· ⊗ₖ (1 : Matrix Y Y ℂ)) hcc'
  set M : Fin (n + 2) → Matrix ((S × H) × Y) ((S × H) × Y) ℂ := fun i =>
    ((1 : Matrix S S ℂ) ⊗ₖ Theta F s n D i).submatrix (Equiv.prodAssoc S H Y) (Equiv.prodAssoc S H Y)
    with hM
  have hE : ((1 : Matrix S S ℂ) ⊗ₖ O) ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((1 : Matrix S S ℂ) ⊗ₖ (O ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (Equiv.prodAssoc S H Y)
        (Equiv.prodAssoc S H Y) := (kron_one_kron_submatrix _ _).symm
  have sub_mul : ∀ A B : Matrix (S × (H × Y)) (S × (H × Y)) ℂ,
      A.submatrix (Equiv.prodAssoc S H Y) (Equiv.prodAssoc S H Y) *
        B.submatrix (Equiv.prodAssoc S H Y) (Equiv.prodAssoc S H Y) =
      (A * B).submatrix (Equiv.prodAssoc S H Y) (Equiv.prodAssoc S H Y) :=
    fun A B => Matrix.submatrix_mul_equiv _ _ _ _ _
  have hML : ∀ i, (((1 : Matrix S S ℂ) ⊗ₖ O) ⊗ₖ (1 : Matrix Y Y ℂ)) * M i = M i := by
    intro i
    rw [hE, hM, sub_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hcb i).1.1]
  have hMR : ∀ i, M i * (((1 : Matrix S S ℂ) ⊗ₖ O) ⊗ₖ (1 : Matrix Y Y ℂ)) = M i := by
    intro i
    rw [hE, hM, sub_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hcb i).1.2]
  have hT : ∀ i, thetaAfter F s n PS D i =
      (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M i * (c ⊗ₖ (1 : Matrix Y Y ℂ)) := fun i => rfl
  refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
  · rw [hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_assoc]
    congr 2
    rw [hM, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hherm i]
  · rw [hT, hT]
    calc (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M i * (c ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M j * (c ⊗ₖ (1 : Matrix Y Y ℂ)))
        = (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (M i * ((c ⊗ₖ (1 : Matrix Y Y ℂ)) *
            (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) * M j) * (c ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (M i * M j) * (c ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [hVV', hMR]
      _ = _ := by
          rw [hM, sub_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, horth i j]
          split_ifs
          · rfl
          · rw [Matrix.kronecker_zero]
            simp
  · simp only [hT]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hs : ∑ i, M i = ((1 : Matrix S S ℂ) ⊗ₖ O) ⊗ₖ (1 : Matrix Y Y ℂ) := by
      rw [hM, ← submatrix_finset_sum, ← numKron_sum, hsum, ← hE]
    rw [hs, ← hVV', ← Matrix.mul_assoc (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) (c ⊗ₖ (1 : Matrix Y Y ℂ)), h_vv,
      Matrix.mul_assoc, h_vv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, F.regularProjection_idem s n, Matrix.one_mul, Matrix.one_mul]

/-! ### Reading `N ⊗ S ⊗ Y` as `N ⊗ (S ⊗ Y)` -/

/-- A map of `N ⊗ S ⊗ Y`, read on `N ⊗ (S ⊗ Y)`. -/
def reN (T : Matrix ((H × S) × Y) ((H × S) × Y) ℂ) : Matrix (H × (S × Y)) (H × (S × Y)) ℂ :=
  T.submatrix (Equiv.prodAssoc H S Y).symm (Equiv.prodAssoc H S Y).symm

theorem reN_mul (A B : Matrix ((H × S) × Y) ((H × S) × Y) ℂ) :
    reN F s n A * reN F s n B = reN F s n (A * B) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem reN_add (A B : Matrix ((H × S) × Y) ((H × S) × Y) ℂ) :
    reN F s n (A + B) = reN F s n A + reN F s n B := rfl

theorem reN_sum {ι : Type} [Fintype ι] (A : ι → Matrix ((H × S) × Y) ((H × S) × Y) ℂ) :
    reN F s n (∑ i, A i) = ∑ i, reN F s n (A i) := submatrix_finset_sum _ _ _

theorem reN_conjTranspose (A : Matrix ((H × S) × Y) ((H × S) × Y) ℂ) :
    (reN F s n A)ᴴ = reN F s n Aᴴ := Matrix.conjTranspose_submatrix _ _ _

theorem reN_proj : reN F s n ((O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    O ⊗ₖ (1 : Matrix (S × Y) (S × Y) ℂ) := by
  ext ⟨k, a, y⟩ ⟨k', a', y'⟩
  by_cases ha : a = a' <;> by_cases hy : y = y' <;> simp [reN, kroneckerMap_apply, Matrix.one_apply, ha, hy]

theorem reN_leftAct (w : H → ℂ) :
    reN F s n (leftAct F s n w ⊗ₖ (1 : Matrix Y Y ℂ)) = (leftAct F s n w : Matrix (H × (S × Y)) _ ℂ) := by
  ext ⟨k, a, y⟩ ⟨k', a', y'⟩
  by_cases ha : a = a' <;> by_cases hy : y = y' <;>
    simp [reN, leftAct, kroneckerMap_apply, Matrix.one_apply, ha, hy]

theorem numBlock_reN_kron (A : Matrix (H × S) (H × S) ℂ) (Q : Matrix Y Y ℂ) (a a' : S) (y y' : Y) :
    numBlock F s n (reN F s n (A ⊗ₖ Q)) (a, y) (a', y') = Q y y' • numBlock F s n A a a' := by
  ext k k'
  simp [reN, numBlock, kroneckerMap_apply, mul_comm]

theorem rightAct_mul_proj (pass : Matrix (S × F.X s) (F.X s × S) ℂ) (w : H → ℂ) :
    rightAct F s n pass w * (O ⊗ₖ (1 : Matrix S S ℂ)) = rightAct F s n pass w := by
  refine block_ext F s n fun a b => ?_
  rw [block_mul, Finset.sum_eq_single b]
  · have : numBlock F s n (O ⊗ₖ (1 : Matrix S S ℂ)) b b = O := by
      ext k k'; simp [numBlock, kroneckerMap_apply]
    rw [this, block_rightAct, rightMulM_regularProjection]
  · intro c _ hc
    have : numBlock F s n (O ⊗ₖ (1 : Matrix S S ℂ)) c b = 0 := by
      ext k k'; simp [numBlock, kroneckerMap_apply, Matrix.one_apply, hc]
    rw [this, Matrix.mul_zero]
  · simp

/-! ### Linearity -/

theorem sum3_reverse {A B C M : Type} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M]
    (f : A → B → C → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem passVec_sum_smul (pass : Matrix (S × F.X s) (F.X s × S) ℂ) (a y : S) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (x : ι → H → ℂ) :
    passVec F s n pass a y (∑ j, c j • x j) = ∑ j, c j • passVec F s n pass a y (x j) := by
  funext t
  simp only [passVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rightMulM_sum_smul {ι : Type} [Fintype ι] (c : ι → ℂ) (x : ι → H → ℂ) :
    rightMulM m (∑ j, c j • x j) = ∑ j, c j • rightMulM m (x j) := by
  ext k k'
  simp only [rightMulM, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem inN_sum_smul {ι : Type} [Fintype ι] (c : ι → ℂ) {x : ι → H → ℂ} (hx : ∀ j, InN F s n (x j)) :
    InN F s n (∑ j, c j • x j) := by
  unfold InN at hx ⊢
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, hx j]

theorem inN_prod (x y : H → ℂ) : InN F s n (prod F s n x y) := by
  unfold InN
  rw [← leftMulM_mulVec_eq_prod, Matrix.mulVec_mulVec, regularProjection_leftMulM]

/-- **The right action is an action, in blocks**. -/
theorem rightAct_mul_block (P : F.Carrier S) (u u' : H → ℂ) (a b : S) :
    ∑ c, rightMulM m (passVec F s n (P.pass s) a c u) * rightMulM m (passVec F s n (P.pass s) c b u') =
      rightMulM m (passVec F s n (P.pass s) a b (prod F s n u' u)) := by
  have h := congrArg (fun T => numBlock F s n T a b) (rightAct_mul F s n P u u')
  simp only [block_mul, block_rightAct] at h
  exact h

/-- Two elements of `N` with the same right multiplication are equal. -/
theorem inN_eq_of_rightMulM {x z : H → ℂ} (hx : InN F s n x) (hz : InN F s n z)
    (h : rightMulM m x = rightMulM m z) : x = z := by
  rw [← rightMulM_unit F s n hx, ← rightMulM_unit F s n hz, h]

/-- **`Θ^{(j)}_i` commutes with the right action** on `N ⊗ S ⊗ Y`. -/
theorem thetaAfter_rightAct (full : Fintype.card (F.X s) = n + 2) (PS : F.Carrier S)
    {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2)) {w : H → ℂ} (hw : InN F s n w) :
    reN F s n (thetaAfter F s n PS D i) * rightAct F s n ((PS.tensor P).pass s) w =
      rightAct F s n ((PS.tensor P).pass s) w * reN F s n (thetaAfter F s n PS D i) := by
  have hY := (((theta_numberedParts F s n full P D).1 i).2 w hw).2
  -- the identity of vectors behind `Θ_i R_w = R_w Θ_i` on `N ⊗ Y`
  have vec : ∀ y y', (∑ q : Y × F.X s, D.Q F s q.2 y q.1 • prod F s n
        (passVec F s n (P.pass s) q.1 y' w) (gam F s n i q.2) : H → ℂ) =
      ∑ q : Y × F.X s, D.Q F s q.2 q.1 y' • prod F s n (gam F s n i q.2)
        (passVec F s n (P.pass s) y q.1 w) := by
    intro y y'
    have hb := congrArg (fun T => numBlock F s n T y y') hY
    simp only [block_mul, block_Theta, block_rightAct, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul] at hb
    simp only [rightImage, rightMulM_mul _ (regularMul_assoc F s n)] at hb
    apply inN_eq_of_rightMulM F s n (inN_sum_smul F s n _ fun q => inN_prod F s n _ _)
      (inN_sum_smul F s n _ fun q => inN_prod F s n _ _)
    rw [rightMulM_sum_smul, rightMulM_sum_smul, Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact hb
  rw [thetaAfter_formula, reN_sum]
  refine block_ext F s n fun p q => ?_
  obtain ⟨a, y⟩ := p
  obtain ⟨a', y'⟩ := q
  have bsum : ∀ (T : F.X s → Matrix (H × (S × Y)) (H × (S × Y)) ℂ) (p q : S × Y),
      numBlock F s n (∑ g, T g) p q = ∑ g, numBlock F s n (T g) p q := by
    intro T p q; ext k k'; simp [numBlock, Matrix.sum_apply]
  have bR : ∀ (p q : S × Y), numBlock F s n (rightAct F s n ((PS.tensor P).pass s) w) p q =
      rightMulM m (passVec F s n (PS.pass s) p.1 q.1 (passVec F s n (P.pass s) p.2 q.2 w)) := by
    intro p q
    rw [block_rightAct, passVec_tensor F s n PS P p.1 q.1 p.2 q.2 hw]
  rw [block_mul, block_mul]
  simp only [bsum, bR, numBlock_reN_kron, block_rightAct, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  calc ∑ a'', ∑ y'', ∑ g, D.Q F s g y y'' • (rightMulM m (passVec F s n (PS.pass s) a a'' (gam F s n i g)) *
        rightMulM m (passVec F s n (PS.pass s) a'' a' (passVec F s n (P.pass s) y'' y' w)))
      = rightMulM m (passVec F s n (PS.pass s) a a' (∑ q : Y × F.X s, D.Q F s q.2 y q.1 •
          prod F s n (passVec F s n (P.pass s) q.1 y' w) (gam F s n i q.2))) := by
        rw [passVec_sum_smul, rightMulM_sum_smul, Fintype.sum_prod_type]
        simp only [← rightAct_mul_block F s n PS, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        rw [Finset.sum_comm]
    _ = rightMulM m (passVec F s n (PS.pass s) a a' (∑ q : Y × F.X s, D.Q F s q.2 q.1 y' •
          prod F s n (gam F s n i q.2) (passVec F s n (P.pass s) y q.1 w))) := by rw [vec]
    _ = _ := by
        rw [passVec_sum_smul, rightMulM_sum_smul, Fintype.sum_prod_type]
        simp only [← rightAct_mul_block F s n PS, Finset.smul_sum]
        rw [sum3_reverse]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem rightAct_eq_rightActM (pass : Matrix (S × F.X s) (F.X s × S) ℂ) (w : H → ℂ) :
    rightAct F s n pass w = rightActM m (numPass F s n pass)ᴴ w := rfl

theorem proj_mul_rightAct (pass : Matrix (S × F.X s) (F.X s × S) ℂ) (w : H → ℂ) :
    (O ⊗ₖ (1 : Matrix S S ℂ)) * rightAct F s n pass w = rightAct F s n pass w :=
  regularProjection_rightActM F s n _ w

/-- **`Θ^{(j)}_i` commutes with both actions** of `N` on `N ⊗ S ⊗ Y`. -/
theorem thetaAfter_commutesBoth (full : Fintype.card (F.X s) = n + 2) (PS : F.Carrier S)
    {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2)) :
    CommutesBoth F s n ((PS.tensor P).pass s) ((PS.tensor P).pass s)
      (reN F s n (thetaAfter F s n PS D i)) := by
  refine ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, thetaAfter_rightAct F s n full PS D i hw⟩⟩
  · rw [← reN_proj, reN_mul, thetaAfter_formula, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, proj_mul_rightAct]
  · rw [← reN_proj, reN_mul, thetaAfter_formula, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, rightAct_mul_proj]
  · have e : reN F s n (thetaAfter F s n PS D i) * reN F s n (leftAct F s n w ⊗ₖ (1 : Matrix Y Y ℂ)) =
        reN F s n (leftAct F s n w ⊗ₖ (1 : Matrix Y Y ℂ)) * reN F s n (thetaAfter F s n PS D i) := by
      rw [reN_mul, reN_mul, thetaAfter_formula, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        leftAct_rightAct]
    rw [reN_leftAct] at e
    exact e

/-- **A map of `N ⊗ B` that commutes with both actions, extended by the identity of a further wire
`C`, commutes with both actions on `N ⊗ B ⊗ C`**: the right action on the longer string is composed
of that on `N ⊗ B` and of the passages through `C`. -/
theorem ext_commutesBoth {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (PB : F.Carrier B) (PC : F.Carrier C) {T : Matrix (H × B) (H × B) ℂ}
    (hT : CommutesBoth F s n (PB.pass s) (PB.pass s) T) :
    CommutesBoth F s n ((PB.tensor PC).pass s) ((PB.tensor PC).pass s)
      (reN F s n (T ⊗ₖ (1 : Matrix C C ℂ))) := by
  obtain ⟨⟨hL, hR⟩, hact⟩ := hT
  refine ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · rw [← reN_proj, reN_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hL]
  · rw [← reN_proj, reN_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hR]
  · have e : reN F s n (T ⊗ₖ (1 : Matrix C C ℂ)) * reN F s n (leftAct F s n w ⊗ₖ (1 : Matrix C C ℂ)) =
        reN F s n (leftAct F s n w ⊗ₖ (1 : Matrix C C ℂ)) * reN F s n (T ⊗ₖ (1 : Matrix C C ℂ)) := by
      have h1 : T * leftAct F s n w = leftAct F s n w * T := (hact w hw).1
      rw [reN_mul, reN_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1]
    rw [reN_leftAct] at e
    exact e
  · refine block_ext F s n fun p q => ?_
    obtain ⟨b, c⟩ := p
    obtain ⟨b', c'⟩ := q
    have bE : ∀ (p q : B × C), numBlock F s n (reN F s n (T ⊗ₖ (1 : Matrix C C ℂ))) p q =
        (1 : Matrix C C ℂ) p.2 q.2 • numBlock F s n T p.1 q.1 := fun p q => numBlock_reN_kron F s n _ _ _ _ _ _
    have bR : ∀ (p q : B × C), numBlock F s n (rightAct F s n ((PB.tensor PC).pass s) w) p q =
        rightMulM m (passVec F s n (PB.pass s) p.1 q.1 (passVec F s n (PC.pass s) p.2 q.2 w)) := by
      intro p q
      rw [block_rightAct, passVec_tensor F s n PB PC p.1 q.1 p.2 q.2 hw]
    have hu := passVec_inN F s n PC c c' w
    have comm := congrArg (fun M => numBlock F s n M b b') ((hact _ hu).2)
    simp only [block_mul, block_rightAct] at comm
    rw [block_mul, block_mul]
    simp only [bE, bR, Fintype.sum_prod_type, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact comm

/-! ### Strings of wires -/

/-- The coordinates of a string of `k` wires, each with the coordinates `Y`, nested to the left:
`Str Y (k + 1) = Str Y k × Y`. -/
@[reducible] def Str (Y : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => Str Y k × Y

/-- The coordinates of a string are finite. -/
@[reducible] def strFintype (Y : Type) [Fintype Y] : (k : ℕ) → Fintype (Str Y k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ (strFintype Y k) _

/-- The coordinates of a string have decidable equality. -/
@[reducible] def strDecEq (Y : Type) [DecidableEq Y] : (k : ℕ) → DecidableEq (Str Y k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd _ _ (strDecEq Y k) _

instance (k : ℕ) : Fintype (Str Y k) := strFintype Y k
instance (k : ℕ) : DecidableEq (Str Y k) := strDecEq Y k

variable (P : ℕ → F.Carrier Y) (D : ∀ j, Decomposition F s (P j))

/-- **The string `X_1 ⋯ X_k`** of the first `k` wires, passed by the label wire one wire after the
other. -/
def strCarrier : (k : ℕ) → F.Carrier (Str Y k)
  | 0 => CodeFamily.Carrier.unitC F
  | k + 1 => (strCarrier k).tensor (P k)

/-- **`Θ^{(j)}_i` on the string of the first `k` wires**: at the last wire `P_{<j}⁻¹ (1 ⊗ Θ_i) P_{<j}`,
and at an earlier wire the same map for the shorter string, followed by the identity. -/
def thetaStr : (k : ℕ) → ℕ → Fin (n + 2) → Matrix (H × Str Y k) (H × Str Y k) ℂ
  | 0, _, _ => 0
  | k + 1, j, i =>
    if j = k then reN F s n (thetaAfter F s n (strCarrier F P k) (D k) i)
    else reN F s n (thetaStr k j i ⊗ₖ (1 : Matrix Y Y ℂ))

theorem thetaStr_last (k : ℕ) (i : Fin (n + 2)) :
    thetaStr F s n P D (k + 1) k i = reN F s n (thetaAfter F s n (strCarrier F P k) (D k) i) := by
  exact if_pos rfl

theorem thetaStr_before (k j : ℕ) (hj : j ≠ k) (i : Fin (n + 2)) :
    thetaStr F s n P D (k + 1) j i = reN F s n (thetaStr F s n P D k j i ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  exact if_neg hj

/-- **Lemma 14.30, the formula**: at the `j`th wire,
`Θ^{(j)}_i (ϱ ⊗ X) = ∑_g ϱ · γ_i(e_g) ⊗ Π_g X` for `ϱ ∈ N ⊗ X_1 ⊗ ⋯ ⊗ X_{j-1}` and `X ∈ X_j`. -/
theorem thetaStr_formula (j : ℕ) (i : Fin (n + 2)) :
    thetaStr F s n P D (j + 1) j i =
      reN F s n (∑ g, rightAct F s n ((strCarrier F P j).pass s) (gam F s n i g) ⊗ₖ (D j).Q F s g) := by
  rw [thetaStr_last, thetaAfter_formula]

/-- Every `Θ^{(j)}_i`, `j < k`, commutes with both actions of `N` on `N ⊗ X_1 ⊗ ⋯ ⊗ X_k`. -/
theorem thetaStr_commutesBoth (full : Fintype.card (F.X s) = n + 2) :
    ∀ (k j : ℕ), j < k → ∀ i, CommutesBoth F s n ((strCarrier F P k).pass s) ((strCarrier F P k).pass s)
      (thetaStr F s n P D k j i)
  | 0, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | k + 1, j, hj, i => by
    by_cases h : j = k
    · subst h
      rw [thetaStr_last]
      exact thetaAfter_commutesBoth F s n full _ _ i
    · rw [thetaStr_before F s n P D k j h]
      exact ext_commutesBoth F s n _ _ (thetaStr_commutesBoth full k j (by omega) i)

theorem reN_zero : reN F s n (0 : Matrix ((H × S) × Y) ((H × S) × Y) ℂ) = 0 := by
  ext; simp [reN]

/-- `reN_mul` with the coordinates of a string. -/
theorem reNs_mul {k : ℕ} (A B : Matrix ((H × Str Y k) × Y) ((H × Str Y k) × Y) ℂ) :
    (reN F s n A * reN F s n B : Matrix (H × Str Y (k + 1)) (H × Str Y (k + 1)) ℂ) =
      reN F s n (A * B) := reN_mul F s n A B

/-- `reN_proj` with the coordinates of a string. -/
theorem reNs_proj {k : ℕ} :
    reN F s n ((O ⊗ₖ (1 : Matrix (Str Y k) (Str Y k) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (O ⊗ₖ (1 : Matrix (Str Y (k + 1)) (Str Y (k + 1)) ℂ)) := reN_proj F s n

/-- **Lemma 14.30, the projections at one wire**: for each `j < k` the `Θ^{(j)}_i`, `i = 1, …, r`, are
projections, pairwise orthogonal, with sum `1` on `N ⊗ X_1 ⊗ ⋯ ⊗ X_k`. -/
theorem thetaStr_projections (full : Fintype.card (F.X s) = n + 2) :
    ∀ (k j : ℕ), j < k →
      (∀ i, (thetaStr F s n P D k j i)ᴴ = thetaStr F s n P D k j i) ∧
      (∀ i i', thetaStr F s n P D k j i * thetaStr F s n P D k j i' =
        if i = i' then thetaStr F s n P D k j i else 0) ∧
      ∑ i, thetaStr F s n P D k j i = O ⊗ₖ (1 : Matrix (Str Y k) (Str Y k) ℂ)
  | 0, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, j, hj => by
    by_cases h : j = k
    · subst h
      obtain ⟨hh, ho, hs⟩ := thetaAfter_projections F s n full (strCarrier F P j) (D j)
      refine ⟨fun i => ?_, fun i i' => ?_, ?_⟩
      · rw [thetaStr_last, reN_conjTranspose, hh]
      · rw [thetaStr_last, thetaStr_last]
        erw [reNs_mul F s n]
        rw [ho]
        split_ifs
        · rfl
        · exact reN_zero F s n
      · simp only [thetaStr_last]
        rw [← reN_sum, hs]
        exact reNs_proj F s n
    · obtain ⟨hh, ho, hs⟩ := thetaStr_projections full k j (by omega)
      refine ⟨fun i => ?_, fun i i' => ?_, ?_⟩
      · rw [thetaStr_before F s n P D k j h, reN_conjTranspose, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, hh]
      · rw [thetaStr_before F s n P D k j h, thetaStr_before F s n P D k j h]
        erw [reNs_mul F s n]
        rw [← Matrix.mul_kronecker_mul, ho, Matrix.one_mul]
        split_ifs
        · rfl
        · rw [Matrix.zero_kronecker]; exact reN_zero F s n
      · simp only [thetaStr_before F s n P D k j h]
        rw [← reN_sum, ← numSum_kron, hs]
        exact reNs_proj F s n

/-- **Lemma 14.30, different wires**: `Θ^{(j)}_i` and `Θ^{(l)}_{i'}` commute for `j < l < k`. -/
theorem thetaStr_comm (full : Fintype.card (F.X s) = n + 2) :
    ∀ (k j l : ℕ), j < l → l < k → ∀ i i',
      thetaStr F s n P D k j i * thetaStr F s n P D k l i' =
        thetaStr F s n P D k l i' * thetaStr F s n P D k j i
  | 0, _, l, _, hl, _, _ => absurd hl (Nat.not_lt_zero l)
  | k + 1, j, l, hjl, hl, i, i' => by
    have hj : j ≠ k := by omega
    by_cases h : l = k
    · subst h
      rw [thetaStr_before F s n P D l j hj, thetaStr_last, thetaAfter_formula]
      erw [reNs_mul F s n, reNs_mul F s n]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : thetaStr F s n P D l j i * rightAct F s n ((strCarrier F P l).pass s) (gam F s n i' a) =
          rightAct F s n ((strCarrier F P l).pass s) (gam F s n i' a) * thetaStr F s n P D l j i :=
        ((thetaStr_commutesBoth F s n P D full l j hjl i).2 _ (gam_inN F s n i' a)).2
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hc]
    · rw [thetaStr_before F s n P D k j hj, thetaStr_before F s n P D k l h]
      erw [reNs_mul F s n, reNs_mul F s n]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        thetaStr_comm full k j l hjl (by omega) i i']

/-! ### Tuples of numbers -/

/-- Maps that commute with both actions are closed under products. -/
theorem commutesBoth_mul {Z : Type} [Fintype Z] [DecidableEq Z] (pass : Matrix (Z × F.X s) (F.X s × Z) ℂ)
    {A B : Matrix (H × Z) (H × Z) ℂ} (hA : CommutesBoth F s n pass pass A)
    (hB : CommutesBoth F s n pass pass B) : CommutesBoth F s n pass pass (A * B) := by
  obtain ⟨⟨hA1, hA2⟩, hA3⟩ := hA
  obtain ⟨⟨hB1, hB2⟩, hB3⟩ := hB
  have hA1' : (O ⊗ₖ (1 : Matrix Z Z ℂ)) * A = A := hA1
  have hB2' : B * (O ⊗ₖ (1 : Matrix Z Z ℂ)) = B := hB2
  refine ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · have e : (O ⊗ₖ (1 : Matrix Z Z ℂ)) * (A * B) = A * B := by rw [← Matrix.mul_assoc, hA1']
    exact e
  · have e : A * B * (O ⊗ₖ (1 : Matrix Z Z ℂ)) = A * B := by rw [Matrix.mul_assoc, hB2']
    exact e
  · have a1 : A * leftAct F s n w = leftAct F s n w * A := (hA3 w hw).1
    have b1 : B * leftAct F s n w = leftAct F s n w * B := (hB3 w hw).1
    have e : A * B * leftAct F s n w = leftAct F s n w * (A * B) := by
      rw [Matrix.mul_assoc, b1, ← Matrix.mul_assoc, a1, Matrix.mul_assoc]
    exact e
  · have a1 : A * rightAct F s n pass w = rightAct F s n pass w * A := (hA3 w hw).2
    have b1 : B * rightAct F s n pass w = rightAct F s n pass w * B := (hB3 w hw).2
    have e : A * B * rightAct F s n pass w = rightAct F s n pass w * (A * B) := by
      rw [Matrix.mul_assoc, b1, ← Matrix.mul_assoc, a1, Matrix.mul_assoc]
    exact e

/-- `p ⊗ 1` commutes with both actions. -/
theorem proj_commutesBoth {Z : Type} [Fintype Z] [DecidableEq Z] (pass : Matrix (Z × F.X s) (F.X s × Z) ℂ) :
    CommutesBoth F s n pass pass (O ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have hOO : (O ⊗ₖ (1 : Matrix Z Z ℂ)) * (O ⊗ₖ (1 : Matrix Z Z ℂ)) = O ⊗ₖ (1 : Matrix Z Z ℂ) := by
    rw [← Matrix.mul_kronecker_mul, F.regularProjection_idem s n, Matrix.one_mul]
  refine ⟨⟨hOO, hOO⟩, fun w hw => ⟨?_, ?_⟩⟩
  · have e : (O ⊗ₖ (1 : Matrix Z Z ℂ)) * leftAct F s n w = leftAct F s n w * (O ⊗ₖ (1 : Matrix Z Z ℂ)) := by
      unfold leftAct
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, regularProjection_leftMulM,
        leftMulM_regularProjection]
    exact e
  · have e : (O ⊗ₖ (1 : Matrix Z Z ℂ)) * rightAct F s n pass w =
        rightAct F s n pass w * (O ⊗ₖ (1 : Matrix Z Z ℂ)) := by
      rw [proj_mul_rightAct, rightAct_mul_proj]
    exact e

/-- **The projection of a tuple of numbers** `(i_1, …, i_k)`: the product
`Θ^{(1)}_{i_1} ⋯ Θ^{(k)}_{i_k}`, built one wire after the other (with `p ⊗ 1` for the empty
string). -/
def tupleProj : (k : ℕ) → (Fin k → Fin (n + 2)) → Matrix (H × Str Y k) (H × Str Y k) ℂ
  | 0, _ => O ⊗ₖ (1 : Matrix Unit Unit ℂ)
  | k + 1, t => reN F s n (tupleProj k (fun j => t j.castSucc) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      thetaStr F s n P D (k + 1) k (t (Fin.last k))

theorem tupleProj_succ (k : ℕ) (t : Fin (k + 1) → Fin (n + 2)) :
    tupleProj F s n P D (k + 1) t = reN F s n (tupleProj F s n P D k (fun j => t j.castSucc) ⊗ₖ
      (1 : Matrix Y Y ℂ)) * thetaStr F s n P D (k + 1) k (t (Fin.last k)) := rfl

theorem mat_prod_append {Z : Type} [Fintype Z] [DecidableEq Z] (l₁ l₂ : List (Matrix Z Z ℂ)) :
    (l₁ ++ l₂).prod = l₁.prod * l₂.prod := by
  induction l₁ with
  | nil => rw [List.nil_append, List.prod_nil, Matrix.one_mul]
  | cons a l ih => rw [List.cons_append, List.prod_cons, List.prod_cons, ih, Matrix.mul_assoc]

/-- The extension of a product of maps by the identity of a further wire is the product of the
extensions. -/
theorem reN_list_prod {k : ℕ} (L : List (Matrix (H × Str Y k) (H × Str Y k) ℂ)) :
    reN F s n (L.prod ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((L.map fun A => reN F s n (A ⊗ₖ (1 : Matrix Y Y ℂ))).prod :
        Matrix (H × Str Y (k + 1)) (H × Str Y (k + 1)) ℂ) := by
  induction L with
  | nil =>
    simp only [List.prod_nil, List.map_nil, Matrix.one_kronecker_one]
    exact Matrix.submatrix_one_equiv _
  | cons a L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    have e : (a * L.prod) ⊗ₖ (1 : Matrix Y Y ℂ) = (a ⊗ₖ (1 : Matrix Y Y ℂ)) * (L.prod ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e]
    exact (reNs_mul F s n _ _).symm

/-- The extension of `Θ^{(j)}_i` to a longer string is `Θ^{(j)}_i` there. -/
theorem reN_thetaStr (k : ℕ) (j : Fin (k + 1)) (i : Fin (n + 2)) :
    reN F s n (thetaStr F s n P D (k + 1) j i ⊗ₖ (1 : Matrix Y Y ℂ)) =
      thetaStr F s n P D (k + 2) j i :=
  (thetaStr_before F s n P D (k + 1) j (by omega) i).symm

/-- **The projection of a tuple is the product** `Θ^{(1)}_{i_1} ⋯ Θ^{(k)}_{i_k}`. -/
theorem tupleProj_eq_prod (full : Fintype.card (F.X s) = n + 2) :
    ∀ (k : ℕ) (t : Fin (k + 1) → Fin (n + 2)), tupleProj F s n P D (k + 1) t =
      (List.ofFn fun j : Fin (k + 1) => thetaStr F s n P D (k + 1) j (t j)).prod
  | 0, t => by
    rw [tupleProj_succ]
    have hL : ((O ⊗ₖ (1 : Matrix (Str Y 1) (Str Y 1) ℂ)) * thetaStr F s n P D 1 0 (t (Fin.last 0))) =
        thetaStr F s n P D 1 0 (t (Fin.last 0)) :=
      (thetaStr_commutesBoth F s n P D full 1 0 (by omega) _).1.1
    have e : reN F s n (tupleProj F s n P D 0 (fun j => t j.castSucc) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (O ⊗ₖ (1 : Matrix (Str Y 1) (Str Y 1) ℂ)) := reNs_proj F s n (k := 0)
    rw [e]
    erw [hL]
    simp [List.ofFn_succ]
  | k + 1, t => by
    rw [tupleProj_succ, tupleProj_eq_prod full k]
    erw [reN_list_prod]
    rw [List.map_ofFn, List.ofFn_succ' (n := k + 1), List.concat_eq_append, mat_prod_append,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    congr 1
    · congr 2
      funext j
      simp only [Function.comp_apply]
      rw [reN_thetaStr]
      simp

/-- The extension of a map on the string of the first `k` wires commutes with `Θ^{(k)}_i` at the
next wire, if it commutes with the right action. -/
theorem reN_comm_thetaStr (k : ℕ) (i : Fin (n + 2)) {T : Matrix (H × Str Y k) (H × Str Y k) ℂ}
    (hT : ∀ w, InN F s n w → T * rightAct F s n ((strCarrier F P k).pass s) w =
      rightAct F s n ((strCarrier F P k).pass s) w * T) :
    (reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) * thetaStr F s n P D (k + 1) k i : Matrix (H × Str Y (k + 1)) _ ℂ) =
      thetaStr F s n P D (k + 1) k i * reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [thetaStr_last, thetaAfter_formula]
  erw [reNs_mul F s n, reNs_mul F s n]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hT _ (gam_inN F s n i a)]

/-- **Lemma 14.30, tuples**: the projections `Θ^{(1)}_{i_1} ⋯ Θ^{(k)}_{i_k}` of the tuples of
numbers commute with both actions, are projections, pairwise orthogonal, and their sum is `1` on
`N ⊗ X_1 ⊗ ⋯ ⊗ X_k`: this space is the orthogonal sum of their ranges. -/
theorem tupleProj_props (full : Fintype.card (F.X s) = n + 2) :
    ∀ k : ℕ,
      (∀ t, CommutesBoth F s n ((strCarrier F P k).pass s) ((strCarrier F P k).pass s)
        (tupleProj F s n P D k t)) ∧
      (∀ t, (tupleProj F s n P D k t)ᴴ = tupleProj F s n P D k t ∧
        tupleProj F s n P D k t * tupleProj F s n P D k t = tupleProj F s n P D k t) ∧
      (∀ t t', t ≠ t' → tupleProj F s n P D k t * tupleProj F s n P D k t' = 0) ∧
      ∑ t, tupleProj F s n P D k t = O ⊗ₖ (1 : Matrix (Str Y k) (Str Y k) ℂ)
  | 0 => by
    refine ⟨fun t => proj_commutesBoth F s n _, fun t => ⟨?_, ?_⟩, fun t t' h => ?_, ?_⟩
    · show (O ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ = O ⊗ₖ (1 : Matrix Unit Unit ℂ)
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, F.regularProjection_adjoint s n]
    · show (O ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (O ⊗ₖ (1 : Matrix Unit Unit ℂ)) = O ⊗ₖ (1 : Matrix Unit Unit ℂ)
      rw [← Matrix.mul_kronecker_mul, F.regularProjection_idem s n, Matrix.one_mul]
    · exact absurd (Subsingleton.elim t t') h
    · rw [Fintype.sum_unique]; rfl
  | k + 1 => by
    obtain ⟨hcb, hpr, hor, hsum⟩ := tupleProj_props full k
    have hΘ := thetaStr_projections F s n P D full (k + 1) k (by omega)
    set E : (Fin k → Fin (n + 2)) → Matrix (H × Str Y (k + 1)) (H × Str Y (k + 1)) ℂ :=
      fun t' => reN F s n (tupleProj F s n P D k t' ⊗ₖ (1 : Matrix Y Y ℂ)) with hE
    have Ecomm : ∀ t' i, E t' * thetaStr F s n P D (k + 1) k i = thetaStr F s n P D (k + 1) k i * E t' :=
      fun t' i => reN_comm_thetaStr F s n P D k i fun w hw => ((hcb t').2 w hw).2
    have EE : ∀ t' t'', E t' * E t'' = reN F s n ((tupleProj F s n P D k t' * tupleProj F s n P D k t'') ⊗ₖ
        (1 : Matrix Y Y ℂ)) := by
      intro t' t''
      rw [hE]
      erw [reNs_mul F s n]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hT : ∀ t : Fin (k + 1) → Fin (n + 2), tupleProj F s n P D (k + 1) t =
        E (fun j => t j.castSucc) * thetaStr F s n P D (k + 1) k (t (Fin.last k)) := fun t => rfl
    refine ⟨fun t => ?_, fun t => ⟨?_, ?_⟩, fun t t' h => ?_, ?_⟩
    · rw [hT]
      exact commutesBoth_mul F s n _ (ext_commutesBoth F s n _ _ (hcb _))
        (thetaStr_commutesBoth F s n P D full (k + 1) k (by omega) _)
    · rw [hT, Matrix.conjTranspose_mul, (hΘ.1 _), hE, reN_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ((hpr _).1)]
      exact (Ecomm _ _).symm
    · rw [hT, Matrix.mul_assoc, ← Matrix.mul_assoc (thetaStr F s n P D (k + 1) k _), ← Ecomm,
        Matrix.mul_assoc, (hΘ.2.1 _ _), if_pos rfl, ← Matrix.mul_assoc, EE, (hpr _).2]
    · rw [hT, hT, Matrix.mul_assoc, ← Matrix.mul_assoc (thetaStr F s n P D (k + 1) k _), ← Ecomm,
        Matrix.mul_assoc, (hΘ.2.1 _ _), ← Matrix.mul_assoc, EE]
      by_cases hl : t (Fin.last k) = t' (Fin.last k)
      · have hi : (fun j : Fin k => t j.castSucc) ≠ (fun j : Fin k => t' j.castSucc) := by
          intro e
          apply h
          funext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · exact hl
          · exact congrFun e j
        rw [hor _ _ hi, Matrix.zero_kronecker, reN_zero, Matrix.zero_mul]
      · rw [if_neg hl, Matrix.mul_zero]
    · rw [← (Fin.snocEquiv fun _ => Fin (n + 2)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.snocEquiv_apply, hT, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_comm]
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hE' : (∑ a : Fin k → Fin (n + 2), E fun j => a j) =
          O ⊗ₖ (1 : Matrix (Str Y (k + 1)) (Str Y (k + 1)) ℂ) := by
        simp only [hE]
        rw [← reN_sum, ← numSum_kron, hsum]
        exact reNs_proj F s n
      rw [hE', hΘ.2.2, ← Matrix.mul_kronecker_mul, F.regularProjection_idem s n, Matrix.one_mul]
