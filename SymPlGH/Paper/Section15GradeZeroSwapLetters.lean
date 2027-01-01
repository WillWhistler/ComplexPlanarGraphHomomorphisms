module

public import SymPlGH.Paper.Section15GradeZeroBentPasses
public import SymPlGH.Paper.Section15StepsLiftsRuleStrings
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, letters of both sides: exchanging two adjacent letters of different sides

For a string `A F_L F_R B` with a letter of `F_L` followed by a letter of `F_R` (each possibly dual), the passage of
the fine classes of Step 1, `F_L ⊗ F_R → F_R ⊗ F_L`, beside the identities of `A` and `B`, is a unitary `σ` from the
string onto `A F_R F_L B` (`letterSwapAt`). When the passages of the two sides through a wire `T` satisfy the Yang–Baxter
relation with the passage of Step 1, `σ` carries the passage of the string through `T` to that of the exchanged
string (`letterSwapAt_natural`). The relation (15.neutral) is carried back along any unitary that intertwines the passages
(`neutral_of_intertwine`). Repeated exchanges carry every string to a string whose letters of `F_R` come first
(`inversions`, `induction_of_swap`).

* `neutral_of_intertwine`: (15.neutral) for `σ P σ^*` and the passage `c'` gives (15.neutral) for `P` and `c` when
  `c' (σ ⊗ 1) = (1 ⊗ σ) c`.
* `letterSwapAt`, `letterSwapAt_unitary`, `letterSwapAt_natural`.
* `inversions`, `inversions_swap`, `swap_or_sorted`, `induction_of_swap`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Transfer

variable {Tw Xs Xs' : Type} [Fintype Tw] [DecidableEq Tw] [Fintype Xs] [DecidableEq Xs] [Fintype Xs']
  [DecidableEq Xs']

theorem kron_one_mulVec_pair (M : Matrix Xs' Xs ℂ) (x : Xs → ℂ) (v : Tw → ℂ) :
    (M ⊗ₖ (1 : Matrix Tw Tw ℂ)) *ᵥ (fun r : Xs × Tw => x r.1 * v r.2) = fun r => (M *ᵥ x) r.1 * v r.2 := by
  funext ⟨a, t⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem one_kron_mulVec_pair (M : Matrix Xs' Xs ℂ) (x : Xs → ℂ) (v : Tw → ℂ) :
    ((1 : Matrix Tw Tw ℂ) ⊗ₖ M) *ᵥ (fun r : Tw × Xs => v r.1 * x r.2) = fun r => v r.1 * (M *ᵥ x) r.2 := by
  funext ⟨t, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [Ne.symm h]) (by simp)]
  simp only [Finset.mul_sum, if_true]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **(15.neutral) carried back along a unitary intertwiner**: if `σ` is unitary and `c' (σ ⊗ 1) = (1 ⊗ σ) c`, then
(15.neutral) for `σ P σ^*` and `c'` gives (15.neutral) for `P` and `c`, with the unitary `σ^* U' σ`. -/
theorem neutral_of_intertwine {σ : Matrix Xs' Xs ℂ} (h1 : σᴴ * σ = 1) (h2 : σ * σᴴ = 1)
    {c : Matrix (Tw × Xs) (Xs × Tw) ℂ} {c' : Matrix (Tw × Xs') (Xs' × Tw) ℂ} (hnat : MatrixPassNatural c c' σ)
    {P : Matrix Xs Xs ℂ} {v : Tw → ℂ} (h : NeutralRelation (σ * P * σᴴ) c' v) : NeutralRelation P c v := by
  obtain ⟨U', hU'1, hU'2, hU'3⟩ := h
  have eL : σᴴ * (σ * P * σᴴ) = P * σᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have eR : σ * P * σᴴ * σ = σ * P := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have hP : σᴴ * (σ * P * σᴴ) * σ = P := by rw [eL, Matrix.mul_assoc, h1, Matrix.mul_one]
  have k : ∀ A B : Matrix Xs' Xs' ℂ, (σᴴ * A * σ) * (σᴴ * B * σ) = σᴴ * (A * B) * σ := by
    intro A B
    calc (σᴴ * A * σ) * (σᴴ * B * σ) = σᴴ * A * (σ * σᴴ) * B * σ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hadj : (σᴴ * U' * σ)ᴴ = σᴴ * U'ᴴ * σ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨σᴴ * U' * σ, ?_, ?_, fun x hx => ?_⟩
  · conv_lhs => rw [← hP]
    conv_rhs => rw [← hP]
    rw [k, k, hU'1]
  · conv_lhs => rw [← hP]
    rw [hadj, k, k, hU'2, hP]
  · have hx' : (σ * P * σᴴ) *ᵥ (σ *ᵥ x) = σ *ᵥ x := by
      rw [Matrix.mulVec_mulVec, eR, ← Matrix.mulVec_mulVec, hx]
    have e1 := hU'3 (σ *ᵥ x) hx'
    have e2 : c' *ᵥ (fun r => (σ *ᵥ x) r.1 * v r.2) = ((1 : Matrix Tw Tw ℂ) ⊗ₖ σ) *ᵥ (c *ᵥ fun r => x r.1 * v r.2) := by
      rw [← kron_one_mulVec_pair, Matrix.mulVec_mulVec, hnat, ← Matrix.mulVec_mulVec]
    have e4 : (c *ᵥ fun r => x r.1 * v r.2) =
        ((1 : Matrix Tw Tw ℂ) ⊗ₖ σᴴ) *ᵥ (((1 : Matrix Tw Tw ℂ) ⊗ₖ σ) *ᵥ (c *ᵥ fun r => x r.1 * v r.2)) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, Matrix.one_kronecker_one,
        Matrix.one_mulVec]
    rw [e4, ← e2, e1, one_kron_mulVec_pair, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end Transfer

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

section Swap

variable (du₁ du₂ : Bool) (B : List FineLetter)

/-- **The exchange of a letter of `F_L` and a following letter of `F_R`** behind the letters `A`: the passage of
Step 1, `F_L ⊗ F_R → F_R ⊗ F_L`, beside the identities of `A` and `B`. -/
def letterSwapAt : (A : List FineLetter) →
    Matrix (stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B)) ℂ
  | [] => (finePass d false true ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
      (Equiv.prodAssoc (fineWire d true) (fineWire d false) (stringWire d B)).symm
      (Equiv.prodAssoc (fineWire d false) (fineWire d true) (stringWire d B)).symm
  | a :: A => (1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt A

theorem finePass_unitary (i j : Bool) :
    (finePass d i j)ᴴ * finePass d i j = 1 ∧ finePass d i j * (finePass d i j)ᴴ = 1 :=
  ⟨((fine_passages d).1 i j).2.1, ((fine_passages d).1 i j).2.2.1⟩

/-- **The exchange is unitary.** -/
theorem reassoc_unitary {A₁ A₂ C : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype C] [DecidableEq C] (τ : Matrix (A₂ × A₁) (A₁ × A₂) ℂ) (h1 : τᴴ * τ = 1) (h2 : τ * τᴴ = 1) :
    ((τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm)ᴴ *
        (τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm = 1 ∧
      (τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm *
        ((τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm)ᴴ = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h1, h2, Matrix.one_mul]
  constructor <;> rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem one_kron_unitary {A C C' : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype C']
    [DecidableEq C'] (σ : Matrix C' C ℂ) (h1 : σᴴ * σ = 1) (h2 : σ * σᴴ = 1) :
    ((1 : Matrix A A ℂ) ⊗ₖ σ)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ σ) = 1 ∧
      ((1 : Matrix A A ℂ) ⊗ₖ σ) * ((1 : Matrix A A ℂ) ⊗ₖ σ)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h1, h2, Matrix.one_mul]
  constructor <;> rw [Matrix.one_kronecker_one]

/-- **The exchange is unitary.** -/
theorem letterSwapAt_unitary : ∀ A : List FineLetter,
    (letterSwapAt d du₁ du₂ B A)ᴴ * letterSwapAt d du₁ du₂ B A = 1 ∧ letterSwapAt d du₁ du₂ B A * (letterSwapAt d du₁ du₂ B A)ᴴ = 1
  | [] => reassoc_unitary (finePass d false true) (finePass_unitary d false true).1 (finePass_unitary d false true).2
  | a :: A => one_kron_unitary (letterSwapAt d du₁ du₂ B A) (letterSwapAt_unitary A).1 (letterSwapAt_unitary A).2

variable {d}

/-- **The exchange carries the passage of the string to that of the exchanged string**, when the passages `c` of the
two sides through `T` have Hermitian entries and satisfy the Yang–Baxter relation with the passage of Step 1. -/
theorem letterSwapAt_natural {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (herm : ∀ b a a', (passageBlock (c b) a a').IsHermitian)
    (yb : ProbeHalfBraid (finePass d false true) (c false) (c true)) :
    ∀ A : List FineLetter, MatrixPassNatural (stringPass d c (A ++ (false, du₁) :: (true, du₂) :: B))
      (stringPass d c (A ++ (true, du₂) :: (false, du₁) :: B)) (letterSwapAt d du₁ du₂ B A)
  | [] => by
    have hl : ∀ l : FineLetter, letterPass d c l = c l.1 := fun l => by
      unfold letterPass
      split_ifs
      · exact letterPassDual_eq_self (herm l.1)
      · rfl
    have n0 := ((probeHalfBraid_iff_cableNatural _ _ _).1 yb).kronecker (MatrixPassNatural.one (stringPass d c B))
    have n1 := n0.reindex (Equiv.prodAssoc (fineWire d false) (fineWire d true) (stringWire d B)).symm
      (Equiv.prodAssoc (fineWire d true) (fineWire d false) (stringWire d B)).symm
    show MatrixPassNatural (successiveCablePassage (letterPass d c (false, du₁))
        (successiveCablePassage (letterPass d c (true, du₂)) (stringPass d c B)))
      (successiveCablePassage (letterPass d c (true, du₂))
        (successiveCablePassage (letterPass d c (false, du₁)) (stringPass d c B))) _
    rw [hl, hl, SymPlGH.Evaluation.Odd.Codes.successiveCablePassage_assoc,
      SymPlGH.Evaluation.Odd.Codes.successiveCablePassage_assoc]
    exact n1
  | a :: A => by
    show MatrixPassNatural (successiveCablePassage (letterPass d c a)
        (stringPass d c (A ++ (false, du₁) :: (true, du₂) :: B)))
      (successiveCablePassage (letterPass d c a) (stringPass d c (A ++ (true, du₂) :: (false, du₁) :: B)))
      ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)
    exact (MatrixPassNatural.one (letterPass d c a)).kronecker (letterSwapAt_natural c herm yb A)

end Swap

/-! ### Inversions -/

/-- The number of pairs of a letter of `F_L` before a letter of `F_R`. -/
def inversions : List FineLetter → ℕ
  | [] => 0
  | l :: L => (if l.1 then 0 else (L.filter fun m => m.1).length) + inversions L

theorem inversions_swap (du₁ du₂ : Bool) (B : List FineLetter) : ∀ A : List FineLetter,
    inversions (A ++ (false, du₁) :: (true, du₂) :: B) = inversions (A ++ (true, du₂) :: (false, du₁) :: B) + 1
  | [] => by
    simp only [List.nil_append, inversions, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons,
      zero_add]
    omega
  | a :: A => by
    have ih := inversions_swap du₁ du₂ B A
    have hf : ((A ++ (false, du₁) :: (true, du₂) :: B).filter fun m => m.1) =
        ((A ++ (true, du₂) :: (false, du₁) :: B).filter fun m => m.1) := by
      simp [List.filter_append]
    simp only [List.cons_append, inversions, hf, ih]
    omega

/-- **Every string has a letter of `F_L` followed by a letter of `F_R`, or has its letters of `F_R` first.** -/
theorem swap_or_sorted : ∀ L : List FineLetter,
    (∃ (A : List FineLetter) (du₁ du₂ : Bool) (B : List FineLetter), L = A ++ (false, du₁) :: (true, du₂) :: B) ∨
    (∃ A B : List FineLetter, L = A ++ B ∧ (∀ l ∈ A, l.1 = true) ∧ ∀ l ∈ B, l.1 = false)
  | [] => Or.inr ⟨[], [], rfl, by simp, by simp⟩
  | l :: L => by
    rcases swap_or_sorted L with ⟨A, du₁, du₂, B, rfl⟩ | ⟨A, B, rfl, hA, hB⟩
    · exact Or.inl ⟨l :: A, du₁, du₂, B, rfl⟩
    · obtain ⟨b, du⟩ := l
      cases b
      · cases A with
        | nil => exact Or.inr ⟨[], (false, du) :: B, rfl, by simp, by
            intro m hm
            rcases List.mem_cons.1 hm with rfl | hm
            · rfl
            · exact hB m hm⟩
        | cons a A =>
          obtain ⟨ab, adu⟩ := a
          have hab : ab = true := hA _ (List.mem_cons_self ..)
          subst hab
          exact Or.inl ⟨[], du, adu, A ++ B, rfl⟩
      · exact Or.inr ⟨(true, du) :: A, B, rfl, by
          intro m hm
          rcases List.mem_cons.1 hm with rfl | hm
          · rfl
          · exact hA m hm, hB⟩

/-- **Induction along exchanges**: a property of strings that holds for every string whose letters of `F_R` come
first, and that passes from the exchanged string `A F_R F_L B` to `A F_L F_R B`, holds for every string. -/
theorem induction_of_swap {Pr : List FineLetter → Prop}
    (sorted : ∀ A B : List FineLetter, (∀ l ∈ A, l.1 = true) → (∀ l ∈ B, l.1 = false) → Pr (A ++ B))
    (swap : ∀ (A : List FineLetter) (du₁ du₂ : Bool) (B : List FineLetter),
      Pr (A ++ (true, du₂) :: (false, du₁) :: B) → Pr (A ++ (false, du₁) :: (true, du₂) :: B)) :
    ∀ L : List FineLetter, Pr L := by
  intro L
  induction h : inversions L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rcases swap_or_sorted L with ⟨A, du₁, du₂, B, rfl⟩ | ⟨A, B, rfl, hA, hB⟩
    · refine swap A du₁ du₂ B (ih _ ?_ _ rfl)
      rw [← h, inversions_swap]
      omega
    · exact sorted A B hA hB

end SymPlGH.Paper.Section15Steps
