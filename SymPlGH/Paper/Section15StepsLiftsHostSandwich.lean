module

public import SymPlGH.Paper.Section15StepsLiftsEncoding
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable
public import SymPlGH.Paper.Section15StepsLiftsPadGram
public import SymPlGH.Paper.Section15StepsLiftsUnique

/-!
# Section 15.11, group D8: the passage through the host and the host sandwich (60b)

Let `X` be an object with its lift at the place, `C = ε_{V,Vᵛ}` the concatenation of the two legs onto the host
`E = T⁺` of the empty string.

* `liftHostPass`: the passage of `X` through the host, read on `M ⊗ H`: `D_host = (C^* ⊗ 1) c_{X,E} (1 ⊗ C)`.
* `liftHostPass_eq`: `D_host = (1_M ⊗ ψ)(φ ⊗ 1_H)` (from the host clause of the lift, `C^* C` being the product
  over `𝒩` and the balance sliding through `ψ` and absorbed by `φ`).
* `hostSandwich`: the planar composite `S = (Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)` on `H ⊗ X ⊗ M`.
* `hostSandwich_liftHostPass`: `S_host = B A^*` (60b), `A`, `B` the two encodings of the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mm H Xo L : Type} [Fintype Mm] [DecidableEq Mm] [Fintype H] [DecidableEq H] [Fintype Xo]
  [DecidableEq Xo] [Fintype L] [DecidableEq L]

/-- **A map on the first two factors slides through `1 ⊗ ψ`** when its second factor does through `ψ`. -/
theorem kron_slide_one_kron (r : Matrix Mm Mm ℂ) (l : Matrix H H ℂ) (lL : Matrix L L ℂ)
    (ψ : Matrix (H × Xo) (L × H) ℂ)
    (hψ : (l ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ = ψ * (lL ⊗ₖ (1 : Matrix H H ℂ))) :
    ((r ⊗ₖ l) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ((1 : Matrix Mm Mm ℂ) ⊗ₖ ψ).submatrix (Equiv.prodAssoc Mm H Xo) id =
      ((1 : Matrix Mm Mm ℂ) ⊗ₖ ψ).submatrix (Equiv.prodAssoc Mm H Xo) id *
        ((r ⊗ₖ lL) ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc Mm L H).symm
          (Equiv.prodAssoc Mm L H).symm := by
  ext ⟨⟨m, h⟩, ξ⟩ ⟨m₀, ⟨x, h₀⟩⟩
  have e := congrFun (congrFun hψ (h, ξ)) (x, h₀)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e ⊢
  simp only [mul_assoc, mul_left_comm _ (r m m₀), ← Finset.mul_sum]
  rw [e]


/-- The Kronecker product with a fixed factor commutes with finite sums. -/
theorem sum_kronecker_right {ι A B A' B' : Type} (t : Finset ι) (f : ι → Matrix A B ℂ) (Z : Matrix A' B' ℂ) :
    (∑ i ∈ t, f i) ⊗ₖ Z = ∑ i ∈ t, (f i ⊗ₖ Z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]

/-- A submatrix of a finite sum is the sum of the submatrices. -/
theorem submatrix_finsum {ι A B A' B' : Type} (t : Finset ι) (f : ι → Matrix A B ℂ) (e : A' → A) (e' : B' → B) :
    (∑ i ∈ t, f i).submatrix e e' = ∑ i ∈ t, (f i).submatrix e e' := by
  ext x y
  simp [Matrix.sum_apply]


/-- Two blocks of two sums exchanged. -/
theorem sum_swap_blocks {A B C D' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D']
    (f : A → B → C → D' → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The last of five sums moved first, and the middle pair before the first pair. -/
theorem sum_five_reorder {A B C D' E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D'] [Fintype E]
    (f : A → B → C → D' → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ c, ∑ d, ∑ a, ∑ b, f a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        calc ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ e, ∑ d, f a b c d e :=
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
          _ = ∑ e, ∑ c, ∑ d, f a b c d e := Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
        calc ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := Finset.sum_comm
    _ = ∑ e, ∑ c, ∑ d, ∑ a, ∑ b, f a b c d e :=
        Finset.sum_congr rfl fun e _ => sum_swap_blocks (fun a b c d => f a b c d e)


/-- `(A B) ⊗ 1 = (A ⊗ 1)(B ⊗ 1)`. -/
theorem kron_one_mul_split {A B C' Z : Type} [Fintype B] [Fintype Z] [DecidableEq Z]
    (X : Matrix A B ℂ) (Y : Matrix B C' ℂ) :
    (X * Y) ⊗ₖ (1 : Matrix Z Z ℂ) = (X ⊗ₖ (1 : Matrix Z Z ℂ)) * (Y ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]


/-- Six sums reordered: `∑ a b c d e f = ∑ e c d f a b`. -/
theorem sum_six_reorder {A B C D' E F' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D'] [Fintype E]
    [Fintype F'] (g : A → B → C → D' → E → F' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, g a b c d e f = ∑ e, ∑ c, ∑ d, ∑ f, ∑ a, ∑ b, g a b c d e f := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, g a b c d e f = ∑ a, ∑ b, ∑ e, ∑ f, ∑ c, ∑ d, g a b c d e f :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          sum_swap_blocks (fun c d e f => g a b c d e f)
    _ = ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, ∑ d, g a b c d e f := sum_swap_blocks (fun a b e f => ∑ c, ∑ d, g a b c d e f)
    _ = ∑ e, ∑ f, ∑ c, ∑ d, ∑ a, ∑ b, g a b c d e f :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
          sum_swap_blocks (fun a b c d => g a b c d e f)
    _ = ∑ e, ∑ c, ∑ f, ∑ d, ∑ a, ∑ b, g a b c d e f :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ c, ∑ d, ∑ f, ∑ a, ∑ b, g a b c d e f :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

end Generic

section GramSucc

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => F.Tup sort

/-- **The Gram matrix of the concatenation of the padding**, for lists of any positive number of entries:
`C^* C = (bal(r_V, l_T) ⊗ 1)(1 ⊗ bal(r_T, l_{Vᵛ}))`. -/
theorem padConc_gram_succ (T : List Bool) :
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
    have h := strConcat_adjoint_mul_succ K sort (true :: T) [false]
    exact h
  have h₁ : ε₁ᴴ * ε₁ = balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft F sort) :=
    strConcat_adjoint_mul_succ K sort [true] T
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

end GramSucc

section LiftSucc

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **A passage is fixed by the product over `𝒩` of `𝒩 ⊗ T` and the lift.** -/
theorem isLiftPassage_target_succ (Λ : LiftAt K sort pc Xo cX) {T : List Bool}
    {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (h : IsLiftPassage Λ T Rm) :
    balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Rm = Rm := by
  have hP : (Rmᴴ * Rm) * (Rmᴴ * Rm) = Rmᴴ * Rm := by
    rw [h.1]
    exact balanceWith_idem (Λ.bim.isRightActionOf) (isLeftActionOf_adjLeft (sort := sort))
  rw [← h.2.1]
  exact fixed_of_partialIsometry Rm hP

/-- `ψ` carries the product of `𝒩 ⊗ T` with `H` to that of `𝒩 ⊗ T` with the lift. -/
theorem lift_psi_balance_succ (Λ : LiftAt K sort pc Xo cX) (T : List Bool) :
    ((balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft (Y := strType q [false]) F sort) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc _ _ Xo).symm (Equiv.prodAssoc _ _ Xo).symm) *
      ((1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ) ⊗ₖ Λ.ψ) =
    ((1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ) ⊗ₖ Λ.ψ) *
      ((balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
  unfold balanceWith
  rw [sum_smul_kronecker_left, sum_smul_kronecker_left, submatrix_sum_smul, submatrix_sum_smul,
    Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.submatrix_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← kron_kron_one_assoc, ← kron_kron_one_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Λ.ψ_left, Matrix.mul_one, Matrix.one_mul]
  rfl

end LiftSucc

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) (sort) → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The passage of an object through the host, read on `M ⊗ H`**: `D_host = (C^* ⊗ 1) c_{X,E} (1 ⊗ C)`,
`C = ε_{V,Vᵛ}`. -/
def liftHostPass {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ) :
    Matrix (((G × strType q [true]) × (G × strType q [false])) × Xo)
      (Xo × ((G × strType q [true]) × (G × strType q [false]))) ℂ :=
  ((strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX [] *
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)

/-- **The balance of `M ⊗_𝒩 X^♮` fixes `φ`**: `B φ = φ`, when the leg `M` is cut by an idempotent. -/
theorem balance_mul_phi {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l * Y.Λ.φ =
      Y.Λ.φ := by
  set Bl := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l
    with hBl
  have hidem : Bl * Bl = Bl := balanceWith_idem
    (isRightActionOf_adjRight (Y := strType q [true]) (sort := sort) ((shoreKindCharts M).strCarrier [true]))
    Y.Λ.bim.isLeftActionOf
  have hcomm : Bl * (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) =
      (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bl := by
    rw [hBl, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, legMs, adjLeft_adjRight_comm]
  have hsrc : Y.Λ.φᴴ * Y.Λ.φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : Y.Λ.φ * (Y.Λ.φᴴ * Y.Λ.φ) = Y.Λ.φ := by
    rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
  have hrng : Y.Λ.φ * Y.Λ.φᴴ = (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bl := Y.Λ.φ_range
  calc Bl * Y.Λ.φ = Bl * (Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ) := by rw [Matrix.mul_assoc, hpi]
    _ = (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Bl * Bl) * Y.Λ.φ := by
        rw [hrng, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm]
        simp only [Matrix.mul_assoc]
    _ = Y.Λ.φ := by rw [hidem, ← hrng, Matrix.mul_assoc, hpi]

/-- **(60b), the host: `D_host = (1_M ⊗ ψ)(φ ⊗ 1_H)`.** -/
theorem liftHostPass_eq {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    liftHostPass cX =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.ψ).submatrix
          (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id *
        (Y.Λ.φ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm := by
  set Cc := strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl with hCc
  set Ψ' := ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.ψ).submatrix
    (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id with hΨ
  set Φ' := (Y.Λ.φ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
    (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
    (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm with hΦ
  have hhost : (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' * Φ' = cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc) := Y.Λ.host
  have hgram : Ccᴴ * Cc = balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ (shoreKindCharts M) sort [true] [false]
  -- the balance of `M ⊗_𝒩 H` slides through `1 ⊗ ψ` to that of `M ⊗_𝒩 X^♮`
  have hslide : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' =
      Ψ' * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm := by
    have hterm : ∀ a b : G,
        ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1) ⊗ₖ
            adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' =
          Ψ' * ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single a 1) ⊗ₖ
            Y.Λ.bim.l (Pi.single b 1)) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
              (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
              (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm := fun a b =>
      kron_slide_one_kron _ _ _ _ (Y.Λ.ψ_left (Pi.single b 1)).symm
    simp only [balanceWith, sum_kronecker_right, submatrix_finsum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_kronecker,
      Matrix.submatrix_smul, Matrix.smul_mul, Matrix.mul_smul, hterm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Matrix.mul_smul]
    rfl
  have habs : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm * Φ' = Φ' := by
    rw [hΦ, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, balance_mul_phi Y hP]
  calc liftHostPass cX = (Ccᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc)) := by
        rw [liftHostPass, Matrix.mul_assoc]
    _ = ((Ccᴴ * Cc) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' * Φ' := by
        rw [← hhost]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Ccᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = Ψ' * Φ' := by rw [hgram, hslide, Matrix.mul_assoc, habs]

/-- **The host sandwich** `S = (Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)` on `H ⊗ X ⊗ M` of a passage
`D : X ⊗ M H → M H ⊗ X`: a pair `H M` is inserted at the right by `Ω`, `D` passes `X` through the first `M` and
the new `H`, and the first `H M` is closed by `Ω^*`. -/
def hostSandwich {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (Dm : Matrix (((G × strType q [true]) × (G × strType q [false])) × Xo)
      (Xo × ((G × strType q [true]) × (G × strType q [false]))) ℂ) :
    Matrix ((G × strType q [false]) × (Xo × (G × strType q [true])))
      ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ :=
  Matrix.of fun o i => ∑ h' : G × strType q [false], ∑ m'' : G × strType q [true],
    star (capVec M sort pc (i.1, m'')) * capVec M sort pc (h', o.2.2) *
      Dm ((m'', o.1), o.2.1) (i.2.1, (i.2.2, h'))

/-- **(60b), the host sandwich: `S_host = B A^*`**, `A`, `B` the two encodings of the lift. -/
theorem hostSandwich_liftHostPass {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    hostSandwich (M := M) (pc := pc) (liftHostPass cX) = liftEncodingR Y * (liftEncoding Y)ᴴ := by
  rw [liftHostPass_eq Y hP]
  ext ⟨h'', ξ'', m'⟩ ⟨h, ξ, m⟩
  simp only [hostSandwich, liftEncoding, liftEncodingR, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, star_sum, star_mul', star_star, Prod.mk.injEq, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [sum_five_reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map of `M L` on the source passes `φ ⊗ 1 ⊗ 1`: `srcML(A) (φ ⊗ 1 ⊗ 1) = (A φ ⊗ 1 ⊗ 1)`. -/
theorem srcML_mul_padA4 {Mt Ut Lt Ht Xo' : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
    [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo'] [DecidableEq Xo']
    (A : Matrix (Mt × Lt) (Mt × Lt) ℂ) (φ : Matrix (Mt × Lt) (Xo' × Mt) ℂ) :
    srcML (Ut := Ut) (Ht := Ht) A * padA4 φ = padA4 (A * φ) := by
  ext ⟨⟨⟨a, l⟩, u⟩, h⟩ ⟨x, ⟨⟨a', u'⟩, h'⟩⟩
  simp only [srcML, padA4, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply, id, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hu : u = u' <;> by_cases hh : h = h' <;> simp [hu, hh, Finset.sum_mul]

/-- **The passage of an object through a string, read on `M ⊗ U ⊗ H`**:
`D_T = (C_T^* ⊗ 1) c_{X,T⁺} (1 ⊗ C_T)`. -/
def liftStringPass {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ)
    (T : List Bool) :
    Matrix ((((G × strType q [true]) × (G × strType q T)) × (G × strType q [false])) × Xo)
      (Xo × (((G × strType q [true]) × (G × strType q T)) × (G × strType q [false]))) ℂ :=
  ((padConc (shoreKindCharts M) sort T)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX T *
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc (shoreKindCharts M) sort T)

/-- **(60b), the strings: `D_T = (1_{MU} ⊗ ψ)(1_M ⊗ R_T ⊗ 1_H)(φ ⊗ 1_{UH})`.** -/
theorem liftStringPass_eq {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (T : List Bool) :
    liftStringPass cX T =
      padA2 (Mt := G × strType q [true]) (Ut := G × strType q T) Y.Λ.ψ * padA3 (Ht := G × strType q [false]) (Y.R T) *
        padA4 (Ut := G × strType q T) (Ht := G × strType q [false]) Y.Λ.φ := by
  have hpass := Y.isPass T
  have hgen : padGen (padConc (shoreKindCharts M) sort T) Y.Λ.ψ Y.Λ.φ (Y.R T) = cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc (shoreKindCharts M) sort T) := hpass.2.2.2.2
  set BMU := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
    (adjLeft (Y := strType q T) (shoreFamily M) sort) with hBMU
  set BML := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l
    with hBML
  have hgram := padConc_gram_succ (shoreKindCharts M) sort T
  -- the balance of `M U` passes `1 ⊗ R ⊗ 1` as that of `M L`
  have hMU : onMU (Lt := Y.Λ.L) (Ht := G × strType q [false]) BMU * padA3 (Y.R T) =
      padA3 (Y.R T) * srcML BML := by
    rw [hBMU, hBML, balanceWith, balanceWith, onMU_sum, srcML_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [onMU_smul, srcML_smul, Matrix.smul_mul, Matrix.mul_smul,
      padA3_srcML_kron (Y.R T) _ _ _ (hpass.2.2.1 (Pi.single p.2 1))]
  have hUL := onUL_padA3_of (Mt := G × strType q [true]) (Ht := G × strType q [false]) _ (Y.R T)
    (isLiftPassage_target_succ Y.Λ hpass)
  calc liftStringPass cX T
      = (((padConc (shoreKindCharts M) sort T)ᴴ * padConc (shoreKindCharts M) sort T) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          padA2 (Mt := G × strType q [true]) (Ut := G × strType q T) Y.Λ.ψ *
          padA3 (Ht := G × strType q [false]) (Y.R T) * padA4 (Ut := G × strType q T) (Ht := G × strType q [false]) Y.Λ.φ := by
        rw [liftStringPass, Matrix.mul_assoc _ (cX T), ← hgen, padGen]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo Xo ℂ)) (padConc (shoreKindCharts M) sort T ⊗ₖ (1 : Matrix Xo Xo ℂ)),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = padA2 (Mt := G × strType q [true]) (Ut := G × strType q T) Y.Λ.ψ * onMU BMU *
          onUL (Mt := G × strType q [true]) (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l) *
          padA3 (Ht := G × strType q [false]) (Y.R T) * padA4 (Ut := G × strType q T) (Ht := G × strType q [false]) Y.Λ.φ := by
        rw [hgram, kron_one_mul_split, Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo Xo ℂ)) (_ ⊗ₖ (1 : Matrix Xo Xo ℂ)),
          padA2_onUL _ _ _ (lift_psi_balance_succ Y.Λ T), ← Matrix.mul_assoc, padA2_onMU]
    _ = _ := by
        rw [Matrix.mul_assoc _ (onUL _), hUL, Matrix.mul_assoc _ (onMU _), hMU]
        simp only [Matrix.mul_assoc]
        rw [srcML_mul_padA4, balance_mul_phi Y hP]

/-- **The string sandwich** `S_T = (Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)` of a passage
`D : X ⊗ M U H → M U H ⊗ X`, a map `H ⊗ X ⊗ M ⊗ U → U ⊗ H ⊗ X ⊗ M`. -/
def stringSandwich {Xo : Type} [Fintype Xo] [DecidableEq Xo] {T : List Bool}
    (Dm : Matrix ((((G × strType q [true]) × (G × strType q T)) × (G × strType q [false])) × Xo)
      (Xo × (((G × strType q [true]) × (G × strType q T)) × (G × strType q [false]))) ℂ) :
    Matrix ((G × strType q T) × ((G × strType q [false]) × (Xo × (G × strType q [true]))))
      (((G × strType q [false]) × (Xo × (G × strType q [true]))) × (G × strType q T)) ℂ :=
  Matrix.of fun o i => ∑ h' : G × strType q [false], ∑ m'' : G × strType q [true],
    star (capVec M sort pc (i.1.1, m'')) * capVec M sort pc (h', o.2.2.2) *
      Dm (((m'', o.1), o.2.1), o.2.2.1) (i.1.2.1, ((i.1.2.2, i.2), h'))

/-- **(60b), the strings: `S_T = (1_U ⊗ B) R_T (A^* ⊗ 1_U)`.** -/
theorem stringSandwich_liftStringPass {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (T : List Bool) :
    stringSandwich (M := M) (pc := pc) (liftStringPass cX T) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingR Y) * Y.R T *
        ((liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  rw [liftStringPass_eq Y hP T]
  ext ⟨u'', h'', ξ'', m'⟩ ⟨⟨h, ξ, m⟩, u⟩
  simp only [stringSandwich, padA2, padA3, padA4, liftEncoding, liftEncodingR, Matrix.of_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, Equiv.coe_refl, Prod.map_apply, id, star_sum, star_mul',
    star_star, Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  rw [sum_six_reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **(60c), the host**: `λ₀⁻¹ S_host^* S_host = A A^*`. -/
theorem hostSandwich_gram {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc) :
    lam⁻¹ • ((hostSandwich (M := M) (pc := pc) (liftHostPass cX))ᴴ * hostSandwich (M := M) (pc := pc) (liftHostPass cX)) =
      liftEncoding Y * (liftEncoding Y)ᴴ := by
  rw [hostSandwich_liftHostPass Y hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show liftEncoding Y * (liftEncodingR Y)ᴴ * (liftEncodingR Y * (liftEncoding Y)ᴴ) =
      liftEncoding Y * ((liftEncodingR Y)ᴴ * liftEncodingR Y) * (liftEncoding Y)ᴴ by simp only [Matrix.mul_assoc],
    liftEncodingR_gram Y lam hgram hQ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hlam, one_smul]

/-- **(60c), the strings**: `λ₀⁻¹ (1_U ⊗ S_host^*) S_T = (1_U ⊗ A) R_T (A^* ⊗ 1_U)`. -/
theorem stringSandwich_compress {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (T : List Bool) :
    lam⁻¹ • (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
        (hostSandwich (M := M) (pc := pc) (liftHostPass cX))ᴴ) *
        stringSandwich (M := M) (pc := pc) (liftStringPass cX T)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncoding Y) * Y.R T *
        ((liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  rw [hostSandwich_liftHostPass Y hP, stringSandwich_liftStringPass Y hP T, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have e : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (liftEncoding Y * (liftEncodingR Y)ᴴ)) *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingR Y) =
      lam • ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncoding Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, liftEncodingR_gram Y lam hgram hQ,
      Matrix.mul_smul, Matrix.mul_one, Matrix.kronecker_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam,
    one_smul]

end Shores

end SymPlGH.Paper.Section15Steps
