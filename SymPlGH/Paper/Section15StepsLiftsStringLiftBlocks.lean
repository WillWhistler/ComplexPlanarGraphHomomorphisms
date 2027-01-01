module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftMaps

/-!
# Section 15.11, Lemma 15.43(iv): the blocks of the passage `R̃_{X,T}`

For a string `T` with `U = 𝒩 ⊗ T`, the passage `c_T : X ⊗ T⁺ → T⁺ ⊗ X` with entries `c_T(a, x)`, the insertion
`ι_T : M ⊗ U → T⁺ ⊗ M` and the contraction `β_T : H ⊗ T⁺ → U ⊗ H`:

* `blkPass`, `passBlkL`, `passBlkR`: matrices on `Y ⊗ U → U ⊗ Y`, `Y ⊗ U`, `U ⊗ Y` (with `Y = D ⊗ K`) given by their
  entries over `D`, and their products;
* `strBlk c a x = (β_T ⊗ M)(H ⊗ (c(a, x) ⊗ M) ι_T) : H ⊗ M ⊗ U → U ⊗ H ⊗ M`, the entries of `R̃`;
* `strPassT c : (X ⊗ H ⊗ M) ⊗ U → U ⊗ (X ⊗ H ⊗ M)`, **the passage `R̃_{X,T}`**, and
  `strLiftPass c i = (U ⊗ i^*) R̃ (i ⊗ U)` on the range of an isometry `i`;
* `strPassT_left`, `strPassT_right`: `R̃` commutes with the two actions of `𝒩`;
* `strPassT_adj_mul`, `strPassT_mul_adj`: `R̃^* R̃` and `R̃ R̃^*` on their entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section BlkGeneric

variable {D K U : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]

/-- The matrix on `(D ⊗ K) ⊗ U → U ⊗ (D ⊗ K)` with the entries `B(a, x) : K ⊗ U → U ⊗ K`. -/
def blkPass (B : D → D → Matrix (U × K) (K × U) ℂ) : Matrix (U × (D × K)) ((D × K) × U) ℂ :=
  Matrix.of fun p q => B p.2.1 q.1.1 (p.1, p.2.2) (q.1.2, q.2)

/-- The matrix on `(D ⊗ K) ⊗ U` with the entries `B(y, x) : K ⊗ U → K ⊗ U`. -/
def passBlkL (B : D → D → Matrix (K × U) (K × U) ℂ) : Matrix ((D × K) × U) ((D × K) × U) ℂ :=
  Matrix.of fun p q => B p.1.1 q.1.1 (p.1.2, p.2) (q.1.2, q.2)

/-- The matrix on `U ⊗ (D ⊗ K)` with the entries `B(a, b) : U ⊗ K → U ⊗ K`. -/
def passBlkR (B : D → D → Matrix (U × K) (U × K) ℂ) : Matrix (U × (D × K)) (U × (D × K)) ℂ :=
  Matrix.of fun p q => B p.2.1 q.2.1 (p.1, p.2.2) (q.1, q.2.2)

theorem blkPass_adj_mul (A B : D → D → Matrix (U × K) (K × U) ℂ) :
    (blkPass A)ᴴ * blkPass B = passBlkL fun y x => ∑ a, (A a y)ᴴ * B a x := by
  ext ⟨⟨y, k⟩, u⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [blkPass, passBlkL, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem blkPass_mul_adj (A B : D → D → Matrix (U × K) (K × U) ℂ) :
    blkPass A * (blkPass B)ᴴ = passBlkR fun a b => ∑ x, A a x * (B b x)ᴴ := by
  ext ⟨u, a, k⟩ ⟨u', b, k'⟩
  simp only [blkPass, passBlkR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

theorem passBlkL_mul (A B : D → D → Matrix (K × U) (K × U) ℂ) :
    passBlkL A * passBlkL B = passBlkL fun y x => ∑ z, A y z * B z x := by
  ext ⟨⟨y, k⟩, u⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [passBlkL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem passBlkR_mul (A B : D → D → Matrix (U × K) (U × K) ℂ) :
    passBlkR A * passBlkR B = passBlkR fun y x => ∑ z, A y z * B z x := by
  ext ⟨u, y, k⟩ ⟨u', x, k'⟩
  simp only [passBlkR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem passBlkL_inj {A B : D → D → Matrix (K × U) (K × U) ℂ} (h : passBlkL A = passBlkL B) : A = B := by
  funext y x
  ext ⟨k, u⟩ ⟨k', u'⟩
  exact congrFun (congrFun h ((y, k), u)) ((x, k'), u')

theorem passBlkR_inj {A B : D → D → Matrix (U × K) (U × K) ℂ} (h : passBlkR A = passBlkR B) : A = B := by
  funext y x
  ext ⟨u, k⟩ ⟨u', k'⟩
  exact congrFun (congrFun h (u, y, k)) (u', x, k')

theorem blkMat_kron_one_blkL (B : D → D → Matrix K K ℂ) :
    blkMat B ⊗ₖ (1 : Matrix U U ℂ) = passBlkL fun y x => B y x ⊗ₖ (1 : Matrix U U ℂ) := by
  ext ⟨⟨y, k⟩, u⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [blkMat, passBlkL, Matrix.kroneckerMap_apply, Matrix.of_apply]

theorem one_kron_blkMat_blkR (B : D → D → Matrix K K ℂ) :
    (1 : Matrix U U ℂ) ⊗ₖ blkMat B = passBlkR fun y x => (1 : Matrix U U ℂ) ⊗ₖ B y x := by
  ext ⟨u, y, k⟩ ⟨u', x, k'⟩
  simp only [blkMat, passBlkR, Matrix.kroneckerMap_apply, Matrix.of_apply]

theorem blkPass_mul_kron (B : D → D → Matrix (U × K) (K × U) ℂ) (A : Matrix K K ℂ) :
    blkPass B * (((1 : Matrix D D ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix U U ℂ)) =
      blkPass fun a x => B a x * (A ⊗ₖ (1 : Matrix U U ℂ)) := by
  ext ⟨u, a, k⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [blkPass, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem kron_mul_blkPass (B : D → D → Matrix (U × K) (K × U) ℂ) (A : Matrix U U ℂ) :
    (A ⊗ₖ (1 : Matrix (D × K) (D × K) ℂ)) * blkPass B = blkPass fun a x => (A ⊗ₖ (1 : Matrix K K ℂ)) * B a x := by
  ext ⟨u, a, k⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [blkPass, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem blkPass_mul_one_kron (B : D → D → Matrix (U × K) (K × U) ℂ) (A : Matrix U U ℂ) :
    blkPass B * ((1 : Matrix (D × K) (D × K) ℂ) ⊗ₖ A) = blkPass fun a x => B a x * ((1 : Matrix K K ℂ) ⊗ₖ A) := by
  ext ⟨u, a, k⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [blkPass, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem one_kron_mul_blkPass (B : D → D → Matrix (U × K) (K × U) ℂ) (A : Matrix K K ℂ) :
    ((1 : Matrix U U ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ A)) * blkPass B =
      blkPass fun a x => ((1 : Matrix U U ℂ) ⊗ₖ A) * B a x := by
  ext ⟨u, a, k⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [blkPass, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end BlkGeneric

section BlkBalance

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {D K U : Type} [Fintype D] [DecidableEq D]
  [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]

/-- The product over `𝒩` of `D ⊗ K` (acting on `K`) and `U`, on its entries. -/
theorem balanceWith_one_kron_blkL (r : (F.Tup sort → ℂ) → Matrix K K ℂ) (l : (F.Tup sort → ℂ) → Matrix U U ℂ) :
    balanceWith sort (fun η => (1 : Matrix D D ℂ) ⊗ₖ r η) l =
      passBlkL fun y x => if y = x then balanceWith sort r l else 0 := by
  ext ⟨⟨y, k⟩, u⟩ ⟨⟨x, k'⟩, u'⟩
  simp only [balanceWith, passBlkL, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h
    simp only [ite_true, mul_one, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [h, if_false, mul_zero, zero_mul, Matrix.zero_apply, Finset.sum_const_zero]

/-- The product over `𝒩` of `U` and `D ⊗ K` (acting on `K`), on its entries. -/
theorem balanceWith_one_kron_blkR (r : (F.Tup sort → ℂ) → Matrix U U ℂ) (l : (F.Tup sort → ℂ) → Matrix K K ℂ) :
    balanceWith sort r (fun η => (1 : Matrix D D ℂ) ⊗ₖ l η) =
      passBlkR fun y x => if y = x then balanceWith sort r l else 0 := by
  ext ⟨u, y, k⟩ ⟨u', x, k'⟩
  simp only [balanceWith, passBlkR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h
    simp only [ite_true, mul_one, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [h, if_false, mul_zero, zero_mul, Matrix.zero_apply, Finset.sum_const_zero]

end BlkBalance

section BlkReassoc

variable {X₀ H E Mx R C : Type} [Fintype X₀] [DecidableEq X₀] [Fintype H] [DecidableEq H] [Fintype E]
  [DecidableEq E] [Fintype Mx] [DecidableEq Mx] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

theorem sub_id_mul_left {R' C' C'' : Type} [Fintype C'] (X : Matrix R' C' ℂ) (Y : Matrix C' C'' ℂ)
    {C₃ : Type} (e : C₃ → C'') : (X * Y).submatrix id e = X * Y.submatrix id e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

theorem sub_adj_mul_sub2 {R' C' R'' C'' : Type} [Fintype R'] [Fintype R''] (A B : Matrix R' C' ℂ) (e : R'' ≃ R')
    (f : C'' → C') : (A.submatrix e f)ᴴ * B.submatrix e f = (Aᴴ * B).submatrix f f := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem sub_mul_adj_sub2 {R' C' R'' C'' : Type} [Fintype C'] [Fintype C''] (A B : Matrix R' C' ℂ) (e : R'' → R')
    (f : C'' ≃ C') : A.submatrix e f * (B.submatrix e f)ᴴ = (A * Bᴴ).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

theorem sum_submatrix {ι R' C' R'' C'' : Type} [Fintype ι] (A : ι → Matrix R' C' ℂ) (e : R'' → R') (f : C'' → C') :
    ∑ k, (A k).submatrix e f = (∑ k, A k).submatrix e f := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

/-- A map of the first factor beside a contraction, on its input. -/
theorem kron_one_sub_left_gen (B : Matrix X₀ (H × E) ℂ) (L₀ : Matrix H H ℂ) :
    (B ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm *
        (L₀ ⊗ₖ (1 : Matrix (E × Mx) (E × Mx) ℂ)) =
      ((B * (L₀ ⊗ₖ (1 : Matrix E E ℂ))) ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm := by
  ext ⟨x, m⟩ ⟨h', e, m'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul, Prod.mk.injEq, ite_and]

/-- A map of the last factor commutes past a contraction of the first two. -/
theorem one_kron_sub_right_gen (V₀ : Matrix X₀ (H × E) ℂ) (R₀ : Matrix Mx Mx ℂ) :
    (V₀ ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ R₀)) =
      ((1 : Matrix X₀ X₀ ℂ) ⊗ₖ R₀) * (V₀ ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm := by
  ext ⟨x, m⟩ ⟨h', e, m'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem one_kron_mul_kron_one_comm (W : Matrix R C ℂ) (L₀ : Matrix H H ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ W) * (L₀ ⊗ₖ (1 : Matrix C C ℂ)) = (L₀ ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ W) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

theorem kron3_assoc {A B C' A' B' C'' : Type} (X : Matrix A A' ℂ) (Y : Matrix B B' ℂ) (Z : Matrix C' C'' ℂ) :
    (X ⊗ₖ Y) ⊗ₖ Z = (X ⊗ₖ (Y ⊗ₖ Z)).submatrix (Equiv.prodAssoc A B C') (Equiv.prodAssoc A' B' C'') := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, mul_assoc]

theorem kron3_assoc' {A B C' A' B' C'' : Type} (X : Matrix A A' ℂ) (Y : Matrix B B' ℂ) (Z : Matrix C' C'' ℂ) :
    X ⊗ₖ (Y ⊗ₖ Z) = ((X ⊗ₖ Y) ⊗ₖ Z).submatrix (Equiv.prodAssoc A B C').symm (Equiv.prodAssoc A' B' C'').symm := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, mul_assoc]

end BlkReassoc

section BlkBalanceAssoc

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {A B Z : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]

/-- A product over `𝒩` behind a third wire, reassociated. -/
theorem one_kron_balanceWith_assoc (r : (F.Tup sort → ℂ) → Matrix A A ℂ) (l : (F.Tup sort → ℂ) → Matrix B B ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ balanceWith sort r l).submatrix (Equiv.prodAssoc Z A B) (Equiv.prodAssoc Z A B) =
      balanceWith sort (fun η => (1 : Matrix Z Z ℂ) ⊗ₖ r η) l := by
  ext ⟨⟨z, a⟩, b⟩ ⟨⟨z', a'⟩, b'⟩
  simp only [balanceWith, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    Equiv.prodAssoc_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A product over `𝒩` before a third wire, reassociated. -/
theorem balanceWith_kron_one_assoc' (r : (F.Tup sort → ℂ) → Matrix A A ℂ) (l : (F.Tup sort → ℂ) → Matrix B B ℂ) :
    (balanceWith sort r l ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc A B Z).symm (Equiv.prodAssoc A B Z).symm =
      balanceWith sort r (fun η => l η ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  ext ⟨a, b, z⟩ ⟨a', b', z'⟩
  simp only [balanceWith, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    Equiv.prodAssoc_symm_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end BlkBalanceAssoc

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {T : List Bool}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Up" => CodeFamily.Tup (shoreFamily M) sort × strType q T
local notation "Tp" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "lU" => adjLeft (Y := strType q T) (shoreFamily M) sort
local notation "rU" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) T)

variable (M sort pc c) in
/-- **The entries of `R̃_{X,T}`**: `R̃(a, x) = (β_T ⊗ M)(H ⊗ (c(a, x) ⊗ M) ι_T) : H ⊗ (M ⊗ U) → (U ⊗ H) ⊗ M`. -/
def strBlk (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) (a x : Xo) : Matrix ((Up × Gh) × Gm) (Gh × (Gm × Up)) ℂ :=
  (strCon M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Tp Gm).symm *
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T))

variable (M sort pc c) in
/-- The entries of `R̃_{X,T}`, as maps `(H ⊗ M) ⊗ U → U ⊗ (H ⊗ M)`. -/
def strBlkR (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) (a x : Xo) : Matrix (Up × (Gh × Gm)) ((Gh × Gm) × Up) ℂ :=
  (strBlk M sort pc c cT a x).submatrix (Equiv.prodAssoc Up Gh Gm).symm (Equiv.prodAssoc Gh Gm Up)

variable (M sort pc c) in
/-- **The passage `R̃_{X,T} : (X ⊗ H ⊗ M) ⊗ U → U ⊗ (X ⊗ H ⊗ M)`** with the entries `R̃(a, x)`. -/
def strPassT (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) : Matrix (Up × (Xo × (Gh × Gm))) ((Xo × (Gh × Gm)) × Up) ℂ :=
  blkPass (strBlkR M sort pc c cT)

variable (M sort pc c) in
/-- **The passage `R_{X,T} = (U ⊗ i^*) R̃ (i ⊗ U)`** on the range of `i`. -/
def strLiftPass (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) {L : Type} [Fintype L] (i : Matrix (Xo × (Gh × Gm)) L ℂ) :
    Matrix (Up × L) (L × Up) ℂ :=
  ((1 : Matrix Up Up ℂ) ⊗ₖ iᴴ) * strPassT M sort pc c cT * (i ⊗ₖ (1 : Matrix Up Up ℂ))

/-- **The entries of `R̃` are left linear**. -/
theorem strBlk_left (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) (a x : Xo) (η : Gs → ℂ) :
    strBlk M sort pc c cT a x * (lH η ⊗ₖ (1 : Matrix (Gm × Up) (Gm × Up) ℂ)) =
      ((lU η ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strBlk M sort pc c cT a x := by
  rw [strBlk, Matrix.mul_assoc, one_kron_mul_kron_one_comm, ← Matrix.mul_assoc, kron_one_sub_left_gen,
    strCon_left T η, show ((lU η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * strCon M sort pc c T) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      ((lU η ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (strCon M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    sub_id_mul_left, Matrix.mul_assoc]

/-- **The entries of `R̃` are right linear**. -/
theorem strBlk_right (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) (a x : Xo) (η : Gs → ℂ) :
    strBlk M sort pc c cT a x * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ rU η)) =
      ((1 : Matrix (Up × Gh) (Up × Gh) ℂ) ⊗ₖ rM η) * strBlk M sort pc c cT a x := by
  have hW : (passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T * ((1 : Matrix Gm Gm ℂ) ⊗ₖ rU η) =
      ((1 : Matrix Tp Tp ℂ) ⊗ₖ rM η) * ((passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T) := by
    rw [Matrix.mul_assoc, strIns_right T η, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [strBlk, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hW,
    show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Tp Tp ℂ) ⊗ₖ rM η) *
        ((passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T))) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Tp Tp ℂ) ⊗ₖ rM η)) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, one_kron_sub_right_gen, Matrix.mul_assoc]

theorem kron_one_one_reindex {A₁ A₂ A₃ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃] (A : Matrix A₁ A₁ ℂ) :
    (A ⊗ₖ (1 : Matrix A₂ A₂ ℂ)) ⊗ₖ (1 : Matrix A₃ A₃ ℂ) =
      (A ⊗ₖ (1 : Matrix (A₂ × A₃) (A₂ × A₃) ℂ)).submatrix (Equiv.prodAssoc A₁ A₂ A₃) (Equiv.prodAssoc A₁ A₂ A₃) := by
  rw [kron3_assoc, Matrix.one_kronecker_one]

theorem one_one_kron_reindex {A₁ A₂ A₃ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃] (A : Matrix A₃ A₃ ℂ) :
    (1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ⊗ₖ A =
      ((1 : Matrix A₁ A₁ ℂ) ⊗ₖ ((1 : Matrix A₂ A₂ ℂ) ⊗ₖ A)).submatrix (Equiv.prodAssoc A₁ A₂ A₃)
        (Equiv.prodAssoc A₁ A₂ A₃) := by
  rw [← kron3_assoc, Matrix.one_kronecker_one]

/-- **`R̃` is left linear**: `R̃ (l(η) ⊗ U) = (l(η) ⊗ Y) R̃`. -/
theorem strPassT_left (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) (η : Gs → ℂ) :
    strPassT M sort pc c cT * (lactY (M := M) (Xo := Xo) η ⊗ₖ (1 : Matrix Up Up ℂ)) =
      (lU η ⊗ₖ (1 : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ)) * strPassT M sort pc c cT := by
  rw [strPassT, lactY, blkPass_mul_kron, kron_mul_blkPass]
  congr 1
  funext a x
  show strBlkR M sort pc c cT a x * _ = _
  rw [strBlkR, kron_one_one_reindex, Matrix.submatrix_mul_equiv, strBlk_left,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Up Gh Gm).symm, kron_assoc_sub, Matrix.one_kronecker_one]

/-- **`R̃` is right linear**: `R̃ (Y ⊗ r(η)) = (U ⊗ r(η)) R̃`. -/
theorem strPassT_right (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) (η : Gs → ℂ) :
    strPassT M sort pc c cT * ((1 : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ) ⊗ₖ rU η) =
      ((1 : Matrix Up Up ℂ) ⊗ₖ ractY (M := M) (Xo := Xo) η) * strPassT M sort pc c cT := by
  rw [strPassT, ractY, blkPass_mul_one_kron, one_kron_mul_blkPass]
  congr 1
  funext a x
  show strBlkR M sort pc c cT a x * _ = _
  rw [strBlkR, one_one_kron_reindex, Matrix.submatrix_mul_equiv, strBlk_right, one_one_kron_reindex,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Up Gh Gm).symm, Matrix.submatrix_submatrix,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- **`R̃^* R̃` on its entries.** -/
theorem strPassT_adj_mul (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) :
    (strPassT M sort pc c cT)ᴴ * strPassT M sort pc c cT = passBlkL fun y x =>
      (∑ a, (strBlk M sort pc c cT a y)ᴴ * strBlk M sort pc c cT a x).submatrix (Equiv.prodAssoc Gh Gm Up)
        (Equiv.prodAssoc Gh Gm Up) := by
  rw [strPassT, blkPass_adj_mul]
  congr 1
  funext y x
  simp only [strBlkR, sub_adj_mul_sub2, sum_submatrix]

/-- **`R̃ R̃^*` on its entries.** -/
theorem strPassT_mul_adj (cT : Matrix (Tp × Xo) (Xo × Tp) ℂ) :
    strPassT M sort pc c cT * (strPassT M sort pc c cT)ᴴ = passBlkR fun a b =>
      (∑ x, strBlk M sort pc c cT a x * (strBlk M sort pc c cT b x)ᴴ).submatrix (Equiv.prodAssoc Up Gh Gm).symm
        (Equiv.prodAssoc Up Gh Gm).symm := by
  rw [strPassT, blkPass_mul_adj]
  congr 1
  funext a b
  simp only [strBlkR, sub_mul_adj_sub2, sum_submatrix]

end Shores

end SymPlGH.Paper.Section15Steps
