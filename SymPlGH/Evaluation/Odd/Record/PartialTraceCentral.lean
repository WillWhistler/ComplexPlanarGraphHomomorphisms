module

public import SymPlGH.Even.Record.ResolvedRight
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# Partial traces of bimodule maps are multiplications by central elements (Lemmas 13.19 and 15.17)

Lemma 13.19 (the right action of the reference on the opening through the inverse passage),
Lemma 15.17 (the supports of the head pieces in the frame).

Let `K` be an associative algebra with coordinates `G` and product `m`, `Y` a letter, and `c : Y ⊗ K → K ⊗ Y` a
passage. For `Π` on the opening `K ⊗ Y` put `X_L = Tr_Y Π` (`ptrOpen`), and for `Π'` on `Y ⊗ K` put
`X_R = Tr_Y Π'` (`ptrCarried`).

* If `Π` commutes with every `Σ_s A_s ⊗ N_(s,a)` and the blocks `N` have a two-sided inverse `N'` in both
  orders, then `X_L` commutes with every `A_d` (`ptrOpen_comm_of_blocks`); likewise on the right
  (`ptrCarried_comm_of_blocks`).
* The right action of the point `a` through the inverse passage `cᴴ` is `Σ_s R_s ⊗ N_(s,a)` with
  `N_(s,a)(y', y) = cᴴ((s, y'), (y, a))` (`rightActM_single_eq`). Its two inverse relations are unitarity
  `cᴴ c = 1` and unitarity of the passage with the two frame coordinates exchanged (`frameSwap`). So a map
  commuting with the right action through `cᴴ` has a left partial trace commuting with every right
  multiplication (`ptrOpen_comm_rightMulM`).
* For a passage natural for the product, the left multiplications pass as `Σ_x' B_(x',x) ⊗ L_x'`
  (`passage_leftMulM_single`). So for `Π` commuting with the left multiplications, `X_R` of `c Π cᴴ` commutes with
  every left multiplication (`ptrCarried_conj_comm_leftMulM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section PartialTrace

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **The partial trace over the letter on the right**, on the opening `K ⊗ Y` (the `ptrR` of the four-reader
traces). -/
def ptrOpen (M : Matrix (G × Y) (G × Y) ℂ) : Matrix G G ℂ :=
  Matrix.of fun a b => ∑ y, M (a, y) (b, y)

/-- **The partial trace over the letter on the left**, on the carried side `Y ⊗ K` (the `ptrL` of the four-reader
traces). -/
def ptrCarried (M : Matrix (Y × G) (Y × G) ℂ) : Matrix G G ℂ :=
  Matrix.of fun a b => ∑ y, M (y, a) (y, b)

/-- **A passage with its two frame coordinates exchanged.** -/
def frameSwap (c : Matrix (Y × G) (G × Y) ℂ) : Matrix (Y × G) (G × Y) ℂ :=
  Matrix.of fun p q => c (p.1, q.1) (p.2, q.2)

/-- The trace of `(A ⊗ 1) M` is the trace of `A` times the open partial trace of `M`. -/
theorem trace_kron_one_mul_eq_ptrOpen (A : Matrix G G ℂ) (M : Matrix (G × Y) (G × Y) ℂ) :
    ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * M).trace = (A * ptrOpen M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ptrOpen, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The trace of `M (1 ⊗ A)` is the trace of the carried partial trace of `M` times `A`. -/
theorem trace_mul_one_kron_eq_ptrCarried (A : Matrix G G ℂ) (M : Matrix (Y × G) (Y × G) ℂ) :
    (M * ((1 : Matrix Y Y ℂ) ⊗ₖ A)).trace = (ptrCarried M * A).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.one_apply, ptrCarried,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

/-- The open partial trace commutes with finite sums. -/
theorem ptrOpen_sum {ι : Type} [Fintype ι] (f : ι → Matrix (G × Y) (G × Y) ℂ) :
    ptrOpen (∑ i, f i) = ∑ i, ptrOpen (f i) := by
  ext a b
  simp only [ptrOpen, of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The carried partial trace commutes with finite sums. -/
theorem ptrCarried_sum {ι : Type} [Fintype ι] (f : ι → Matrix (Y × G) (Y × G) ℂ) :
    ptrCarried (∑ i, f i) = ∑ i, ptrCarried (f i) := by
  ext a b
  simp only [ptrCarried, of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The open partial trace of `(A ⊗ 1) M` is `A` times that of `M`. -/
theorem ptrOpen_kron_one_mul (A : Matrix G G ℂ) (M : Matrix (G × Y) (G × Y) ℂ) :
    ptrOpen ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * M) = A * ptrOpen M := by
  ext a b
  simp only [ptrOpen, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_comm

/-- The open partial trace of `M (A ⊗ 1)` is that of `M` times `A`. -/
theorem ptrOpen_mul_kron_one (M : Matrix (G × Y) (G × Y) ℂ) (A : Matrix G G ℂ) :
    ptrOpen (M * (A ⊗ₖ (1 : Matrix Y Y ℂ))) = ptrOpen M * A := by
  ext a b
  simp only [ptrOpen, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_comm

/-- Moving `1 ⊗ B` on the traced factor from the left of `M` to its right does not change the open
    partial trace. -/
theorem ptrOpen_one_kron_mul (B : Matrix Y Y ℂ) (M : Matrix (G × Y) (G × Y) ℂ) :
    ptrOpen (((1 : Matrix G G ℂ) ⊗ₖ B) * M) = ptrOpen (M * ((1 : Matrix G G ℂ) ⊗ₖ B)) := by
  ext a b
  simp [ptrOpen, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The carried partial trace of `(1 ⊗ A) M` is `A` times that of `M`. -/
theorem ptrCarried_one_kron_mul (A : Matrix G G ℂ) (M : Matrix (Y × G) (Y × G) ℂ) :
    ptrCarried (((1 : Matrix Y Y ℂ) ⊗ₖ A) * M) = A * ptrCarried M := by
  ext a b
  simp [ptrCarried, Matrix.mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The carried partial trace of `M (1 ⊗ A)` is that of `M` times `A`. -/
theorem ptrCarried_mul_one_kron (M : Matrix (Y × G) (Y × G) ℂ) (A : Matrix G G ℂ) :
    ptrCarried (M * ((1 : Matrix Y Y ℂ) ⊗ₖ A)) = ptrCarried M * A := by
  ext a b
  simp [ptrCarried, Matrix.mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Moving `B ⊗ 1` on the traced factor from the left of `M` to its right does not change the
    carried partial trace. -/
theorem ptrCarried_kron_one_mul (B : Matrix Y Y ℂ) (M : Matrix (Y × G) (Y × G) ℂ) :
    ptrCarried ((B ⊗ₖ (1 : Matrix G G ℂ)) * M) = ptrCarried (M * (B ⊗ₖ (1 : Matrix G G ℂ))) := by
  ext a b
  simp [ptrCarried, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The Kronecker product distributes over finite sums on the right. -/
theorem kronecker_fsum_right {ι : Type} [Fintype ι] {n p : Type} (A : Matrix G G ℂ) (B : ι → Matrix n p ℂ) :
    A ⊗ₖ (∑ i, B i) = ∑ i, A ⊗ₖ B i := by
  ext x z
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The Kronecker product distributes over finite sums on the left. -/
theorem kronecker_fsum_left {ι : Type} [Fintype ι] {n p : Type} (B : ι → Matrix n p ℂ) (A : Matrix G G ℂ) :
    (∑ i, B i) ⊗ₖ A = ∑ i, B i ⊗ₖ A := by
  ext x z
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **The left partial trace of a map commuting with block operators** `Σ_s A_s ⊗ N_(s,a)` commutes with every
`A_d`, when the blocks `N` have an inverse `N'` in both orders Lemma 13.19. -/
theorem ptrOpen_comm_of_blocks {S T : Type} [Fintype S] [DecidableEq S] [Fintype T]
    (P : Matrix (G × Y) (G × Y) ℂ) (A : S → Matrix G G ℂ) (N N' : S → T → Matrix Y Y ℂ)
    (hc : ∀ a, P * (∑ s, A s ⊗ₖ N s a) = (∑ s, A s ⊗ₖ N s a) * P)
    (h1 : ∀ s d, ∑ a, N s a * N' d a = if s = d then 1 else 0)
    (h2 : ∀ s d, ∑ a, N' d a * N s a = if s = d then 1 else 0) (d : S) :
    ptrOpen P * A d = A d * ptrOpen P := by
  have k1 : ∑ a, (∑ s, A s ⊗ₖ N s a) * ((1 : Matrix G G ℂ) ⊗ₖ N' d a) = A d ⊗ₖ (1 : Matrix Y Y ℂ) := by
    calc ∑ a, (∑ s, A s ⊗ₖ N s a) * ((1 : Matrix G G ℂ) ⊗ₖ N' d a)
        = ∑ s, A s ⊗ₖ (∑ a, N s a * N' d a) := by
          simp only [Finset.sum_mul, ← mul_kronecker_mul, Matrix.mul_one, kronecker_fsum_right]
          exact Finset.sum_comm
      _ = A d ⊗ₖ (1 : Matrix Y Y ℂ) := by
          simp only [h1]
          rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp)]
          simp
  have k2 : ∑ a, ((1 : Matrix G G ℂ) ⊗ₖ N' d a) * (∑ s, A s ⊗ₖ N s a) = A d ⊗ₖ (1 : Matrix Y Y ℂ) := by
    calc ∑ a, ((1 : Matrix G G ℂ) ⊗ₖ N' d a) * (∑ s, A s ⊗ₖ N s a)
        = ∑ s, A s ⊗ₖ (∑ a, N' d a * N s a) := by
          simp only [Finset.mul_sum, ← mul_kronecker_mul, Matrix.one_mul, kronecker_fsum_right]
          exact Finset.sum_comm
      _ = A d ⊗ₖ (1 : Matrix Y Y ℂ) := by
          simp only [h2]
          rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp)]
          simp
  calc ptrOpen P * A d = ptrOpen (P * (A d ⊗ₖ (1 : Matrix Y Y ℂ))) := (ptrOpen_mul_kron_one P (A d)).symm
    _ = ∑ a, ptrOpen (P * (∑ s, A s ⊗ₖ N s a) * ((1 : Matrix G G ℂ) ⊗ₖ N' d a)) := by
        rw [← k1, Matrix.mul_sum, ptrOpen_sum]
        simp only [Matrix.mul_assoc]
    _ = ∑ a, ptrOpen (((1 : Matrix G G ℂ) ⊗ₖ N' d a) * (∑ s, A s ⊗ₖ N s a) * P) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc a, Matrix.mul_assoc ((1 : Matrix G G ℂ) ⊗ₖ N' d a), ptrOpen_one_kron_mul]
    _ = ptrOpen ((A d ⊗ₖ (1 : Matrix Y Y ℂ)) * P) := by
        rw [← k2, Matrix.sum_mul, ptrOpen_sum]
    _ = A d * ptrOpen P := ptrOpen_kron_one_mul (A d) P

/-- **The right partial trace of a map commuting with block operators** `Σ_a N_(b,a) ⊗ A_a` commutes with every
`A_d`, when the blocks `N` have an inverse `N'` in both orders Lemma 13.19. -/
theorem ptrCarried_comm_of_blocks {S T : Type} [Fintype S] [DecidableEq S] [Fintype T]
    (P : Matrix (Y × G) (Y × G) ℂ) (A : S → Matrix G G ℂ) (N : T → S → Matrix Y Y ℂ) (N' : S → T → Matrix Y Y ℂ)
    (hc : ∀ b, P * (∑ a, N b a ⊗ₖ A a) = (∑ a, N b a ⊗ₖ A a) * P)
    (h1 : ∀ a d, ∑ b, N b a * N' d b = if a = d then 1 else 0)
    (h2 : ∀ a d, ∑ b, N' d b * N b a = if a = d then 1 else 0) (d : S) :
    ptrCarried P * A d = A d * ptrCarried P := by
  have k1 : ∑ b, (∑ a, N b a ⊗ₖ A a) * (N' d b ⊗ₖ (1 : Matrix G G ℂ)) = (1 : Matrix Y Y ℂ) ⊗ₖ A d := by
    calc ∑ b, (∑ a, N b a ⊗ₖ A a) * (N' d b ⊗ₖ (1 : Matrix G G ℂ))
        = ∑ a, (∑ b, N b a * N' d b) ⊗ₖ A a := by
          simp only [Finset.sum_mul, ← mul_kronecker_mul, Matrix.mul_one, kronecker_fsum_left]
          exact Finset.sum_comm
      _ = (1 : Matrix Y Y ℂ) ⊗ₖ A d := by
          simp only [h1]
          rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp)]
          simp
  have k2 : ∑ b, (N' d b ⊗ₖ (1 : Matrix G G ℂ)) * (∑ a, N b a ⊗ₖ A a) = (1 : Matrix Y Y ℂ) ⊗ₖ A d := by
    calc ∑ b, (N' d b ⊗ₖ (1 : Matrix G G ℂ)) * (∑ a, N b a ⊗ₖ A a)
        = ∑ a, (∑ b, N' d b * N b a) ⊗ₖ A a := by
          simp only [Finset.mul_sum, ← mul_kronecker_mul, Matrix.one_mul, kronecker_fsum_left]
          exact Finset.sum_comm
      _ = (1 : Matrix Y Y ℂ) ⊗ₖ A d := by
          simp only [h2]
          rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp)]
          simp
  calc ptrCarried P * A d = ptrCarried (P * ((1 : Matrix Y Y ℂ) ⊗ₖ A d)) := (ptrCarried_mul_one_kron P (A d)).symm
    _ = ∑ b, ptrCarried (P * (∑ a, N b a ⊗ₖ A a) * (N' d b ⊗ₖ (1 : Matrix G G ℂ))) := by
        rw [← k1, Matrix.mul_sum, ptrCarried_sum]
        simp only [Matrix.mul_assoc]
    _ = ∑ b, ptrCarried ((N' d b ⊗ₖ (1 : Matrix G G ℂ)) * (∑ a, N b a ⊗ₖ A a) * P) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hc b, Matrix.mul_assoc (N' d b ⊗ₖ (1 : Matrix G G ℂ)), ptrCarried_kron_one_mul]
    _ = ptrCarried (((1 : Matrix Y Y ℂ) ⊗ₖ A d) * P) := by
        rw [← k2, Matrix.sum_mul, ptrCarried_sum]
    _ = A d * ptrCarried P := ptrCarried_one_kron_mul (A d) P

end PartialTrace

section Frame

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **Left and right multiplications of an associative product commute.** -/
theorem commute_leftMulM_rightMulM (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (w v : G → ℂ) :
    leftMulM m w * rightMulM m v = rightMulM m v * leftMulM m w := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, rightMulM, Matrix.of_apply]
  calc ∑ j, (∑ a, m k' (a, j) * w a) * (∑ s, m j (k, s) * v s)
      = ∑ a, ∑ s, w a * v s * ∑ j, m k' (a, j) * m j (k, s) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun q => (q.2.2, q.2.1, q.1), fun q => (q.2.2, q.2.1, q.1), fun _ => rfl,
          fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ a, ∑ s, w a * v s * ∑ j, m k' (j, s) * m j (a, k) := by simp only [hm]
    _ = ∑ j, (∑ s, m k' (j, s) * v s) * (∑ a, m j (a, k) * w a) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun q => (q.2.2, q.1, q.2.1), fun q => (q.2.1, q.2.2, q.1), fun _ => rfl,
          fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- Right multiplication is linear in the multiplier: `R(w) = Σ_d w_d R(e_d)`. -/
theorem rightMulM_eq_sum_basis (m : Matrix G (G × G) ℂ) (w : G → ℂ) :
    rightMulM m w = ∑ d, w d • rightMulM m (Pi.single d 1) := by
  ext k' k
  simp only [rightMulM, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Left multiplication is linear in the multiplier: `L(w) = Σ_d w_d L(e_d)`. -/
theorem leftMulM_eq_sum_basis (m : Matrix G (G × G) ℂ) (w : G → ℂ) :
    leftMulM m w = ∑ d, w d • leftMulM m (Pi.single d 1) := by
  ext k' k
  simp only [leftMulM, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A matrix commuting with `f` at every basis vector commutes with `f` at every vector, when `f` is
linear in the vector. -/
theorem comm_of_comm_single {X : Matrix G G ℂ} (f : (G → ℂ) → Matrix G G ℂ)
    (hf : ∀ w, f w = ∑ d, w d • f (Pi.single d 1)) (h : ∀ d, X * f (Pi.single d 1) = f (Pi.single d 1) * X)
    (w : G → ℂ) : X * f w = f w * X := by
  rw [hf w, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mul_smul, Matrix.smul_mul, h d]

/-- **The right action of a point through the inverse passage** is `Σ_s R_s ⊗ N_(s,a)` with
`N_(s,a)(y', y) = c'((s, y'), (y, a))`. -/
theorem rightActM_single_eq (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) (a : G) :
    rightActM m c' (Pi.single a 1) =
      ∑ s, rightMulM m (Pi.single s 1) ⊗ₖ Matrix.of fun y' y => c' (s, y') (y, a) := by
  ext p q
  simp only [rightActM, rightMulM, of_apply, Matrix.sum_apply, kroneckerMap_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A map commuting with the right action through `c'` commutes with the right action of every point. -/
theorem comm_rightActM_single (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (M : Matrix (G × Y) (G × Y) ℂ)
    (h : M * rightActThrough m c' = rightActThrough m c' * (M ⊗ₖ (1 : Matrix G G ℂ))) (a : G) :
    M * rightActM m c' (Pi.single a 1) = rightActM m c' (Pi.single a 1) * M := by
  have e : ∀ p q, rightActThrough m c' p (q, a) = rightActM m c' (Pi.single a 1) p q := fun p q => by
    simp only [rightActThrough, rightActM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have key : ∀ p q, (rightActThrough m c' * (M ⊗ₖ (1 : Matrix G G ℂ))) p (q, a) =
      ∑ x, rightActThrough m c' p (x, a) * M x q := fun p q => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single a]
    · simp [kroneckerMap_apply]
    · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, hb]
    · simp
  ext p q
  have hpq := congrFun (congrFun h p) (q, a)
  rw [key, Matrix.mul_apply] at hpq
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [← e]
  exact hpq

/-- **The first inverse relation of the passage blocks** (`cᴴ c = 1`). -/
theorem blocks_inv_left (c : Matrix (Y × G) (G × Y) ℂ) (hu : cᴴ * c = 1) (s d : G) :
    ∑ a, (Matrix.of fun y' y => cᴴ (s, y') (y, a)) * (Matrix.of fun y y'' => c (y, a) (d, y'')) =
      if s = d then 1 else 0 := by
  ext y' y''
  have e := congrFun (congrFun hu (s, y')) (d, y'')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, of_apply]
  rw [Finset.sum_comm, e]
  by_cases h : s = d <;> simp [h, Matrix.one_apply]

/-- **The second inverse relation of the passage blocks** (unitarity of the passage with the frame coordinates
exchanged): `Σ_a N'_(d,a) N_(s,a) = δ_(s,d)`. -/
theorem blocks_inv_right (c : Matrix (Y × G) (G × Y) ℂ) (hsw : frameSwap c * (frameSwap c)ᴴ = 1) (s d : G) :
    ∑ a, (Matrix.of fun y y'' => c (y, a) (d, y'')) * (Matrix.of fun y' y => cᴴ (s, y') (y, a)) =
      if s = d then 1 else 0 := by
  ext y y''
  have e := congrFun (congrFun hsw (y, d)) (y'', s)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, frameSwap, of_apply,
    conjTranspose_apply] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, of_apply, conjTranspose_apply]
  rw [e]
  by_cases h : s = d
  · subst h; by_cases h' : y = y'' <;> simp [h', Matrix.one_apply]
  · simp [h, Ne.symm h]

/-- **The left partial trace of a map commuting with the right action through `cᴴ` commutes with every right
multiplication**, for `c` unitary with unitary frame swap (Lemma 13.19; the two orthogonality relations). -/
theorem ptrOpen_comm_rightMulM (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) (hu : cᴴ * c = 1)
    (hsw : frameSwap c * (frameSwap c)ᴴ = 1) (P : Matrix (G × Y) (G × Y) ℂ)
    (hP : ∀ a, P * rightActM m cᴴ (Pi.single a 1) = rightActM m cᴴ (Pi.single a 1) * P) (w : G → ℂ) :
    ptrOpen P * rightMulM m w = rightMulM m w * ptrOpen P := by
  refine comm_of_comm_single (rightMulM m) (rightMulM_eq_sum_basis m) (fun d => ?_) w
  refine ptrOpen_comm_of_blocks P (fun s => rightMulM m (Pi.single s 1))
    (fun s a => Matrix.of fun y' y => cᴴ (s, y') (y, a))
    (fun d a => Matrix.of fun y y'' => c (y, a) (d, y'')) (fun a => ?_) (blocks_inv_left c hu)
    (blocks_inv_right c hsw) d
  rw [← rightActM_single_eq]
  exact hP a

/-- **A passage natural for the product passes the left multiplications**:
`c (L_x ⊗ 1) = (Σ_x' B_(x',x) ⊗ L_x') c` with `B_(x',x)(y', y) = c((y', x'), (x, y))`. -/
theorem passage_leftMulM_single (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (hnat : SymPlGH.CopyPartition.MatrixPassNatural (SymPlGH.CopyPartition.successiveCablePassage c c) c m)
    (x : G) :
    c * (leftMulM m (Pi.single x 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (∑ x', (Matrix.of fun y' y => c (y', x') (x, y)) ⊗ₖ leftMulM m (Pi.single x' 1)) * c := by
  ext ⟨y', v⟩ ⟨b, y⟩
  have e := congrFun (congrFun hnat (y', v)) ((x, b), y)
  have L : (c * (leftMulM m (Pi.single x 1) ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) (b, y) =
      (c * (m ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) ((x, b), y) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, leftMulM, of_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [L, e]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, leftMulM, of_apply,
    Pi.single_apply, Matrix.sum_apply, SymPlGH.CopyPartition.successiveCablePassage,
    SymPlGH.CopyPartition.passageBlock]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q => (q.2.2, q.2.1, q.1), fun q => (q.2.2, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩
    _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- The frame swap of a passage is unitary on both sides once it is on one. -/
theorem frameSwap_conjTranspose_mul (c : Matrix (Y × G) (G × Y) ℂ) (hsw : frameSwap c * (frameSwap c)ᴴ = 1) :
    (frameSwap c)ᴴ * frameSwap c = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm Y G)).1 hsw

/-- **The left multiplications pass a conjugated map**: if `Π` commutes with every `L_x ⊗ 1` and `c` is unitary
and natural for the product, `c Π cᴴ` commutes with `Σ_a B_(a,x) ⊗ L_a`. -/
theorem conj_comm_passedLeft (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) (hu : cᴴ * c = 1)
    (hu' : c * cᴴ = 1)
    (hnat : SymPlGH.CopyPartition.MatrixPassNatural (SymPlGH.CopyPartition.successiveCablePassage c c) c m)
    (P : Matrix (G × Y) (G × Y) ℂ)
    (hP : ∀ x, (leftMulM m (Pi.single x 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * P = P * (leftMulM m (Pi.single x 1) ⊗ₖ
      (1 : Matrix Y Y ℂ))) (b : G) :
    c * P * cᴴ * (∑ a, (Matrix.of fun y' y => c (y', a) (b, y)) ⊗ₖ leftMulM m (Pi.single a 1)) =
      (∑ a, (Matrix.of fun y' y => c (y', a) (b, y)) ⊗ₖ leftMulM m (Pi.single a 1)) * (c * P * cᴴ) := by
  set U := ∑ a, (Matrix.of fun y' y => c (y', a) (b, y)) ⊗ₖ leftMulM m (Pi.single a 1)
  set L := leftMulM m (Pi.single b 1) ⊗ₖ (1 : Matrix Y Y ℂ)
  have hU : U = c * L * cᴴ := by
    rw [passage_leftMulM_single m c hnat b, Matrix.mul_assoc, hu', Matrix.mul_one]
  rw [hU]
  calc c * P * cᴴ * (c * L * cᴴ) = c * (P * L) * cᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cᴴ c, hu, Matrix.one_mul]
    _ = c * (L * P) * cᴴ := by rw [hP b]
    _ = c * L * cᴴ * (c * P * cᴴ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cᴴ c, hu, Matrix.one_mul]

/-- **The right partial trace of a conjugated left linear map commutes with every left multiplication**, for a
unitary passage natural for the product whose frame swap is unitary (Lemma 13.19; the two orthogonality relations). -/
theorem ptrCarried_conj_comm_leftMulM (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) (hu : cᴴ * c = 1)
    (hu' : c * cᴴ = 1) (hsw : frameSwap c * (frameSwap c)ᴴ = 1)
    (hnat : SymPlGH.CopyPartition.MatrixPassNatural (SymPlGH.CopyPartition.successiveCablePassage c c) c m)
    (P : Matrix (G × Y) (G × Y) ℂ)
    (hP : ∀ x, (leftMulM m (Pi.single x 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * P = P * (leftMulM m (Pi.single x 1) ⊗ₖ
      (1 : Matrix Y Y ℂ))) (w : G → ℂ) :
    ptrCarried (c * P * cᴴ) * leftMulM m w = leftMulM m w * ptrCarried (c * P * cᴴ) := by
  have hsw' := frameSwap_conjTranspose_mul c hsw
  refine comm_of_comm_single (leftMulM m) (leftMulM_eq_sum_basis m) (fun d => ?_) w
  refine ptrCarried_comm_of_blocks (c * P * cᴴ) (fun a => leftMulM m (Pi.single a 1))
    (fun b a => Matrix.of fun y' y => c (y', a) (b, y)) (fun d b => Matrix.of fun y y'' => cᴴ (b, y) (y'', d))
    (conj_comm_passedLeft m c hu hu' hnat P hP) (fun a d => ?_) (fun a d => ?_) d
  · ext y' y''
    have e := congrFun (congrFun hu' (y', a)) (y'', d)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at e
    simp only [Matrix.sum_apply, Matrix.mul_apply, of_apply]
    rw [e]
    by_cases h : a = d
    · subst h; by_cases h' : y' = y'' <;> simp [h', Matrix.one_apply]
    · simp [h]
  · ext y y''
    have e := congrFun (congrFun hsw' (d, y)) (a, y'')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, frameSwap, of_apply,
      conjTranspose_apply] at e
    simp only [Matrix.sum_apply, Matrix.mul_apply, of_apply, conjTranspose_apply]
    rw [Finset.sum_comm, e]
    by_cases h : a = d
    · subst h; by_cases h' : y = y'' <;> simp [h', Matrix.one_apply]
    · simp [h, Ne.symm h]

end Frame

end SymPlGH.Evaluation.Odd.Record
