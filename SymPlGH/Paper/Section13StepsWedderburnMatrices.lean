module

public import SymPlGH.Paper.Section13StepsWedderburn
public import SymPlGH.Paper.Section13StepsWedderburnExchange

/-!
# The algebra of numberings as a direct sum of full matrix algebras (Section 13.7, Lemma 13.29(a))

For simple summands given by matrix units (`Wedderburn`), the map that sends a family of matrices
`M_b` of sizes `s_b` to `∑_b ∑_{i,j} (M_b)_{ij} e_b(i, j)` is a linear isomorphism from the product of
the full matrix algebras onto `N` that carries the product to the product of `N` and the identity to
the unit (`Wedderburn.algEquiv`). With `exists_wedderburn` this says that the algebra of numberings of
one label wire (`codeAlg_directSum`) and of a family (`famAlg_directSum`, Lemma 13.29(a)) are direct
sums of full matrix algebras with the unit `1_N`.

The maps `γ^{(i)}_j`, extended linearly to the functions on the labels, are homomorphisms of the
algebra of the functions on the labels into `N` (`NumWires.gamma_mul`, `NumWires.gamma_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.StepsWedderburn

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsWedderburnExchange
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)

/-- **The algebra of numberings** as a subspace of the coordinates: the range of `O`. -/
def numSub : Submodule ℂ (K → ℂ) where
  carrier := {x | A.InNum x}
  zero_mem' := by simp [NumAlg.InNum]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, NumAlg.InNum, Matrix.mulVec_add] at hx hy ⊢
    rw [hx, hy]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, NumAlg.InNum, Matrix.mulVec_smul] at hx ⊢
    rw [hx]

theorem numMul_smul_right' (x y : K → ℂ) (c : ℂ) : A.mul x (c • y) = c • A.mul x y := by
  rw [← lmulVec, ← lmulVec, Matrix.mulVec_smul]

theorem mul_sum_smul_right {ι : Type} [Fintype ι] (x : K → ℂ) (c : ι → ℂ) (f : ι → K → ℂ) :
    A.mul x (∑ i, c i • f i) = ∑ i, c i • A.mul x (f i) := by
  simp only [← lmulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]

end SymPlGH.Paper.StepsWedderburn

namespace SymPlGH.Paper.StepsSingleParts.Wedderburn

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsWedderburnExchange SymPlGH.Paper.StepsWedderburn
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K} (W : Wedderburn A)

/-- The element `∑_{i,j} N_{ij} e_b(i, j)` of the summand `b`. -/
def summandElem (b : W.B) (N : Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) : K → ℂ :=
  ∑ i, ∑ j, N i j • W.e b i j

/-- The element `∑_b ∑_{i,j} (M_b)_{ij} e_b(i, j)` of `N`. -/
def toN (M : ∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) : K → ℂ := ∑ b, W.summandElem b (M b)

theorem mul_blk_sum (x : K → ℂ) (b : W.B) (N : Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) :
    A.mul x (W.summandElem b N) = ∑ i, ∑ j, N i j • A.mul x (W.e b i j) := by
  simp only [summandElem, ← lmulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]

theorem blk_mul_sum (b : W.B) (N : Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) (y : K → ℂ) :
    A.mul (W.summandElem b N) y = ∑ i, ∑ j, N i j • A.mul (W.e b i j) y := by
  simp only [summandElem, ← rmulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- A unit `e_b(i, j)` times an element of the summand `b`. -/
theorem e_mul_blk (b : W.B) (i j : Fin (W.size b)) (N : Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) :
    A.mul (W.e b i j) (W.summandElem b N) = ∑ l, N j l • W.e b i l := by
  rw [mul_blk_sum, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun l _ => by rw [W.mul_same]
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by rw [W.mul_idx b i j k l (Ne.symm hk), smul_zero]
  · simp

theorem e_mul_blk_ne {b b' : W.B} (h : b ≠ b') (i j : Fin (W.size b))
    (N : Matrix (Fin (W.size b')) (Fin (W.size b')) ℂ) : A.mul (W.e b i j) (W.summandElem b' N) = 0 := by
  rw [mul_blk_sum]
  exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
    rw [W.mul_blk b b' i j k l h, smul_zero]

theorem blk_mul_blk (b : W.B) (N N' : Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) :
    A.mul (W.summandElem b N) (W.summandElem b N') = W.summandElem b (N * N') := by
  rw [blk_mul_sum]
  simp_rw [e_mul_blk]
  conv_rhs => unfold summandElem
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem blk_mul_blk_ne {b b' : W.B} (h : b ≠ b') (N : Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ)
    (N' : Matrix (Fin (W.size b')) (Fin (W.size b')) ℂ) : A.mul (W.summandElem b N) (W.summandElem b' N') = 0 := by
  rw [blk_mul_sum]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [e_mul_blk_ne W h, smul_zero]

theorem toN_mul (M M' : ∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) :
    A.mul (W.toN M) (W.toN M') = W.toN (M * M') := by
  unfold toN
  rw [show (∑ b, W.summandElem b (M b)) = ∑ b, (1 : ℂ) • W.summandElem b (M b) by simp, mul_sum_smul_left]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [one_smul, show (∑ b', W.summandElem b' (M' b')) = ∑ b', (1 : ℂ) • W.summandElem b' (M' b') by simp,
    mul_sum_smul_right, Finset.sum_eq_single b]
  · rw [one_smul, blk_mul_blk, Pi.mul_apply]
  · intro b' _ hb; rw [blk_mul_blk_ne W (Ne.symm hb), smul_zero]
  · simp

theorem toN_one : W.toN 1 = A.u := by
  rw [← W.sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold summandElem
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.one_apply, Ne.symm hj]
  · simp

/-- The coefficient of `e_b(i, j)` read off by the units: `e_b(i,i) x e_b(j,j) = x_{b,ij} e_b(i, j)`. -/
theorem coeff (M : ∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) (b : W.B) (i j : Fin (W.size b)) :
    A.mul (A.mul (W.e b i i) (W.toN M)) (W.e b j j) = M b i j • W.e b i j := by
  have left : A.mul (W.e b i i) (W.toN M) = ∑ l, M b i l • W.e b i l := by
    unfold toN
    rw [show (∑ b', W.summandElem b' (M b')) = ∑ b', (1 : ℂ) • W.summandElem b' (M b') by simp, mul_sum_smul_right,
      Finset.sum_eq_single b]
    · rw [one_smul, e_mul_blk]
    · intro b' _ hb; rw [e_mul_blk_ne W (Ne.symm hb), smul_zero]
    · simp
  rw [left, mul_sum_smul_left, Finset.sum_eq_single j]
  · rw [W.mul_same]
  · intro l _ hl; rw [W.mul_idx b i l j j hl, smul_zero]
  · simp

theorem toN_mem (M : ∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) : W.toN M ∈ numSub A :=
  Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (W.inN b i j)

/-- The isomorphism as a linear map into `N`. -/
def toNLin : (∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) →ₗ[ℂ] numSub A where
  toFun M := ⟨W.toN M, W.toN_mem M⟩
  map_add' M M' := Subtype.ext (by
    simp only [toN, summandElem, Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
      Submodule.coe_add])
  map_smul' c M := Subtype.ext (by
    simp only [toN, summandElem, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply, SetLike.val_smul])

theorem toNLin_bijective : Function.Bijective W.toNLin := by
  refine ⟨fun M M' h => ?_, fun x => ?_⟩
  · have h' : W.toN M = W.toN M' := congrArg Subtype.val h
    funext b
    ext i j
    have e := (W.coeff M b i j).symm.trans ((congrArg (fun v => A.mul (A.mul (W.e b i i) v)
      (W.e b j j)) h').trans (W.coeff M' b i j))
    have : (M b i j - M' b i j) • W.e b i j = 0 := by rw [sub_smul, e, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (W.ne b i j))
  · obtain ⟨c, hc⟩ := W.span x.1 x.2
    exact ⟨fun b => Matrix.of fun i j => c b i j, Subtype.ext (by
      change W.toN _ = x.1
      rw [hc]; rfl)⟩

/-- **The algebra of numberings is a direct sum of full matrix algebras**: a linear isomorphism from
the product of the full matrix algebras of sizes `s_b` onto `N` carries the product to the product
of `N` and the identity to the unit. -/
def algEquiv : (∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) ≃ₗ[ℂ] numSub A :=
  LinearEquiv.ofBijective W.toNLin W.toNLin_bijective

theorem algEquiv_mul (M M' : ∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) :
    (W.algEquiv (M * M')).1 = A.mul (W.algEquiv M).1 (W.algEquiv M').1 :=
  (W.toN_mul M M').symm

theorem algEquiv_one : (W.algEquiv 1).1 = A.u := W.toN_one

theorem algEquiv_apply (M : ∀ b, Matrix (Fin (W.size b)) (Fin (W.size b)) ℂ) :
    (W.algEquiv M).1 = ∑ b, ∑ i, ∑ j, M b i j • W.e b i j := rfl

end SymPlGH.Paper.StepsSingleParts.Wedderburn

namespace SymPlGH.Paper.StepsWedderburn

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsWedderburnExchange SymPlGH.Paper.StepsWedderburn
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K]

/-! ### The two algebras of numberings -/

/-- **The algebra of numberings of one label wire is a direct sum of full matrix algebras**, with
the unit `1_N` (Section 13.7). -/
theorem codeAlg_directSum {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ) :
    ∃ W : Wedderburn (codeAlg F s n),
      (∀ M M', (W.algEquiv (M * M')).1 = (codeAlg F s n).mul (W.algEquiv M).1 (W.algEquiv M').1) ∧
        (W.algEquiv 1).1 = (codeAlg F s n).u := by
  obtain ⟨W⟩ := codeAlg_wedderburn F s n
  exact ⟨W, W.algEquiv_mul, W.algEquiv_one⟩

/-- **Lemma 13.29(a), the algebra**: the algebra of numberings of a family is a direct sum of full
matrix algebras with the unit `1_N`. -/
theorem famAlg_directSum {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) :
    ∃ W : Wedderburn (StepsFamilyNumbering.famAlg R),
      (∀ M M', (W.algEquiv (M * M')).1 =
        (StepsFamilyNumbering.famAlg R).mul (W.algEquiv M).1 (W.algEquiv M').1) ∧
        (W.algEquiv 1).1 = (StepsFamilyNumbering.famAlg R).u := by
  obtain ⟨W⟩ := famAlg_wedderburn R
  exact ⟨W, W.algEquiv_mul, W.algEquiv_one⟩

/-! ### The maps `γ` are homomorphisms -/

end SymPlGH.Paper.StepsWedderburn

namespace SymPlGH.Paper.StepsNumberedAlgebra.NumWires

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsWedderburnExchange SymPlGH.Paper.StepsWedderburn
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Gamma

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (Wn : NumWires A ι X J)

/-- `γ^{(i)}_j(v) = ∑_x v(x) γ^{(i)}_j(e_x)` for a function `v` on the labels. -/
def gamma (i : ι) (j : J i) (v : X i → ℂ) : K → ℂ := ∑ x, v x • Wn.γ i j x

/-- **The maps `γ^{(i)}_j` are multiplicative** (Lemma 13.29(a)). -/
theorem gamma_mul (i : ι) (j : J i) (v w : X i → ℂ) :
    Wn.gamma i j (v * w) = A.mul (Wn.gamma i j v) (Wn.gamma i j w) := by
  unfold gamma
  rw [mul_sum_smul_left]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_sum_smul_right, Finset.sum_eq_single x]
  · rw [Wn.mul_same, if_pos rfl, smul_smul, Pi.mul_apply]
  · intro x' _ hx; rw [Wn.mul_same, if_neg (Ne.symm hx), smul_zero]
  · simp

/-- **The maps `γ^{(i)}_j` are unital** (Lemma 13.29(a)). -/
theorem gamma_one (i : ι) (j : J i) : Wn.gamma i j 1 = A.u := by
  unfold gamma
  simp only [Pi.one_apply, one_smul]
  exact Wn.sum_x i j

end Gamma

end SymPlGH.Paper.StepsNumberedAlgebra.NumWires
