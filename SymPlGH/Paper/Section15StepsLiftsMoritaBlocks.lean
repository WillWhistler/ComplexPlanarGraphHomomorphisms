module

public import SymPlGH.Paper.Section15StepsLiftsMoritaFrobenius
public import SymPlGH.Paper.Section15StepsLiftsHostLaws
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyBlocks

/-!
# Section 15.11, Lemma 15.43(iv): the passage through the host, read on its entries

For the passage `s : X ⊗ E → E ⊗ X` of an object through the host, with entries `s(y, x) : E → E`:

* `blockMat`: the matrix on `D ⊗ A` with given entries; `blockMat_mul`, `blockMat_conjTranspose`;
* `passageBlock_kron_one_mul_cut`, `passageBlock_mul_one_kron`: the entries of `(A ⊗ 1) s` and `s (1 ⊗ A)`;
* `hostBlock_adj_sum`, `hostBlock_sum_adj`: the two unitarity conditions on the entries;
* `hostBlock_cut_left`, `hostBlock_cut_right`: the entries are cut to the host on both sides;
* `hostBlock_product`: `s(y, x) m = m ∑_z s(z, x) ⊗ s(y, z)` for the normalised product `m`;
* `hostBlock_pair_unitary`, `hostBlock_coproduct`: **`m^* s(y, x) = (∑_z s(z, x) ⊗ s(y, z)) m^*`**.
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

section Blocks

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

/-- The matrix on `D ⊗ A` with the entries `B(y, x) : A → A`. -/
def blockMat (B : D → D → Matrix A A ℂ) : Matrix (D × A) (D × A) ℂ := Matrix.of fun p q => B p.1 q.1 p.2 q.2

theorem blockMat_mul (B C : D → D → Matrix A A ℂ) :
    blockMat B * blockMat C = blockMat fun y x => ∑ z, B y z * C z x := by
  ext ⟨y, a⟩ ⟨x, b⟩
  simp only [blockMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blockMat_conjTranspose (B : D → D → Matrix A A ℂ) :
    (blockMat B)ᴴ = blockMat fun y x => (B x y)ᴴ := by
  ext ⟨y, a⟩ ⟨x, b⟩
  simp only [blockMat, Matrix.conjTranspose_apply, Matrix.of_apply]

theorem blockMat_inj {B C : D → D → Matrix A A ℂ} (h : blockMat B = blockMat C) : B = C := by
  funext y x
  ext a b
  exact congrFun (congrFun h (y, a)) (x, b)

end Blocks

section Passage

variable {Xo T : Type} [Fintype Xo] [DecidableEq Xo] [Fintype T] [DecidableEq T]

theorem passageBlock_kron_one_mul_cut (s : Matrix (T × Xo) (Xo × T) ℂ) (A : Matrix T T ℂ) (y x : Xo) :
    passageBlock ((A ⊗ₖ (1 : Matrix Xo Xo ℂ)) * s) y x = A * passageBlock s y x := by
  ext a b
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem passageBlock_mul_one_kron (s : Matrix (T × Xo) (Xo × T) ℂ) (A : Matrix T T ℂ) (y x : Xo) :
    passageBlock (s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ A)) y x = passageBlock s y x * A := by
  ext a b
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A coisometry onto a Hermitian projection `P` is cut to `P`. -/
theorem mul_eq_of_adj_mul {R C' : Type} [Fintype R] [Fintype C'] [DecidableEq C'] (S : Matrix R C' ℂ)
    (P : Matrix C' C' ℂ) (hP : Pᴴ = P) (hPi : P * P = P) (h : Sᴴ * S = P) : S * P = S := by
  have hK : (S - S * P)ᴴ * (S - S * P) = 0 := by
    have e1 : P * Sᴴ * S = P := by rw [Matrix.mul_assoc, h, hPi]
    have e2 : Sᴴ * S * P = P := by rw [h, hPi]
    simp only [conjTranspose_sub, conjTranspose_mul, hP, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, e1, e2,
      hPi, sub_self, h, sub_zero, Matrix.zero_mul]
  exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hK)).symm

end Passage

section KronSum

variable {A B C' D' ι : Type} [Fintype ι]

theorem kron_sum_factor_left (F : ι → Matrix A B ℂ) (G : Matrix C' D' ℂ) : (∑ k, F k) ⊗ₖ G = ∑ k, F k ⊗ₖ G := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum_factor_right (F : Matrix A B ℂ) (G : ι → Matrix C' D' ℂ) : F ⊗ₖ (∑ k, G k) = ∑ k, F ⊗ₖ G k := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

end KronSum

section Reassoc3

variable {A B C₀ R₀ : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C₀] [DecidableEq C₀]

theorem one_kron_mul_sub_assoc (X : Matrix C₀ C₀ ℂ) (Y : Matrix (A × (B × C₀)) R₀ ℂ) :
    ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ X) * Y.submatrix (Equiv.prodAssoc A B C₀) id =
      (((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ X)) * Y).submatrix (Equiv.prodAssoc A B C₀) id := by
  ext ⟨⟨a, b⟩, c⟩ r
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Reassoc3

section Reassoc4

variable {H E M₀ M' : Type} [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype M₀] [DecidableEq M₀]
  [Fintype M'] [DecidableEq M']

local macro "entry_simp" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.submatrix_apply, id,
  Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
  Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
  Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
  Finset.mul_sum, Finset.sum_mul, star_mul', star_one, star_zero])

theorem sub_adj_mul_sub {R A₀ B₀ : Type} [Fintype R] [Fintype A₀] [Fintype B₀] (X : Matrix R B₀ ℂ) (e : A₀ ≃ B₀) :
    (X.submatrix id e)ᴴ * X.submatrix id e = (Xᴴ * X).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.conjTranspose_apply]

theorem kron_one_sub_mul_one_kron_cut (Y : Matrix (H × E) (H × E) ℂ) (Z : Matrix E E ℂ)
    (K : Matrix (E × M₀) M' ℂ) :
    (Y ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix (Equiv.prodAssoc H E M₀).symm (Equiv.prodAssoc H E M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((Z ⊗ₖ (1 : Matrix M₀ M₀ ℂ)) * K)) =
      ((Y * ((1 : Matrix H H ℂ) ⊗ₖ Z)) ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix (Equiv.prodAssoc H E M₀).symm
        (Equiv.prodAssoc H E M₀).symm * ((1 : Matrix H H ℂ) ⊗ₖ K) := by
  ext ⟨h, e, m⟩ ⟨h', m'⟩
  entry_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
  exact Finset.sum_comm

theorem kron_one_sub_mul_frob (U : Matrix (H × E) (H × (E × E)) ℂ) (m' : Matrix (E × E) E ℂ)
    (w : Matrix (E × M₀) M' ℂ) :
    ((U * ((1 : Matrix H H ℂ) ⊗ₖ m')) ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix (Equiv.prodAssoc H E M₀).symm
        (Equiv.prodAssoc H E M₀).symm * ((1 : Matrix H H ℂ) ⊗ₖ w) =
      (U ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix (Equiv.prodAssoc H E M₀).symm (Equiv.prodAssoc H (E × E) M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((m' ⊗ₖ (1 : Matrix M₀ M₀ ℂ)) * w)) := by
  ext ⟨h, e, m⟩ ⟨h', m''⟩
  entry_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem frob_interchange (β : Matrix H (H × E) ℂ) (W : Matrix (E × M₀) M' ℂ) :
    (((β ⊗ₖ (1 : Matrix E E ℂ)).submatrix id (Equiv.prodAssoc H E E).symm) ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix
        (Equiv.prodAssoc H E M₀).symm (Equiv.prodAssoc H (E × E) M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ W).submatrix (Equiv.prodAssoc E E M₀) id) =
      ((1 : Matrix H H ℂ) ⊗ₖ W) * (β ⊗ₖ (1 : Matrix M' M' ℂ)).submatrix id (Equiv.prodAssoc H E M').symm := by
  ext ⟨h, e, m⟩ ⟨h', e', m'⟩
  entry_simp
  ring


theorem one_kron_cut_interchange (β : Matrix H (H × E) ℂ) (P₀ : Matrix M₀ M₀ ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ P₀) * (β ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix id (Equiv.prodAssoc H E M₀).symm =
      (β ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix id (Equiv.prodAssoc H E M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ P₀)) := by
  ext ⟨h, m⟩ ⟨h', e, m'⟩
  entry_simp
  ring


theorem kron_one_sub_mul_cut' {X₀ : Type} [Fintype X₀] (B : Matrix X₀ (H × E) ℂ) (Z : Matrix E E ℂ)
    (K : Matrix (E × M₀) M' ℂ) :
    (B ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix id (Equiv.prodAssoc H E M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((Z ⊗ₖ (1 : Matrix M₀ M₀ ℂ)) * K)) =
      ((B * ((1 : Matrix H H ℂ) ⊗ₖ Z)) ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix id (Equiv.prodAssoc H E M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ K) := by
  ext ⟨x, m⟩ ⟨h', m'⟩
  entry_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
  exact Finset.sum_comm

/-- The contraction of the last factor after a map of `H ⊗ E`, against a map of `E` with its adjoint. -/
theorem frob_interchange_adj (A : Matrix E E ℂ) (β : Matrix H (H × E) ℂ) (B C' : Matrix E E ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ A) * (β ⊗ₖ (1 : Matrix E E ℂ)).submatrix id (Equiv.prodAssoc H E E).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ (B ⊗ₖ C')) =
      ((β * ((1 : Matrix H H ℂ) ⊗ₖ B)) ⊗ₖ (A * C')).submatrix id (Equiv.prodAssoc H E E).symm := by
  ext ⟨h, e⟩ ⟨h', e₁, e₂⟩
  entry_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
  exact Finset.sum_comm

end Reassoc4

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMul M sort pc
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ιN" => cupIns M sort pc c
local notation "βN" => capCon M sort pc c
local notation "aN" => normCapN M sort pc c

/-- The insertion is cut to `M` on its last factor: `(E ⊗ P) ι = ι`. -/
theorem cupIns_Mcut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) * ιN = ιN := by
  have hcutP : aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = aN := by
    conv_lhs => rw [← normCapN_cut M sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, normCapN_cut M sort pc c hQi hPi]
  have hcutP' : ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * aNᴴ = aNᴴ := by
    have := congrArg conjTranspose hcutP
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hPh] at this
  rw [cupIns, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show εE ⊗ₖ Pm = (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ Pm) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, one_kron_mul_sub_assoc, cupInsN, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hcutP']

/-- The entries of the passage taken twice, through the two factors of `E ⊗ E`. -/
def hostPair (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix (Eh × Eh) (Eh × Eh) ℂ :=
  ∑ z, passageBlock s z x ⊗ₖ passageBlock s y z


theorem hostBlock_adj_sum (hU : HostUnitary M sort pc s) (a b : Xo) :
    ∑ d, (passageBlock s d a)ᴴ * passageBlock s d b = if a = b then E else 0 :=
  (hostSupply_adj_mul_iff s E).1 hU.1 a b

theorem hostBlock_sum_adj (hU : HostUnitary M sort pc s) (a b : Xo) :
    ∑ d, passageBlock s a d * (passageBlock s b d)ᴴ = if a = b then E else 0 :=
  (hostSupply_mul_adj_iff s E).1 hU.2 a b

theorem hostBlock_cut_right (hU : HostUnitary M sort pc s) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    passageBlock s y x * E = passageBlock s y x := by
  have h := mul_eq_of_adj_mul s ((1 : Matrix Xo Xo ℂ) ⊗ₖ E)
    (by rw [conjTranspose_kronecker, conjTranspose_one, hEh])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]) hU.1
  rw [← passageBlock_mul_one_kron, h]

theorem hostBlock_cut_left (hU : HostUnitary M sort pc s) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    E * passageBlock s y x = passageBlock s y x := by
  have h := mul_eq_of_adj_mul sᴴ (E ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (by rw [conjTranspose_kronecker, conjTranspose_one, hEh])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]) (by rw [conjTranspose_conjTranspose]; exact hU.2)
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one, hEh] at h'
  rw [← passageBlock_kron_one_mul_cut, h']

/-- **The product of the host passes, on the entries**, for the normalised product. -/
theorem hostBlock_product (hP : HostProduct M sort pc s) (y x : Xo) :
    passageBlock s y x * mN = mN * hostPair s y x := by
  have h := (passesHostMap_iff_blocks s s s (hostMul M sort pc)).1 hP y x
  rw [Matrix.mul_smul, Matrix.smul_mul, h, hostPair]

theorem hostPair_unitary (hU : HostUnitary M sort pc s) (y y' : Xo) :
    ∑ x, hostPair s y x * (hostPair s y' x)ᴴ = if y = y' then E ⊗ₖ E else 0 := by
  simp only [hostPair, conjTranspose_sum, conjTranspose_kronecker, Matrix.sum_mul, Matrix.mul_sum,
    ← Matrix.mul_kronecker_mul]
  rw [Finset.sum_comm]
  have e : ∀ z' : Xo, ∑ x : Xo, ∑ z : Xo, (passageBlock s z x * (passageBlock s z' x)ᴴ) ⊗ₖ
      (passageBlock s y z * (passageBlock s y' z')ᴴ) =
      E ⊗ₖ (passageBlock s y z' * (passageBlock s y' z')ᴴ) := by
    intro z'
    rw [Finset.sum_comm]
    simp only [← kron_sum_factor_left, hostBlock_sum_adj hU]
    rw [Finset.sum_eq_single z' (fun b _ hb => by rw [if_neg hb, Matrix.zero_kronecker]) (by simp), if_pos rfl]
  rw [Finset.sum_congr rfl fun z' _ => e z', ← kron_sum_factor_right, hostBlock_sum_adj hU]
  split_ifs <;> simp <;> rfl

/-- **The coproduct passes, on the entries**: `m^* s(y, x) = (∑_z s(z, x) ⊗ s(y, z)) m^*`. -/
theorem hostBlock_coproduct (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hmE : mNᴴ * E = mNᴴ) (hEEm : (E ⊗ₖ E) * mNᴴ = mNᴴ) (y x : Xo) :
    mNᴴ * passageBlock s y x = hostPair s y x * mNᴴ := by
  have hadj : ∀ y' x', mNᴴ * (passageBlock s y' x')ᴴ = (hostPair s y' x')ᴴ * mNᴴ := fun y' x' => by
    have := congrArg conjTranspose (hostBlock_product (c := c) hP y' x')
    rwa [conjTranspose_mul, conjTranspose_mul] at this
  symm
  calc hostPair s y x * mNᴴ
      = ∑ x', hostPair s y x' * mNᴴ * (if x' = x then E else 0) := by
        rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg hb, Matrix.mul_zero]) (by simp), if_pos rfl,
          Matrix.mul_assoc, hmE]
    _ = ∑ y', (∑ x', hostPair s y x' * (mNᴴ * (passageBlock s y' x')ᴴ)) * passageBlock s y' x := by
        simp only [← hostBlock_adj_sum hU]
        simp only [Matrix.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun x' _ => by simp only [Matrix.mul_assoc]
    _ = ∑ y', (if y = y' then E ⊗ₖ E else 0) * mNᴴ * passageBlock s y' x := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [hadj, ← Matrix.mul_assoc]
        rw [← Matrix.sum_mul Finset.univ (fun x => hostPair s y x * (hostPair s y' x)ᴴ) mNᴴ, hostPair_unitary hU]
    _ = mNᴴ * passageBlock s y x := by
        rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.zero_mul, Matrix.zero_mul])
          (by simp), if_pos rfl, hEEm]

theorem hostMulN_adj_cuts (hp : (shoreFamily M).frameProd sort pc pc = pc) (hEh : Eᴴ = E) :
    mNᴴ * E = mNᴴ ∧ (E ⊗ₖ E) * mNᴴ = mNᴴ := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hEm : E * hostMul M sort pc = hostMul M sort pc := by
    rw [hostMul]
    simp only [← Matrix.mul_assoc, hEE]
  have hm : hostMul M sort pc * (E ⊗ₖ E) = hostMul M sort pc := by
    rw [hostMul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE]
  constructor
  · rw [← conjTranspose_conjTranspose E, ← conjTranspose_mul, Matrix.mul_smul, hEh, hEm]
  · rw [show E ⊗ₖ E = (E ⊗ₖ E)ᴴ by rw [conjTranspose_kronecker, hEh], ← conjTranspose_mul, Matrix.smul_mul, hm]

variable (pc c) in
/-- `w(y, x) = (s(y, x) ⊗ M) ι : M → E ⊗ M`, the entries of `w = (s ⊗ M)(X ⊗ ι)`. -/
def hostInsW (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix (Eh × Gm) Gm ℂ :=
  (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * cupIns M sort pc c

theorem hostW_iso (hU : HostUnitary M sort pc s) (hc : 0 < c)
    (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (x x' : Xo) :
    ∑ y, (hostInsW pc c s y x)ᴴ * hostInsW pc c s y x' = if x = x' then Pm else 0 := by
  simp only [hostInsW, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc ((passageBlock s _ x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, ← kron_sum_factor_left, hostBlock_adj_sum hU]
  split_ifs
  · rw [← Matrix.mul_assoc]
    exact cupIns_gram hc h hQi hPi hQh hPh
  · rw [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]

theorem hostW_cutP (hU : HostUnitary M sort pc s) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    hostInsW pc c s y x * Pm = hostInsW pc c s y x := by
  rw [hostInsW, Matrix.mul_assoc, ← cupIns_cut hQi hPi hQh hPh, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hostBlock_cut_right hU hEh hEE]

theorem hostW_Mcut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (y x : Xo) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) * hostInsW pc c s y x = hostInsW pc c s y x := by
  rw [hostInsW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show passageBlock s y x ⊗ₖ Pm = (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, cupIns_Mcut hQi hPi hQh hPh]

/-- **The coproduct of the host through `w`**: `(m^* ⊗ M) w(y, x) = ∑_z (E ⊗ w(y, z)) w(z, x)`. -/
theorem hostW_coprod (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsW pc c s y x =
      ∑ z, ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y z).submatrix (Equiv.prodAssoc Eh Eh Gm) id * hostInsW pc c s z x := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  obtain ⟨hmE, hEEm⟩ := hostMulN_adj_cuts (c := c) hp hEh
  have hco : (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN * Pm =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id * ιN * Pm := by
    have := congrArg conjTranspose (cupIns_coassoc (c := c) hp hQi hPi)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_submatrix,
      conjTranspose_conjTranspose, hPh, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this
  conv_lhs => rw [← hostW_cutP hU hQi hPi hQh hPh hEh hEE]
  rw [hostInsW]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hostBlock_coproduct hU hP hmE hEEm,
    show (hostPair s y x * mNᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (hostPair s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, ← Matrix.mul_assoc (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) ιN Pm, hco, hostPair,
    kron_sum_factor_left, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_kron_one_mul_sub,
    show passageBlock s z x ⊗ₖ ((passageBlock s y z ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y z) * (passageBlock s z x ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [hostInsW, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock s z x ⊗ₖ (1 : Matrix Gm Gm ℂ)) ιN Pm]
  congr 1
  exact hostW_cutP hU hQi hPi hQh hPh hEh hEE z x

variable (pc c) in
/-- **The projection `Π = (β ⊗ Z)(H ⊗ w)`** (64b), on its entries `Π(y, x) : H ⊗ M → H ⊗ M`. -/
def hostPi (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix (Gh × Gm) (Gh × Gm) ℂ :=
  (capCon M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostInsW pc c s y x)

theorem hostW_Ecut (hU : HostUnitary M sort pc s) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsW pc c s y x = hostInsW pc c s y x := by
  rw [hostInsW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_left hU hEh hEE]

/-- (64a), the Frobenius law of `H ⊗ E` with the cut on the input: `β^* β (H ⊗ E) = (β ⊗ E)(H ⊗ m^*)`. -/
theorem capCon_frob_right (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) :
    βNᴴ * βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) =
      (βN ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
  rw [← capCon_frob hp hQi hPi hQh hEh, Matrix.mul_assoc, capCon_cut hQi hPi, ← Matrix.mul_assoc,
    ← capCon_adj_cut hQi hPi hQh hEh]

/-- **The key equality of (64b)**: `(β^* ⊗ Z) Π(y, x) = ∑_z (H ⊗ w(y, z)) Π(z, x)`. -/
theorem hostPi_key (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    ((βN ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm)ᴴ * hostPi pc c s y x =
      ∑ z, ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostInsW pc c s y z) * hostPi pc c s z x := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  rw [hostPi, ← Matrix.mul_assoc, sub_adj_mul_sub, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hostW_Ecut hU hEh hEE y x, kron_one_sub_mul_one_kron_cut,
    capCon_frob_right hp hQi hPi hQh hEh, kron_one_sub_mul_frob, hostW_coprod hU hP hp hQi hPi hQh hPh hEh,
    kron_sum_factor_right, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y z).submatrix
      (Equiv.prodAssoc Eh Eh Gm) id * hostInsW pc c s z x)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y z).submatrix (Equiv.prodAssoc Eh Eh Gm) id) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostInsW pc c s z x) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, frob_interchange, hostPi, Matrix.mul_assoc]

theorem hostPi_Mcut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (y x : Xo) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * hostPi pc c s y x = hostPi pc c s y x := by
  rw [hostPi, ← Matrix.mul_assoc, one_kron_cut_interchange, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hostW_Mcut hQi hPi hQh hPh]

/-- **(64b) `Π^* Π = Π`**, on the entries. -/
theorem hostPi_adj_mul (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hc : 0 < c)
    (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    ∑ y', (hostPi pc c s y' y)ᴴ * hostPi pc c s y' x = hostPi pc c s y x := by
  have e : ∀ y', (hostPi pc c s y' y)ᴴ * hostPi pc c s y' x =
      ∑ z, ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((hostInsW pc c s y' y)ᴴ * hostInsW pc c s y' z)) * hostPi pc c s z x := by
    intro y'
    rw [show (hostPi pc c s y' y)ᴴ = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (hostInsW pc c s y' y)ᴴ) *
        ((capCon M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm)ᴴ by
          rw [hostPi, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one],
      Matrix.mul_assoc, hostPi_key hU hP hp hQi hPi hQh hPh hEh, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_mul, ← kron_sum_factor_right, hostW_iso hU hc h hQi hPi hQh hPh]
  rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.kronecker_zero, Matrix.zero_mul])
    (by simp), if_pos rfl, hostPi_Mcut hQi hPi hQh hPh]

/-- **(64c), the first mixed law, on the entries**: `∑_x w(y, x) w(y', x)^* = (m ⊗ M)(E ⊗ w(y, y'))(E ⊗ M)`. -/
theorem hostW_mixed (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y y' : Xo) :
    ∑ x, hostInsW pc c s y x * (hostInsW pc c s y' x)ᴴ =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y y').submatrix (Equiv.prodAssoc Eh Eh Gm) id *
        (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hsE : ∀ a b, (passageBlock s a b)ᴴ = E * (passageBlock s a b)ᴴ := fun a b => by
    have := congrArg conjTranspose (hostBlock_cut_right hU hEh hEE a b)
    rw [conjTranspose_mul, hEh] at this
    exact this.symm
  have term : ∀ x, hostInsW pc c s y x * (hostInsW pc c s y' x)ᴴ =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ∑ z, ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y z).submatrix
        (Equiv.prodAssoc Eh Eh Gm) id * ((passageBlock s z x * (passageBlock s y' x)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    intro x
    have hl : (passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hsE]
    rw [hostInsW, hostInsW, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hl,
      show (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN * (ιNᴴ * ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          ((passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)))) =
        (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (ιN * ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
          ((passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by simp only [Matrix.mul_assoc],
      cupIns_frob hp hQi hPi hQh hPh hEh,
      ← Matrix.mul_assoc (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hostBlock_product hP,
      show (mN * hostPair s y x) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (hostPair s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, hostPair, kron_sum_factor_left, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_assoc, kron_kron_one_mul_sub,
      show passageBlock s z x ⊗ₖ ((passageBlock s y z ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN) =
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y z) * (passageBlock s z x ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [hostInsW, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [term, ← Matrix.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, ← kron_sum_factor_left, hostBlock_sum_adj hU]
  rw [Finset.sum_eq_single y' (fun b _ hb => by rw [if_neg hb, Matrix.zero_kronecker, Matrix.mul_zero]) (by simp),
    if_pos rfl, Matrix.mul_assoc]

variable (pc c) in
/-- `v(y, x) = β (H ⊗ s(y, x)) : H ⊗ E → H`, the entries of `v = (β ⊗ X)(H ⊗ s)`. -/
def hostV (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix Gh (Gh × Eh) ℂ :=
  capCon M sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x)

/-- **The second form of `Π`** (64b): `Π(y, x) = (v(y, x) ⊗ M)(H ⊗ ι)`. -/
theorem hostPi_eq_v (y x : Xo) :
    hostPi pc c s y x = (hostV pc c s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ιN) := by
  rw [hostPi, hostInsW, kron_one_sub_mul_cut', hostV]

/-- **(64c), the second mixed law, on the entries**: `∑_y v(y, x)^* v(y, x') = (v(x, x') ⊗ E)(H ⊗ m^*)`. -/
theorem hostV_mixed (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hEh : Eᴴ = E) (x x' : Xo) :
    ∑ y, (hostV pc c s y x)ᴴ * hostV pc c s y x' =
      (hostV pc c s x x' ⊗ₖ E).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  obtain ⟨hmE, hEEm⟩ := hostMulN_adj_cuts (c := c) hp hEh
  have term : ∀ y, (hostV pc c s y x)ᴴ * hostV pc c s y x' =
      ∑ z, (hostV pc c s z x' ⊗ₖ ((passageBlock s y x)ᴴ * passageBlock s y z)).submatrix id
        (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
    intro y
    have h1 : (hostV pc c s y x)ᴴ * hostV pc c s y x' = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock s y x)ᴴ) *
        (βNᴴ * βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x') := by
      rw [hostV, hostV, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      conv_lhs => rw [← hostBlock_cut_left hU hEh hEE y x']
      rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (E * passageBlock s y x')) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x') by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
      simp only [Matrix.mul_assoc]
    rw [h1, capCon_frob_right hp hQi hPi hQh hEh]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_coproduct hU hP hmE hEEm,
      show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (hostPair s y x' * mNᴴ)) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostPair s y x') * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      hostPair, kron_sum_factor_right, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, frob_interchange_adj]
    rfl
  simp only [term]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_mul]
  congr 1
  have e : ∀ z, ∑ y, (hostV pc c s z x' ⊗ₖ ((passageBlock s y x)ᴴ * passageBlock s y z)).submatrix id
      (Equiv.prodAssoc Gh Eh Eh).symm =
      (hostV pc c s z x' ⊗ₖ (if x = z then E else 0)).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm := by
    intro z
    rw [← hostBlock_adj_sum hU x z, kron_sum_factor_right]
    ext i j
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  simp only [e]
  rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.kronecker_zero]; rfl) (by simp),
    if_pos rfl]

end Shores

end SymPlGH.Paper.Section15Steps
