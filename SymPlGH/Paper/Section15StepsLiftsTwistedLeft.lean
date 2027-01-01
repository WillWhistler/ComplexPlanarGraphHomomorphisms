module

public import SymPlGH.Paper.Section15StepsLiftsHostSandwich

/-!
# Section 15.11, Lemma 15.43(iv): the left action on `X ⊗ M` carried past `X` through the host

The lift `X^♮` is the bimodule whose padding is `X ⊗ E`, the host acting on `X ⊗ E` from the left after it
is carried past `X` (Lemma 15.43(iv)). Here `R : X ⊗ 𝒩 → 𝒩 ⊗ X` is a passage of the list wire with which
the passage `c = c_{X,E}` of `X` through the host commutes with the left action of `𝒩`:
`c (1 ⊗ m_l) = (m_l ⊗ 1)(R, c)`.

* `passageBlock_conj_kron`: the entries of `(A ⊗ 1) c (1 ⊗ B)`;
* `leftActMap_kron_ins`: the left action map against the insertion of a list element;
* `hostBlock_leftAct`: `c(a, d) l(e_i) = ∑_{j,k} R(jk, di) l(e_j) c(a, k)` on the host;
* `liftHostPass_block_left`: the same for the passage read on `M ⊗ H`;
* `liftHostPass_block_apply`: the entries of the passage on `M ⊗ H` through `ψ` and `φ`;
* `phi_leftAct_forward`: **`φ_d l_M(e_i) = ∑_{j,k} R(jk, di) (l_M(e_j) ⊗ 1) φ_k`**, the forward square;
* `phi_twistLeft`: **`φ C_i = (l_M(e_i) ⊗ 1) φ`**, `C` the left action carried past `X` by `R^*`, when `R R^* = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Xo T T' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype T] [DecidableEq T] [Fintype T']
  [DecidableEq T']

theorem passageBlock_conj_kron (s : Matrix (T × Xo) (Xo × T) ℂ) (A : Matrix T' T ℂ) (B : Matrix T T' ℂ) (a d : Xo) :
    passageBlock ((A ⊗ₖ (1 : Matrix Xo Xo ℂ)) * s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ B)) a d =
      A * passageBlock s a d * B := by
  ext x y
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The forward square through `ψ`**: if the passage `K` on `M ⊗ H` has the entries
`K(a, d) = ∑_x ψ(·, a; x, ·) φ(·, x; d, ·)` and commutes with the left action twisted by `R`, then the defect
of the forward square of `φ` vanishes after `ψ`. -/
theorem forward_defect_psi {Mm H L G' : Type} [Fintype Mm] [DecidableEq Mm] [Fintype H] [DecidableEq H]
    [Fintype L] [DecidableEq L] [Fintype G'] [DecidableEq G']
    (Kb : Xo → Xo → Matrix (Mm × H) (Mm × H) ℂ) (ψ : Matrix (H × Xo) (L × H) ℂ) (φ : Matrix (Mm × L) (Xo × Mm) ℂ)
    (lM : G' → Matrix Mm Mm ℂ) (Rp : Matrix (G' × Xo) (Xo × G') ℂ)
    (hentry : ∀ a d m' h' m h, Kb a d (m', h') (m, h) = ∑ x, ψ (h', a) (x, h) * φ (m', x) (d, m))
    (hblock : ∀ a d i, Kb a d * (lM i ⊗ₖ (1 : Matrix H H ℂ)) =
      ∑ k, ∑ j, Rp (j, k) (d, i) • ((lM j ⊗ₖ (1 : Matrix H H ℂ)) * Kb a k))
    (d : Xo) (i : G') (m' m : Mm) (h' : H) (a : Xo) (h : H) :
    ∑ x, ψ (h', a) (x, h) * (φ.submatrix id (fun m₀ => (d, m₀)) * lM i -
      ∑ k, ∑ j, Rp (j, k) (d, i) • ((lM j ⊗ₖ (1 : Matrix L L ℂ)) * φ.submatrix id (fun m₀ => (k, m₀)))) (m', x) m =
      0 := by
  have e := congrFun (congrFun (hblock a d i) (m', h')) (m, h)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, hentry, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum] at e
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, id, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
    Finset.mul_sum, sub_eq_zero]
  convert e using 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The twisted left action from the forward square**, when the passage of the list is a coisometry. -/
theorem twist_of_forward {Mm L G' : Type} [Fintype Mm] [DecidableEq Mm] [Fintype L] [DecidableEq L]
    [Fintype G'] [DecidableEq G'] (φ : Matrix (Mm × L) (Xo × Mm) ℂ) (lM : G' → Matrix Mm Mm ℂ)
    (Rp : Matrix (G' × Xo) (Xo × G') ℂ)
    (hf : ∀ d i, φ.submatrix id (fun m₀ => (d, m₀)) * lM i =
      ∑ k, ∑ j, Rp (j, k) (d, i) • ((lM j ⊗ₖ (1 : Matrix L L ℂ)) * φ.submatrix id (fun m₀ => (k, m₀))))
    (hRR : Rp * Rpᴴ = 1) (i : G') :
    φ * Matrix.of (fun p p' : Xo × Mm => ∑ j, star (Rp (i, p'.1) (p.1, j)) * lM j p.2 p'.2) =
      (lM i ⊗ₖ (1 : Matrix L L ℂ)) * φ := by
  have hR : ∀ j' k' k, ∑ d, ∑ j, Rp (j', k') (d, j) * star (Rp (i, k) (d, j)) =
      if j' = i ∧ k' = k then 1 else 0 := by
    intro j' k' k
    have e := congrFun (congrFun hRR (j', k')) (i, k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] at e
    exact e
  ext ⟨m', x⟩ ⟨k, m⟩
  have step : (φ * Matrix.of (fun p p' : Xo × Mm => ∑ j, star (Rp (i, p'.1) (p.1, j)) * lM j p.2 p'.2)) (m', x) (k, m)
      = ∑ d, ∑ j, star (Rp (i, k) (d, j)) * (φ.submatrix id (fun m₀ => (d, m₀)) * lM j) (m', x) m := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [step]
  simp only [hf, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', Finset.sum_comm]
  rw [Finset.sum_eq_single k (fun k' _ hk' => ?_) (by simp)]
  · rw [Finset.sum_comm, Finset.sum_eq_single i (fun j' _ hj' => ?_) (by simp)]
    · have e := hR i k k
      rw [← Fintype.sum_prod_type'] at e
      simp only [and_self, ite_true] at e
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [show (∑ p : Xo × G', star (Rp (i, k) (p.1, p.2)) * Rp (i, k) (p.1, p.2)) = 1 by
        rw [← e]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, one_mul]
      rfl
    · have e := hR j' k k
      rw [← Fintype.sum_prod_type'] at e
      simp only [hj', false_and, ite_false] at e
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [show (∑ p : Xo × G', star (Rp (i, k) (p.1, p.2)) * Rp (j', k) (p.1, p.2)) = 0 by
        rw [← e]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, zero_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j' _ => ?_
    have e := hR j' k' k
    rw [← Fintype.sum_prod_type'] at e
    simp only [hk', and_false, ite_false] at e
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ p : Xo × G', star (Rp (i, k) (p.1, p.2)) * Rp (j', k') (p.1, p.2)) = 0 by
      rw [← e]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, zero_mul]

end Generic

section Lists

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- The insertion `y ↦ e_i ⊗ y` of a basis element of the list algebra. -/
def listIns {Y : Type} [Fintype Y] [DecidableEq Y] (i : G) : Matrix (G × Y) Y ℂ :=
  Matrix.of fun p t => (if p.1 = i then 1 else 0) * (if p.2 = t then 1 else 0)

theorem leftActMap_ins {Y : Type} [Fintype Y] [DecidableEq Y] (i : G) :
    leftActMap sort Y * listIns sort i = adjLeft (Y := Y) F sort (Pi.single i 1) := by
  ext x t
  simp only [leftActMap, listIns, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem kron_listIns {Y : Type} [Fintype Y] [DecidableEq Y] (Rb : Matrix G G ℂ) (Sb : Matrix Y Y ℂ) (i : G) :
    (Rb ⊗ₖ Sb) * listIns (Y := Y) sort i = ∑ j, Rb j i • (listIns (Y := Y) sort j * Sb) := by
  ext ⟨g, t⟩ t'
  simp only [listIns, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem leftActMap_kron_ins {Y : Type} [Fintype Y] [DecidableEq Y] (Rb : Matrix G G ℂ) (Sb : Matrix (G × Y) (G × Y) ℂ)
    (i : G) :
    leftActMap sort Y * (Rb ⊗ₖ Sb) * listIns (Y := G × Y) sort i =
      ∑ j, Rb j i • (adjLeft (Y := Y) F sort (Pi.single j 1) * Sb) := by
  rw [Matrix.mul_assoc, kron_listIns, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, leftActMap_ins]

/-- **The passage commutes with the left action on the host, on the entries**:
`c(a, d) l(e_i) = ∑_{j,k} R(jk, di) l(e_j) c(a, k)`. -/
theorem hostBlock_leftAct {Xo Y : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Y] [DecidableEq Y]
    (Rp : Matrix (G × Xo) (Xo × G) ℂ) (s : Matrix ((G × Y) × Xo) (Xo × (G × Y)) ℂ)
    (hR : CommutesPass (successiveCarrierPassage Rp s) s (leftActMap sort Y)) (a d : Xo) (i : G) :
    passageBlock s a d * adjLeft (Y := Y) F sort (Pi.single i 1) =
      ∑ k, ∑ j, Rp (j, k) (d, i) • (adjLeft (Y := Y) F sort (Pi.single j 1) * passageBlock s a k) := by
  have h := (commutesPass_iff_block _ _ _).1 hR a d
  rw [passageBlock_successiveCarrierPassage] at h
  have e := congrArg (· * listIns (Y := G × Y) sort i) h
  rw [Matrix.mul_assoc, leftActMap_ins, Matrix.mul_sum, Matrix.sum_mul] at e
  rw [e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [leftActMap_kron_ins]
  rfl

end Lists

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "lM" => adjLeft (Y := strType q [true]) (shoreFamily M) sort
local notation "lE" => adjLeft (Y := strType q (padded [])) (shoreFamily M) sort

theorem conc_adjLeft (η : G → ℂ) : εE * (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = lE η * εE :=
  strConcat_adjLeft (K := shoreKindCharts M) (sort := sort) [true] [false] η

theorem conc_adj_adjLeft (η : G → ℂ) : εEᴴ * lE η = (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * εEᴴ := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hB : εEᴴ * εE = balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ (shoreKindCharts M) sort [true] [false]
  have hBT : (εEᴴ * εE) * (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (εEᴴ * εE) := by
    rw [hB, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, adjLeft_adjRight_comm]
  calc εEᴴ * lE η = εEᴴ * lE η * εE * εEᴴ := by rw [Matrix.mul_assoc _ εE, hco, Matrix.mul_one]
    _ = (εEᴴ * εE) * (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * εEᴴ := by
        rw [Matrix.mul_assoc εEᴴ, ← conc_adjLeft, ← Matrix.mul_assoc]
    _ = (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * εEᴴ := by
        rw [hBT, Matrix.mul_assoc, Matrix.mul_assoc, hco, Matrix.mul_one]

/-- **The passage read on `M ⊗ H` commutes with the left action twisted by `R`**, on the entries. -/
theorem liftHostPass_block_left (Rp : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage Rp (cX [])) (cX []) (leftActMap sort (strType q (padded []))))
    (a d : Xo) (i : G) :
    passageBlock (liftHostPass (M := M) (sort := sort) cX) a d * (lM (Pi.single i 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ∑ k, ∑ j, Rp (j, k) (d, i) •
        ((lM (Pi.single j 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * passageBlock (liftHostPass (M := M) (sort := sort) cX) a k) := by
  rw [liftHostPass, passageBlock_conj_kron]
  rw [Matrix.mul_assoc _ εE, conc_adjLeft, ← Matrix.mul_assoc, Matrix.mul_assoc εEᴴ,
    hostBlock_leftAct sort Rp (cX []) hR a d i, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc εEᴴ, conc_adj_adjLeft, passageBlock_conj_kron]
  simp only [Matrix.mul_assoc]

/-- The entries of the passage read on `M ⊗ H`, through `ψ` and `φ` (from (60b)). -/
theorem liftHostPass_block_apply (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (a d : Xo) (m' : Gm) (h' : Gh) (m : Gm) (h : Gh) :
    passageBlock (liftHostPass (M := M) (sort := sort) cX) a d (m', h') (m, h) =
      ∑ x, Y.Λ.ψ (h', a) (x, h) * Y.Λ.φ (m', x) (d, m) := by
  rw [liftHostPass_eq Y hP]
  simp only [passageBlock, Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  done

/-- **`ψ` is injective on the columns of `X^♮`, read on all its inputs**: a vector of `X^♮` that every row of
`ψ` kills vanishes (by the second encoding, `B^* B = λ₀ ≠ 0`). -/
theorem psi_rows_cancel (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (v : Y.Λ.L → ℂ) (hv : ∀ (h' : Gh) (a : Xo) (h : Gh), ∑ x, Y.Λ.ψ (h', a) (x, h) * v x = 0) : v = 0 := by
  have h0 : liftEncodingR Y *ᵥ v = 0 := by
    funext ⟨h', a, b⟩
    simp only [liftEncodingR, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [← mul_zero (capVec M sort pc (h, b)), ← hv h' a h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := congrArg (fun w => (liftEncodingR Y)ᴴ *ᵥ w) h0
  simp only [Matrix.mulVec_mulVec, liftEncodingR_gram Y lam hgram hQ, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left hlam

/-- **The forward square of `φ` against the left action** (Lemma 15.43(iv)):
`φ_d l_M(e_i) = ∑_{j,k} R(jk, di) (l_M(e_j) ⊗ 1) φ_k`, for a passage `R` of the list with which the passage of
`X` through the host commutes with the left action. -/
theorem phi_leftAct_forward (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Rp : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage Rp (cX [])) (cX []) (leftActMap sort (strType q (padded []))))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (d : Xo) (i : G) :
    Y.Λ.φ.submatrix id (fun m₀ => (d, m₀)) * lM (Pi.single i 1) =
      ∑ k, ∑ j, Rp (j, k) (d, i) •
        ((lM (Pi.single j 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ.submatrix id (fun m₀ => (k, m₀))) := by
  rw [← sub_eq_zero]
  ext ⟨m', x⟩ m
  have hv := psi_rows_cancel Y lam hlam hgram hQ
    (fun x => (Y.Λ.φ.submatrix id (fun m₀ => (d, m₀)) * lM (Pi.single i 1) -
      ∑ k, ∑ j, Rp (j, k) (d, i) •
        ((lM (Pi.single j 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ.submatrix id (fun m₀ => (k, m₀)))) (m', x) m)
    (fun h' a h => forward_defect_psi (fun a d => passageBlock (liftHostPass (M := M) (sort := sort) cX) a d)
      Y.Λ.ψ Y.Λ.φ (fun j => lM (Pi.single j 1)) Rp (liftHostPass_block_apply Y hP)
      (liftHostPass_block_left Rp hR) d i m' m h' a h)
  exact congrFun hv x

/-- **Lemma 15.43(iv), the left action carried past `X`**: `φ C_i = (l_M(e_i) ⊗ 1) φ`, where
`C_i = (1 ⊗ l_M)(R^* ⊗ 1)(e_i ⊗ ·)` on `X ⊗ M`, for a passage `R` of the list that is a coisometry. -/
theorem phi_twistLeft (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Rp : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage Rp (cX [])) (cX []) (leftActMap sort (strType q (padded []))))
    (hRR : Rp * Rpᴴ = 1) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (i : G) :
    Y.Λ.φ * Matrix.of (fun p p' : Xo × Gm => ∑ j : G, star (Rp (i, p'.1) (p.1, j)) * lM (Pi.single j 1) p.2 p'.2) =
      (lM (Pi.single i 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ :=
  twist_of_forward Y.Λ.φ (fun j => lM (Pi.single j 1)) Rp
    (fun d i => phi_leftAct_forward Y Rp hR lam hlam hgram hP hQ d i) hRR i

end Shores

end SymPlGH.Paper.Section15Steps

