module

public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsEncodingGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsTwistedLeft
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43(iv): the left action on `X ⊗ M` carried past `X` through the host, for charts with either leg

The declarations of `Section15StepsLiftsTwistedLeft` that depend on the charts of the wires, restated for any
charts `K` over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged,
Lemma 15.17(a)). Each name carries the suffix `Gen`.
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


section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "lM" => adjLeft (Y := strType q [true]) (shoreFamily M) sort
local notation "lE" => adjLeft (Y := strType q (padded [])) (shoreFamily M) sort

theorem conc_adjLeftGen (η : G → ℂ) : εE * (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = lE η * εE :=
  strConcat_adjLeft (K := K) (sort := sort) [true] [false] η

theorem conc_adj_adjLeftGen (η : G → ℂ) : εEᴴ * lE η = (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * εEᴴ := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hB : εEᴴ * εE = balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ K sort [true] [false]
  have hBT : (εEᴴ * εE) * (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (εEᴴ * εE) := by
    rw [hB, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, adjLeft_adjRight_comm]
  calc εEᴴ * lE η = εEᴴ * lE η * εE * εEᴴ := by rw [Matrix.mul_assoc _ εE, hco, Matrix.mul_one]
    _ = (εEᴴ * εE) * (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * εEᴴ := by
        rw [Matrix.mul_assoc εEᴴ, ← conc_adjLeftGen (K := K), ← Matrix.mul_assoc]
    _ = (lM η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * εEᴴ := by
        rw [hBT, Matrix.mul_assoc, Matrix.mul_assoc, hco, Matrix.mul_one]

/-- **The passage read on `M ⊗ H` commutes with the left action twisted by `R`**, on the entries. -/
theorem liftHostPass_block_leftGen (Rp : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage Rp (cX [])) (cX []) (leftActMap sort (strType q (padded []))))
    (a d : Xo) (i : G) :
    passageBlock (liftHostPassGen (K := K) (M := M) (sort := sort) cX) a d * (lM (Pi.single i 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ∑ k, ∑ j, Rp (j, k) (d, i) •
        ((lM (Pi.single j 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * passageBlock (liftHostPassGen (K := K) (M := M) (sort := sort) cX) a k) := by
  rw [liftHostPassGen, passageBlock_conj_kron]
  rw [Matrix.mul_assoc _ εE, conc_adjLeftGen (K := K), ← Matrix.mul_assoc, Matrix.mul_assoc εEᴴ,
    hostBlock_leftAct sort Rp (cX []) hR a d i, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc εEᴴ, conc_adj_adjLeftGen (K := K), passageBlock_conj_kron]
  simp only [Matrix.mul_assoc]

/-- The entries of the passage read on `M ⊗ H`, through `ψ` and `φ` (from (60b)). -/
theorem liftHostPass_block_applyGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (a d : Xo) (m' : Gm) (h' : Gh) (m : Gm) (h : Gh) :
    passageBlock (liftHostPassGen (K := K) (M := M) (sort := sort) cX) a d (m', h') (m, h) =
      ∑ x, Y.Λ.ψ (h', a) (x, h) * Y.Λ.φ (m', x) (d, m) := by
  rw [liftHostPass_eqGen (K := K) Y hP]
  simp only [passageBlock, Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  done

/-- **`ψ` is injective on the columns of `X^♮`, read on all its inputs**: a vector of `X^♮` that every row of
`ψ` kills vanishes (by the second encoding, `B^* B = λ₀ ≠ 0`). -/
theorem psi_rows_cancelGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (v : Y.Λ.L → ℂ) (hv : ∀ (h' : Gh) (a : Xo) (h : Gh), ∑ x, Y.Λ.ψ (h', a) (x, h) * v x = 0) : v = 0 := by
  have h0 : liftEncodingRGen (K := K) Y *ᵥ v = 0 := by
    funext ⟨h', a, b⟩
    simp only [liftEncodingRGen, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [← mul_zero (capVecGen (K := K) M sort pc (h, b)), ← hv h' a h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := congrArg (fun w => (liftEncodingRGen (K := K) Y)ᴴ *ᵥ w) h0
  simp only [Matrix.mulVec_mulVec, liftEncodingR_gramGen (K := K) Y lam hgram hQ, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left hlam

/-- **The forward square of `φ` against the left action** (Lemma 15.43(iv)):
`φ_d l_M(e_i) = ∑_{j,k} R(jk, di) (l_M(e_j) ⊗ 1) φ_k`, for a passage `R` of the list with which the passage of
`X` through the host commutes with the left action. -/
theorem phi_leftAct_forwardGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (Rp : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage Rp (cX [])) (cX []) (leftActMap sort (strType q (padded []))))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (d : Xo) (i : G) :
    Y.Λ.φ.submatrix id (fun m₀ => (d, m₀)) * lM (Pi.single i 1) =
      ∑ k, ∑ j, Rp (j, k) (d, i) •
        ((lM (Pi.single j 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ.submatrix id (fun m₀ => (k, m₀))) := by
  rw [← sub_eq_zero]
  ext ⟨m', x⟩ m
  have hv := psi_rows_cancelGen (K := K) Y lam hlam hgram hQ
    (fun x => (Y.Λ.φ.submatrix id (fun m₀ => (d, m₀)) * lM (Pi.single i 1) -
      ∑ k, ∑ j, Rp (j, k) (d, i) •
        ((lM (Pi.single j 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ.submatrix id (fun m₀ => (k, m₀)))) (m', x) m)
    (fun h' a h => forward_defect_psi (fun a d => passageBlock (liftHostPassGen (K := K) (M := M) (sort := sort) cX) a d)
      Y.Λ.ψ Y.Λ.φ (fun j => lM (Pi.single j 1)) Rp (liftHostPass_block_applyGen (K := K) Y hP)
      (liftHostPass_block_leftGen (K := K) Rp hR) d i m' m h' a h)
  exact congrFun hv x

/-- **Lemma 15.43(iv), the left action carried past `X`**: `φ C_i = (l_M(e_i) ⊗ 1) φ`, where
`C_i = (1 ⊗ l_M)(R^* ⊗ 1)(e_i ⊗ ·)` on `X ⊗ M`, for a passage `R` of the list that is a coisometry. -/
theorem phi_twistLeftGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (Rp : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage Rp (cX [])) (cX []) (leftActMap sort (strType q (padded []))))
    (hRR : Rp * Rpᴴ = 1) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (i : G) :
    Y.Λ.φ * Matrix.of (fun p p' : Xo × Gm => ∑ j : G, star (Rp (i, p'.1) (p.1, j)) * lM (Pi.single j 1) p.2 p'.2) =
      (lM (Pi.single i 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ :=
  twist_of_forward Y.Λ.φ (fun j => lM (Pi.single j 1)) Rp
    (fun d i => phi_leftAct_forwardGen (K := K) Y Rp hR lam hlam hgram hP hQ d i) hRR i

end Shores

end SymPlGH.Paper.Section15Steps

