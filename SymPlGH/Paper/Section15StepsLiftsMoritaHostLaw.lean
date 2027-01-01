module

public import SymPlGH.Paper.Section15StepsLiftsMoritaLift

/-!
# Section 15.11, Lemma 15.43(iv): the host law of the lift

* `host_legs_cancel`, `host_legs_blocks`: the composite of the two legs through `M ⊗ X^♮ ⊗ H`, read on
  the entries of `W` and `V`;
* `hostIns_contract`: `(E ⊗ 1)(E ⊗ e^*)(ι ⊗ H) = m^* e^*`, with `e = ε^* E` and the normalised product `m`;
* `hostLegs_block`: on the entries, `ε (M ⊗ V)(W ⊗ H) = s ε`;
* `liftHost`: **the host law** `ε (M ⊗ ψ)(φ ⊗ H) = s (X ⊗ ε)`.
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

section HostGeneric

variable {Gm Gh Eh Xo L Y : Type} [Fintype Gm] [DecidableEq Gm] [Fintype Gh] [DecidableEq Gh] [Fintype Eh]
  [DecidableEq Eh] [Fintype Xo] [DecidableEq Xo] [Fintype L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

/-- The two legs through `M ⊗ X^♮ ⊗ H` meet in `i j`. -/
theorem host_legs_cancel (W : Matrix (Gm × Y) (Xo × Gm) ℂ) (V : Matrix (Gh × Xo) (Y × Gh) ℂ) (i : Matrix Y L ℂ)
    (j : Matrix L Y ℂ) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (V * (i ⊗ₖ (1 : Matrix Gh Gh ℂ)))).submatrix (Equiv.prodAssoc Gm Gh Xo) id *
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ j) * W) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm L Gh).symm
        (Equiv.prodAssoc Xo Gm Gh).symm =
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ V).submatrix (Equiv.prodAssoc Gm Gh Xo) id *
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (i * j)) * W) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y Gh).symm
        (Equiv.prodAssoc Xo Gm Gh).symm := by
  ext ⟨⟨g, h⟩, a⟩ ⟨x, g', h'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2, x.2.1, x.1)
      invFun := fun x => (x.2.2, x.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

/-- **The composite of the legs on the entries**: if `ε T(a, x) = s(a, x) ε` for the entries `T(a, x)` of
`(M ⊗ V)(W ⊗ H)`, then `ε (M ⊗ V)(W ⊗ H) = s (X ⊗ ε)`. -/
theorem host_legs_blocks (WW : Xo → Xo → Matrix ((Gm × Gh) × Gm) Gm ℂ)
    (VV : Xo → Xo → Matrix Gh (Gh × (Gm × Gh)) ℂ) (εE : Matrix Eh (Gm × Gh) ℂ) (s : Matrix (Eh × Xo) (Xo × Eh) ℂ)
    (h : ∀ a x, εE * Matrix.of (fun p q : Gm × Gh =>
      ∑ y, ∑ hh, ∑ m, WW y x ((p.1, hh), m) q.1 * VV a y p.2 (hh, (m, q.2))) = passageBlock s a x * εE) :
    (εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ (blkMat VV).submatrix (Equiv.prodComm Gh Xo) (legEquivV Xo Gh Gm)).submatrix
        (Equiv.prodAssoc Gm Gh Xo) id) *
      (((blkMat WW).submatrix (legEquivW Gm Xo Gh Gm) id ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
        (Equiv.prodAssoc Gm (Xo × (Gh × Gm)) Gh).symm (Equiv.prodAssoc Xo Gm Gh).symm) =
    s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ εE) := by
  ext ⟨e, a⟩ ⟨x, g', h'⟩
  have hb := congrFun (congrFun (h a x) e) (g', h')
  simp only [Matrix.mul_apply, Matrix.of_apply, passageBlock, Fintype.sum_prod_type] at hb
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, blkMat, legEquivV, legEquivW, Equiv.prodComm_apply, Equiv.coe_fn_mk, Matrix.of_apply,
    Prod.fst_swap, Prod.snd_swap]
  rw [← hb]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.1, x.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1)
      invFun := fun x => (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

/-- One term of the entries of `(M ⊗ V)(W ⊗ H)`, as `(M ⊗ β)(e ⊗ E)(S₂ ⊗ S₁)(E ⊗ e^*)(ι ⊗ H)`. -/
theorem host_legs_term (bt : Matrix Gh (Gh × Eh) ℂ) (S₁ S₂ : Matrix Eh Eh ℂ) (e : Matrix (Gm × Gh) Eh ℂ)
    (eh : Matrix Eh (Gm × Gh) ℂ) (ι : Matrix (Eh × Gm) Gm ℂ) (g g' : Gm) (h₀ h₁ : Gh) :
    ∑ h : Gh, ∑ m : Gm, ((e ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((S₂ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ι)) ((g, h), m) g' *
        (bt * ((1 : Matrix Gh Gh ℂ) ⊗ₖ S₁) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ eh)) h₀ (h, (m, h₁)) =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ bt).submatrix id (Equiv.prodAssoc Gm Gh Eh) * (e ⊗ₖ (1 : Matrix Eh Eh ℂ)) *
        (S₂ ⊗ₖ S₁) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ eh) *
        (ι ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id) (g, h₀) (g', h₁) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.1, x.1)
      invFun := fun x => (x.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

/-- **The entries of `(M ⊗ V)(W ⊗ H)`**, for `W(y, x) = (e ⊗ M)(S(y, x) ⊗ M) ι` and
`V(a, y) = β (H ⊗ S(a, y))(H ⊗ e^*)`. -/
theorem host_legs_entries (bt : Matrix Gh (Gh × Eh) ℂ) (S : Xo → Xo → Matrix Eh Eh ℂ) (e : Matrix (Gm × Gh) Eh ℂ)
    (eh : Matrix Eh (Gm × Gh) ℂ) (ι : Matrix (Eh × Gm) Gm ℂ) (a x : Xo) :
    Matrix.of (fun p q : Gm × Gh => ∑ y, ∑ hh, ∑ m,
        ((e ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((S y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ι)) ((p.1, hh), m) q.1 *
        (bt * ((1 : Matrix Gh Gh ℂ) ⊗ₖ S a y) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ eh)) p.2 (hh, (m, q.2))) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ bt).submatrix id (Equiv.prodAssoc Gm Gh Eh) * (e ⊗ₖ (1 : Matrix Eh Eh ℂ)) *
        (∑ z, S z x ⊗ₖ S a z) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ eh) *
        (ι ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id := by
  ext ⟨g, h₀⟩ ⟨g', h₁⟩
  simp only [Matrix.of_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun y _ => host_legs_term bt (S a y) (S y x) e eh ι g g' h₀ h₁

/-- A cut beside the insertion: `(ι ⊗ H)(P ⊗ Q) = (E ⊗ M ⊗ Q)(ι P ⊗ H)`. -/
theorem ins_kron_cut (ι : Matrix (Eh × Gm) Gm ℂ) (P : Matrix Gm Gm ℂ) (Q : Matrix Gh Gh ℂ) :
    (ι ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id * (P ⊗ₖ Q) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ Q)) *
        ((ι * P) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id := by
  ext ⟨e₀, m, h⟩ ⟨m', h'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A map of the first factor before the insertion, beside `H`. -/
theorem ins_kron_left (A : Matrix Eh Eh ℂ) (ι : Matrix (Eh × Gm) Gm ℂ) :
    (((A ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ι) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id =
      (A ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) *
        (ι ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id := by
  ext ⟨e₀, m, h⟩ ⟨m', h'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]

end HostGeneric

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMul M sort pc
local notation "ιN" => cupIns M sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

theorem cupInsAdjH_adj : (cupInsAdjH M sort pc c)ᴴ =
    (ιN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id := by
  rw [cupInsAdjH, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one]

/-- **(64a), the insertion read through `e^*`**: `(E ⊗ 1)(E ⊗ e^*)(ι ⊗ H) = m^* e^*`, with `e = ε^* E`. -/
theorem hostIns_contract (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) :
    (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * (((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (cupInsAdjH M sort pc c)ᴴ) =
      mNᴴ * (εEᴴ * E)ᴴ := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hb : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := shoreKindCharts M) (sort := sort) [true] [false]
  have heh : (εEᴴ * E)ᴴ = εE * (Pm ⊗ₖ Qh) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, returning_host_concat]
  have he : (εEᴴ * E)ᴴ * (εEᴴ * E) = E := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  obtain ⟨-, hEEm⟩ := hostMulN_adj_cuts (c := c) hp hEh
  have hE1m : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * mNᴴ = mNᴴ := by
    rw [← hEEm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE, Matrix.one_mul]
  have h1Em : ((1 : Matrix Eh Eh ℂ) ⊗ₖ E) * mNᴴ = mNᴴ := by
    rw [← hEEm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]
  obtain ⟨K, hK⟩ : ∃ K, K = ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (cupInsAdjH M sort pc c)ᴴ := ⟨_, rfl⟩
  rw [← hK]
  -- `K e = m^*`
  have hKe : K * (εEᴴ * E) = mNᴴ := by
    rw [hK, Matrix.mul_assoc, ← hostMulN_adj_ins hp hQi hPi hEh, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, he, h1Em]
  -- `K` absorbs the balance
  have hBH : (cupInsAdjH M sort pc c)ᴴ * balanceWith sort rM lH =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ balanceWith sort rM lH) * (cupInsAdjH M sort pc c)ᴴ := by
    have h := congrArg conjTranspose (cupInsAdjH_bal M sort pc c)
    have hBh : (balanceWith sort rM lH)ᴴ = balanceWith sort rM lH := by
      rw [← hb, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hBh] at h
    exact h.symm
  have heB : (εEᴴ * E)ᴴ * balanceWith sort rM lH = (εEᴴ * E)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, ← hb, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul]
  have hKB : K * balanceWith sort rM lH = K := by
    rw [hK, Matrix.mul_assoc, hBH, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, heB]
  -- `K` against the cuts
  have hKPQ : K * (Pm ⊗ₖ Qh) = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K := by
    have hQ : (εEᴴ * E)ᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Qh) = (εEᴴ * E)ᴴ := by
      rw [heh, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQi]
    rw [hK, Matrix.mul_assoc, cupInsAdjH_adj, ins_kron_cut, ← cupIns_cut hQi hPi hQh hPh, ins_kron_left,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ,
      show ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (E ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
        (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_one],
      Matrix.mul_assoc]
  have hee : (εEᴴ * E) * (εEᴴ * E)ᴴ = balanceWith sort rM lH * (Pm ⊗ₖ Qh) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE,
      ← Matrix.mul_assoc, host_mh]
  have hX1 : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K * balanceWith sort rM lH = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K := by
    rw [Matrix.mul_assoc, hKB]
  have hX2 : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K * (Pm ⊗ₖ Qh) = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K := by
    rw [Matrix.mul_assoc, hKPQ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE, Matrix.mul_one]
  have hX3 : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K * (εEᴴ * E) = mNᴴ := by
    rw [Matrix.mul_assoc, hKe, hE1m]
  calc (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K
      = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K * ((εEᴴ * E) * (εEᴴ * E)ᴴ) := by
        rw [hee, ← Matrix.mul_assoc ((E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K), hX1, hX2]
    _ = mNᴴ * (εEᴴ * E)ᴴ := by
        rw [← Matrix.mul_assoc ((E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * K), hX3]

/-- **The entries of `(M ⊗ V)(W ⊗ H)` against the concatenation**: `ε T(a, x) = s(a, x) ε`. -/
theorem hostLegs_block (H : HostHyps pc c s) (a x : Xo) :
    εE * Matrix.of (fun p q : Gm × Gh => ∑ y, ∑ hh, ∑ m,
      hostWW pc c s y x ((p.1, hh), m) q.1 * hostVV pc c s a y p.2 (hh, (m, q.2))) = passageBlock s a x * εE := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hT := host_legs_entries (capCon M sort pc c) (passageBlock s) (εEᴴ * E) (εEᴴ * E)ᴴ ιN a x
  simp only [hostWW, hostInsW, hostVV, hostV]
  rw [hT, ← cupInsAdjH_adj]
  set HP := ∑ z, passageBlock s z x ⊗ₖ passageBlock s a z with hHP
  have hHPl : ((1 : Matrix Eh Eh ℂ) ⊗ₖ E) * HP = HP := by
    rw [hHP, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_left H.hU H.hEh hEE]
  have hHPr : HP * (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) = HP := by
    rw [hHP, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hostBlock_cut_right H.hU H.hEh hEE]
  have hprod : passageBlock s a x * mN = mN * HP := hostBlock_product H.hP a x
  have hcon := host_contract (c := c) H.hp H.hQi H.hPi
  have hcoiso := hostMulN_coiso H.hp H.hc H.h H.hQi H.hPi H.hEh
  have hD := hostIns_contract (c := c) H.hp H.hQi H.hPi H.hQh H.hPh H.hEh
  have heh : (εEᴴ * E)ᴴ = E * εE := by rw [conjTranspose_mul, conjTranspose_conjTranspose, H.hEh]
  calc εE * (((1 : Matrix Gm Gm ℂ) ⊗ₖ capCon M sort pc c).submatrix id (Equiv.prodAssoc Gm Gh Eh) *
        ((εEᴴ * E) ⊗ₖ (1 : Matrix Eh Eh ℂ)) * HP * ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) *
        (cupInsAdjH M sort pc c)ᴴ)
      = εE * ((mCapCon M sort pc c * ((εEᴴ * E) ⊗ₖ E)) * HP *
          ((E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * (((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (cupInsAdjH M sort pc c)ᴴ))) := by
        rw [show (εEᴴ * E) ⊗ₖ E = ((εEᴴ * E) ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ E) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix Eh Eh ℂ) ⊗ₖ E) HP, hHPl,
          ← Matrix.mul_assoc HP (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) _, hHPr]
        rfl
    _ = εE * (εEᴴ * E * (mN * HP) * mNᴴ * (εEᴴ * E)ᴴ) := by
        rw [hD, ← hcon]
        simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    _ = passageBlock s a x * εE := by
        rw [← hprod]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc mN mNᴴ, hcoiso, heh]
        simp only [← Matrix.mul_assoc]
        rw [hco, Matrix.one_mul]
        simp only [← Matrix.mul_assoc, hostBlock_cut_left H.hU H.hEh hEE, hostBlock_cut_right H.hU H.hEh hEE]

/-- **The host law of the lift** (Lemma 15.43(iv)): through `M ⊗_𝒩 X^♮ ⊗_𝒩 H`, `φ` followed by `ψ` is the
passage `s` of `X` through the host. -/
theorem liftHost (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hii : i * iᴴ = hostPiFull pc c s) :
    (εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ liftPsi pc c s i).submatrix (Equiv.prodAssoc Gm Gh Xo) id) *
      ((liftPhi pc c s i ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm L Gh).symm
        (Equiv.prodAssoc Xo Gm Gh).symm) =
    s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ εE) := by
  rw [Matrix.mul_assoc, liftPsi, liftPhi, host_legs_cancel, hii, hostWFull_cut H, ← Matrix.mul_assoc]
  exact host_legs_blocks _ _ εE s (hostLegs_block H)

end Shores

end SymPlGH.Paper.Section15Steps
