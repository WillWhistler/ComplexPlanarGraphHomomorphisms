module

public import SymPlGH.Paper.Section15StepsLiftsMoritaBlocks

/-!
# Section 15.11, Lemma 15.43(iv): the projection `Π` and the two legs `W`, `V` of the lift

With `e = ε^* E : E → M ⊗ H`, `W(y, x) = (e ⊗ M) w(y, x) : M → M ⊗ H ⊗ M` and `V(y, x) = v(y, x)(H ⊗ e^*)`:

* `mcap_interchange`: `(M ⊗ β ⊗ M)(M ⊗ H ⊗ w) = M ⊗ Π`, reassociated;
* `hostWW_mixed`: **(64d)** `∑_x W(y, x) W(y', x)^* = (M ⊗ Π(y, y'))(e e^* ⊗ M)`;
* `hostVV_mixed`: **(64d)** `∑_y V(y, x)^* V(y, x') = (Π(x, x') ⊗ H)(H ⊗ e e^*)`;
* `hostPiFull`: the projection `Π` on `X ⊗ H ⊗ M`; `hostPiFull_herm`, `hostPiFull_idem`.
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

section Reassoc5

variable {A H E Mx : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]
  [Fintype Mx] [DecidableEq Mx]

theorem mcap_interchange (B : Matrix H (H × E) ℂ) (Wm : Matrix (E × Mx) Mx ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ B).submatrix id (Equiv.prodAssoc A H E) ⊗ₖ (1 : Matrix Mx Mx ℂ)) *
        ((1 : Matrix (A × H) (A × H) ℂ) ⊗ₖ Wm).submatrix (Equiv.prodAssoc (A × H) E Mx) id =
      ((1 : Matrix A A ℂ) ⊗ₖ ((B ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ Wm))).submatrix (Equiv.prodAssoc A H Mx) (Equiv.prodAssoc A H Mx) := by
  ext ⟨⟨a, h⟩, m⟩ ⟨⟨a', h'⟩, m'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul, Prod.mk.injEq, ite_and]
  done


local macro "entry_simp'" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.submatrix_apply, id,
  Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
  Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
  Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
  Finset.sum_mul])

theorem one_kron_mul_sub_kron {G' : Type} [Fintype G'] [DecidableEq G'] (A : Matrix G' E ℂ) (B : Matrix H (H × E) ℂ)
    (C' : Matrix E E ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ A) * (B ⊗ₖ C').submatrix id (Equiv.prodAssoc H E E).symm =
      (B ⊗ₖ (A * C')).submatrix id (Equiv.prodAssoc H E E).symm := by
  ext ⟨h, g⟩ ⟨h', e, e'⟩
  entry_simp'
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem kron_sub_split {G' : Type} [Fintype G'] [DecidableEq G'] (B : Matrix H (H × E) ℂ) (A : Matrix G' E ℂ) :
    (B ⊗ₖ A).submatrix id (Equiv.prodAssoc H E E).symm =
      (B ⊗ₖ (1 : Matrix G' G' ℂ)).submatrix id (Equiv.prodAssoc H E G').symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ A)) := by
  ext ⟨h, g⟩ ⟨h', e, e'⟩
  entry_simp'

theorem v_ins_interchange {H' : Type} [Fintype H'] [DecidableEq H'] (B : Matrix H (H × E) ℂ)
    (I : Matrix (E × Mx) Mx ℂ) :
    (B ⊗ₖ (1 : Matrix (Mx × H') (Mx × H') ℂ)).submatrix id (Equiv.prodAssoc H E (Mx × H')).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ (I ⊗ₖ (1 : Matrix H' H' ℂ)).submatrix (Equiv.prodAssoc E Mx H').symm id) =
      (((B ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm * ((1 : Matrix H H ℂ) ⊗ₖ I)) ⊗ₖ
        (1 : Matrix H' H' ℂ)).submatrix (Equiv.prodAssoc H Mx H').symm (Equiv.prodAssoc H Mx H').symm := by
  ext ⟨h, m, h₁⟩ ⟨h', m', h₁'⟩
  entry_simp'
  by_cases hh : h₁ = h₁' <;> simp [hh]


theorem kron_one_interchange (L₀ : Matrix H H ℂ) (Wm : Matrix (E × Mx) Mx ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ Wm) * (L₀ ⊗ₖ (1 : Matrix Mx Mx ℂ)) =
      (L₀ ⊗ₖ (1 : Matrix (E × Mx) (E × Mx) ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ Wm) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

theorem kron_one_sub_left (B : Matrix H (H × E) ℂ) (L₀ : Matrix H H ℂ) :
    (B ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm *
        (L₀ ⊗ₖ (1 : Matrix (E × Mx) (E × Mx) ℂ)) =
      ((B * (L₀ ⊗ₖ (1 : Matrix E E ℂ))) ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm := by
  ext ⟨h, m⟩ ⟨h', e, m'⟩
  entry_simp'

theorem one_kron_sub_right (V₀ : Matrix H (H × E) ℂ) (R₀ : Matrix Mx Mx ℂ) :
    (V₀ ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ R₀)) =
      ((1 : Matrix H H ℂ) ⊗ₖ R₀) * (V₀ ⊗ₖ (1 : Matrix Mx Mx ℂ)).submatrix id (Equiv.prodAssoc H E Mx).symm := by
  ext ⟨h, m⟩ ⟨h', e, m'⟩
  entry_simp'
  simp only [mul_assoc, mul_comm, mul_left_comm]

end Reassoc5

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
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMul M sort pc
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ιN" => cupIns M sort pc c
local notation "βN" => capCon M sort pc c
local notation "eE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl ᴴ *
  returning (shoreKindCharts M) sort pc (padded [])

variable (pc c) in
/-- `W(y, x) = (e ⊗ M) w(y, x) : M → (M ⊗ H) ⊗ M`. -/
def hostWW (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix ((Gm × Gh) × Gm) Gm ℂ :=
  ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsW pc c s y x

/-- **(64d), the first leg**: `∑_x W(y, x) W(y', x)^* = (M ⊗ Π(y, y'))(e e^* ⊗ M)`. -/
theorem hostWW_mixed (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y y' : Xo) :
    ∑ x, hostWW pc c s y x * (hostWW pc c s y' x)ᴴ =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPi pc c s y y').submatrix (Equiv.prodAssoc Gm Gh Gm) (Equiv.prodAssoc Gm Gh Gm) *
        (((εEᴴ * E) * (εEᴴ * E)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hEe : E * (εEᴴ * E)ᴴ = (εEᴴ * E)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, ← Matrix.mul_assoc, hEE]
  have hc : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (εEᴴ * E * hostMul M sort pc) =
      mCapCon M sort pc c * ((εEᴴ * E) ⊗ₖ E) := host_contract (c := c) hp hQi hPi
  have h1 : ∑ x, hostWW pc c s y x * (hostWW pc c s y' x)ᴴ =
      ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (∑ x, hostInsW pc c s y x * (hostInsW pc c s y' x)ᴴ) *
        ((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [hostWW, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_assoc]
  rw [h1, hostW_mixed hU hP hp hQi hPi hQh hPh hEh]
  have h2 : ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y y').submatrix (Equiv.prodAssoc Eh Eh Gm) id *
        (E ⊗ₖ (1 : Matrix Gm Gm ℂ))) * ((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (mCapCon M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (((εEᴴ * E) ⊗ₖ E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsW pc c s y y').submatrix (Equiv.prodAssoc Eh Eh Gm) id *
          ((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul (εEᴴ * E) mN, Matrix.mul_one, Matrix.mul_smul, hc,
      show (mCapCon M sort pc c * ((εEᴴ * E) ⊗ₖ E)) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (mCapCon M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (((εEᴴ * E) ⊗ₖ E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc _ (E ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul E (εEᴴ * E)ᴴ, hEe,
      Matrix.mul_one]
  rw [h2, Matrix.mul_assoc (mCapCon M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)), kron_kron_one_mul_sub,
    hostW_Ecut hU hEh hEE,
    show (εEᴴ * E) ⊗ₖ hostInsW pc c s y y' =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ hostInsW pc c s y y') * ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, ← Matrix.mul_assoc,
    mCapCon, mcap_interchange, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rfl

variable (pc c) in
/-- `V(y, x) = v(y, x)(H ⊗ e^*) : H ⊗ (M ⊗ H) → H`. -/
def hostVV (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix Gh (Gh × (Gm × Gh)) ℂ :=
  hostV pc c s y x * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ)

/-- (64a) in adjoint form: `(E ⊗ e) m^* = (ι ⊗ H) e`. -/
theorem hostMulN_adj_ins (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hEh : Eᴴ = E) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)) * mNᴴ = (cupInsAdjH M sort pc c)ᴴ * (εEᴴ * E) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  obtain ⟨-, hEEm⟩ := hostMulN_adj_cuts (c := c) hp hEh
  have h := congrArg conjTranspose (host_split_adj (c := c) hQi hPi)
  simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_kronecker, hEh] at h
  rw [← hEEm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc _ E E, hEE,
    conjTranspose_smul, Matrix.mul_smul]
  exact h

/-- **(64d), the second leg**: `∑_y V(y, x)^* V(y, x') = (Π(x, x') ⊗ H)(H ⊗ e e^*)`. -/
theorem hostVV_mixed (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hEh : Eᴴ = E) (x x' : Xo) :
    ∑ y, (hostVV pc c s y x)ᴴ * hostVV pc c s y x' =
      (hostPi pc c s x x' ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gh Gm Gh).symm
          (Equiv.prodAssoc Gh Gm Gh).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((εEᴴ * E) * (εEᴴ * E)ᴴ)) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have heE : εEᴴ * E * E = εEᴴ * E := by rw [Matrix.mul_assoc, hEE]
  have h1 : ∑ y, (hostVV pc c s y x)ᴴ * hostVV pc c s y x' = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)) *
      (∑ y, (hostV pc c s y x)ᴴ * hostV pc c s y x') * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) := by
    simp only [hostVV, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [h1, hostV_mixed hU hP hp hQi hPi hQh hEh, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)),
    one_kron_mul_sub_kron, heE, kron_sub_split, Matrix.mul_assoc, Matrix.mul_assoc,
    show ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E))) * (((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)) * mNᴴ * (εEᴴ * E)ᴴ) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_assoc],
    hostMulN_adj_ins hp hQi hPi hEh,
    show (1 : Matrix Gh Gh ℂ) ⊗ₖ ((cupInsAdjH M sort pc c)ᴴ * (εEᴴ * E) * (εEᴴ * E)ᴴ) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (cupInsAdjH M sort pc c)ᴴ) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((εEᴴ * E) * (εEᴴ * E)ᴴ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc],
    ← Matrix.mul_assoc, cupInsAdjH, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose,
    v_ins_interchange, hostPi_eq_v]

theorem hostWW_gram (hU : HostUnitary M sort pc s) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hc : 0 < c)
    (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (x x' : Xo) :
    ∑ y, (hostWW pc c s y x)ᴴ * hostWW pc c s y x' = if x = x' then Pm else 0 := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have he : (εEᴴ * E)ᴴ * (εEᴴ * E) = E := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  have e : ∀ y, (hostWW pc c s y x)ᴴ * hostWW pc c s y x' = (hostInsW pc c s y x)ᴴ * hostInsW pc c s y x' := by
    intro y
    rw [hostWW, hostWW, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (((εEᴴ * E)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, he,
      hostW_Ecut hU hEh hEE]
  simp only [e]
  exact hostW_iso hU hc h hQi hPi hQh hPh x x'

theorem hostVV_gram (hU : HostUnitary M sort pc s) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hc : 0 < c)
    (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) (a a' : Xo) :
    ∑ x, hostVV pc c s a x * (hostVV pc c s a' x)ᴴ = if a = a' then Qh else 0 := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have he : (εEᴴ * E)ᴴ * (εEᴴ * E) = E := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  have hvE : ∀ x, hostV pc c s a x * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) = hostV pc c s a x := fun x => by
    rw [hostV, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_right hU hEh hEE]
  have e : ∀ x, hostVV pc c s a x * (hostVV pc c s a' x)ᴴ =
      βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock s a x * (passageBlock s a' x)ᴴ)) * βNᴴ := by
    intro x
    rw [hostVV, hostVV, conjTranspose_mul (hostV pc c s a' x), conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, he, ← Matrix.mul_assoc, hvE, hostV, hostV,
      conjTranspose_mul βN, conjTranspose_kronecker,
      conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s a x),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  simp only [e, ← Matrix.mul_sum, ← Matrix.sum_mul, ← kron_sum_factor_right, hostBlock_sum_adj hU]
  split_ifs
  · rw [← capCon_gram hc h hQi hPi, Matrix.mul_assoc]
  · rw [Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem hostPi_left (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostPi pc c s y x * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostPi pc c s y x := by
  rw [hostPi, Matrix.mul_assoc, kron_one_interchange, ← Matrix.mul_assoc, kron_one_sub_left,
    capCon_left M sort pc c η, ← Matrix.mul_assoc,
    show (adjLeft (Y := strType q [false]) (shoreFamily M) sort η * βN) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        (βN ⊗ₖ (1 : Matrix Gm Gm ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]

theorem hostPi_right (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostPi pc c s y x * ((1 : Matrix Gh Gh ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η) *
        hostPi pc c s y x := by
  rw [hostPi_eq_v, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, cupIns_right M sort pc c η,
    show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Eh Eh ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η) * ιN)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η)) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ιN) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, one_kron_sub_right, Matrix.mul_assoc]

theorem hostPi_Qcut (hU : HostUnitary M sort pc s) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostPi pc c s y x = hostPi pc c s y x := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hβ : ∀ B : Matrix Gh (Gh × Eh) ℂ, (Qh * B) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (B ⊗ₖ (1 : Matrix Gm Gm ℂ)) := fun B => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hostPi, ← hostW_Ecut hU hEh hEE y x, kron_one_sub_mul_cut', capCon_cut hQi hPi, hβ,
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one]

theorem hostWW_right (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostWW pc c s y x * adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η) * hostWW pc c s y x := by
  set R := adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η
  have h1 : (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ R) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ R) * (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ R) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ R) * ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hostWW, hostInsW, Matrix.mul_assoc, Matrix.mul_assoc, cupIns_right M sort pc c η,
    ← Matrix.mul_assoc (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)), h1, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)), h2]
  simp only [Matrix.mul_assoc]

theorem hostVV_left (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostVV pc c s y x * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      adjLeft (Y := strType q [false]) (shoreFamily M) sort η * hostVV pc c s y x := by
  set L₀ := adjLeft (Y := strType q [false]) (shoreFamily M) sort η
  have h1 : ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (L₀ ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      (L₀ ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x) * (L₀ ⊗ₖ (1 : Matrix Eh Eh ℂ)) =
      (L₀ ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hostVV, hostV, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc βN, h2, ← Matrix.mul_assoc βN,
    capCon_left M sort pc c η]
  simp only [Matrix.mul_assoc]
  rfl

end Shores

end SymPlGH.Paper.Section15Steps
