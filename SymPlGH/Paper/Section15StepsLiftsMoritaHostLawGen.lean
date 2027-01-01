module

public import SymPlGH.Paper.Section15StepsLiftsMoritaHostLaw
public import SymPlGH.Paper.Section15StepsLiftsMoritaLiftGen

/-!
# Section 15.11, Lemma 15.43(iv): the host law of the lift, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

* `hostIns_contractGen`: `(E ⊗ 1)(E ⊗ e^*)(ι ⊗ H) = m^* e^*`, with `e = ε^* E` and the normalised product `m`;
* `hostLegs_blockGen`: on the entries, `ε (M ⊗ V)(W ⊗ H) = s ε`;
* `liftHostGen`: **the host law** `ε (M ⊗ ψ)(φ ⊗ H) = s (X ⊗ ε)`.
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

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

variable (L : LegPlaceLaws K sort pc)

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc
local notation "ιN" => cupInsGen M K sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

theorem cupInsAdjH_adjGen : (cupInsAdjHGen M K sort pc c)ᴴ =
    (ιN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm id := by
  rw [cupInsAdjHGen, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one]

include L in
/-- **(64a), the insertion read through `e^*`**: `(E ⊗ 1)(E ⊗ e^*)(ι ⊗ H) = m^* e^*`, with `e = ε^* E`. -/
theorem hostIns_contractGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) :
    (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * (((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (cupInsAdjHGen M K sort pc c)ᴴ) =
      mNᴴ * (εEᴴ * E)ᴴ := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hb : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  have heh : (εEᴴ * E)ᴴ = εE * (Pm ⊗ₖ Qh) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, returning_host_concatGen]
  have he : (εEᴴ * E)ᴴ * (εEᴴ * E) = E := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  obtain ⟨-, hEEm⟩ := hostMulN_adj_cutsGen (c := c) hp hEh
  have hE1m : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * mNᴴ = mNᴴ := by
    rw [← hEEm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE, Matrix.one_mul]
  have h1Em : ((1 : Matrix Eh Eh ℂ) ⊗ₖ E) * mNᴴ = mNᴴ := by
    rw [← hEEm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]
  obtain ⟨Kh, hK⟩ : ∃ Kh, Kh = ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (cupInsAdjHGen M K sort pc c)ᴴ := ⟨_, rfl⟩
  rw [← hK]
  -- `Kh e = m^*`
  have hKe : Kh * (εEᴴ * E) = mNᴴ := by
    rw [hK, Matrix.mul_assoc, ← hostMulN_adj_insGen (L := L) hp hQi hPi hEh, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, he, h1Em]
  -- `Kh` absorbs the balance
  have hBH : (cupInsAdjHGen M K sort pc c)ᴴ * balanceWith sort rM lH =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ balanceWith sort rM lH) * (cupInsAdjHGen M K sort pc c)ᴴ := by
    have h := congrArg conjTranspose (cupInsAdjH_balGen (L := L) M K sort pc c)
    have hBh : (balanceWith sort rM lH)ᴴ = balanceWith sort rM lH := by
      rw [← hb, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hBh] at h
    exact h.symm
  have heB : (εEᴴ * E)ᴴ * balanceWith sort rM lH = (εEᴴ * E)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, ← hb, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul]
  have hKB : Kh * balanceWith sort rM lH = Kh := by
    rw [hK, Matrix.mul_assoc, hBH, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, heB]
  -- `Kh` against the cuts
  have hKPQ : Kh * (Pm ⊗ₖ Qh) = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh := by
    have hQ : (εEᴴ * E)ᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Qh) = (εEᴴ * E)ᴴ := by
      rw [heh, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQi]
    rw [hK, Matrix.mul_assoc, cupInsAdjH_adjGen, ins_kron_cut, ← cupIns_cutGen hQi hPi hQh hPh, ins_kron_left,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ,
      show ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (E ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
        (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_one],
      Matrix.mul_assoc]
  have hee : (εEᴴ * E) * (εEᴴ * E)ᴴ = balanceWith sort rM lH * (Pm ⊗ₖ Qh) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE,
      ← Matrix.mul_assoc, host_mhGen]
  have hX1 : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh * balanceWith sort rM lH = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh := by
    rw [Matrix.mul_assoc, hKB]
  have hX2 : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh * (Pm ⊗ₖ Qh) = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh := by
    rw [Matrix.mul_assoc, hKPQ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE, Matrix.mul_one]
  have hX3 : (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh * (εEᴴ * E) = mNᴴ := by
    rw [Matrix.mul_assoc, hKe, hE1m]
  calc (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh
      = (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh * ((εEᴴ * E) * (εEᴴ * E)ᴴ) := by
        rw [hee, ← Matrix.mul_assoc ((E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh), hX1, hX2]
    _ = mNᴴ * (εEᴴ * E)ᴴ := by
        rw [← Matrix.mul_assoc ((E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Kh), hX3]

include L in
/-- **The entries of `(M ⊗ V)(W ⊗ H)` against the concatenation**: `ε T(a, x) = s(a, x) ε`. -/
theorem hostLegs_blockGen (H : HostHypsGen K pc c s) (a x : Xo) :
    εE * Matrix.of (fun p q : Gm × Gh => ∑ y, ∑ hh, ∑ m,
      hostWWGen K pc c s y x ((p.1, hh), m) q.1 * hostVVGen K pc c s a y p.2 (hh, (m, q.2))) = passageBlock s a x * εE := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) H.hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hT := host_legs_entries (capConGen M K sort pc c) (passageBlock s) (εEᴴ * E) (εEᴴ * E)ᴴ ιN a x
  simp only [hostWWGen, hostInsWGen, hostVVGen, hostVGen]
  rw [hT, ← cupInsAdjH_adjGen]
  set HP := ∑ z, passageBlock s z x ⊗ₖ passageBlock s a z with hHP
  have hHPl : ((1 : Matrix Eh Eh ℂ) ⊗ₖ E) * HP = HP := by
    rw [hHP, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_leftGen H.hU H.hEh hEE]
  have hHPr : HP * (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) = HP := by
    rw [hHP, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hostBlock_cut_rightGen H.hU H.hEh hEE]
  have hprod : passageBlock s a x * mN = mN * HP := hostBlock_productGen H.hP a x
  have hcon := host_contractGen (L := L) (c := c) H.hp H.hQi H.hPi
  have hcoiso := hostMulN_coisoGen (L := L) H.hp H.hc H.h H.hQi H.hPi H.hEh
  have hD := hostIns_contractGen (L := L) (c := c) H.hp H.hQi H.hPi H.hQh H.hPh H.hEh
  have heh : (εEᴴ * E)ᴴ = E * εE := by rw [conjTranspose_mul, conjTranspose_conjTranspose, H.hEh]
  calc εE * (((1 : Matrix Gm Gm ℂ) ⊗ₖ capConGen M K sort pc c).submatrix id (Equiv.prodAssoc Gm Gh Eh) *
        ((εEᴴ * E) ⊗ₖ (1 : Matrix Eh Eh ℂ)) * HP * ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) *
        (cupInsAdjHGen M K sort pc c)ᴴ)
      = εE * ((mCapConGen M K sort pc c * ((εEᴴ * E) ⊗ₖ E)) * HP *
          ((E ⊗ₖ (1 : Matrix Eh Eh ℂ)) * (((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (cupInsAdjHGen M K sort pc c)ᴴ))) := by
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
        simp only [← Matrix.mul_assoc, hostBlock_cut_leftGen H.hU H.hEh hEE, hostBlock_cut_rightGen H.hU H.hEh hEE]

include L in
/-- **The host law of the lift** (Lemma 15.43(iv)): through `M ⊗_𝒩 X^♮ ⊗_𝒩 H`, `φ` followed by `ψ` is the
passage `s` of `X` through the host. -/
theorem liftHostGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hii : i * iᴴ = hostPiFullGen K pc c s) :
    (εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ liftPsiGen K pc c s i).submatrix (Equiv.prodAssoc Gm Gh Xo) id) *
      ((liftPhiGen K pc c s i ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Lw Gh).symm
        (Equiv.prodAssoc Xo Gm Gh).symm) =
    s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ εE) := by
  rw [Matrix.mul_assoc, liftPsiGen, liftPhiGen, host_legs_cancel, hii, hostWFull_cutGen (L := L) H, ← Matrix.mul_assoc]
  exact host_legs_blocks _ _ εE s (hostLegs_blockGen (L := L) H)

end Shores

end SymPlGH.Paper.Section15Steps
