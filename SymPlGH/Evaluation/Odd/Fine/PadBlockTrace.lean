module

public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices

/-!
# The trace of a padded block of a map living over one pin (Lemma 15.16, Lemma 15.17)

Lemma 15.16, Lemma 15.17 (the left tensor rule moves the pin
through the passage of the letters on the left), Lemma 15.17 (the pads `S = eW`, `Sᵛ = Wᵛe` of the matching cut).

For magic passages `c_V`, `c_w`, `c_D` of the letters `V`, `w`, `D` and the block
`u = Σ_(H,K) (c_V(K,p) ⊗ c_w(H,K)) ⊗ c_D(p,H)` at `(p, p)` of the passage of `V w D`, and a pin-diagonal `g` on `w`
vanishing off the rows over `p`, with its block at `p` fixed by `c_w(p,p)ᴴ c_w(p,p)` on the left:

* `cableBlock_conj_mul_self`: `uᴴ u = u`;
* **`trace_padBlock_onePin`**: `tr (uᴴ u ((Σ_x c_V(x,p) ⊗ g_x) ⊗ 1)) = tr c_V(p,p) · tr c_D(p,p) · tr g_p`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {ZV Zw ZD : Type} [Fintype ZV] [DecidableEq ZV] [Fintype Zw]
  [DecidableEq Zw] [Fintype ZD] [DecidableEq ZD]

/-- The block at `(p, p)` of the cabled passage of three letters, from the blocks of the letters. -/
abbrev cableBlock3 (cV : Matrix (ZV × X) (X × ZV) ℂ) (cw : Matrix (Zw × X) (X × Zw) ℂ)
    (cD : Matrix (ZD × X) (X × ZD) ℂ) (p : X) : Matrix ((ZV × Zw) × ZD) ((ZV × Zw) × ZD) ℂ :=
  ∑ H : X, ∑ K : X, (passageBlock cV K p ⊗ₖ passageBlock cw H K) ⊗ₖ passageBlock cD p H

/-- **The cabled block of three magic passages is an orthogonal projection**: `uᴴ u = u`. -/
theorem cableBlock_conj_mul_self {cV : Matrix (ZV × X) (X × ZV) ℂ} {cw : Matrix (Zw × X) (X × Zw) ℂ}
    {cD : Matrix (ZD × X) (X × ZD) ℂ} (hV : CheckerboardBlockProjections cV) (hw : CheckerboardBlockProjections cw)
    (hD : CheckerboardBlockProjections cD) (p : X) :
    (cableBlock3 cV cw cD p)ᴴ * cableBlock3 cV cw cD p = cableBlock3 cV cw cD p := by
  have hH : (cableBlock3 cV cw cD p)ᴴ = cableBlock3 cV cw cD p := by
    simp only [cableBlock3, conjTranspose_sum, conjTranspose_kronecker, (hV.hermitian _ _).eq,
      (hw.hermitian _ _).eq, (hD.hermitian _ _).eq]
  rw [hH]
  simp only [cableBlock3, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.sum_eq_single H (fun H' _ h => by
      refine Finset.sum_eq_zero fun K' _ => ?_
      rw [← mul_kronecker_mul, hD.rowProduct p H' H, ite_eq_right h, kronecker_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single K (fun K' _ h => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, hV.columnProduct p K' K, ite_eq_right h,
        zero_kronecker, zero_kronecker])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hV.columnProduct p K K, ite_eq_left rfl,
    hw.columnProduct K H H, ite_eq_left rfl, hD.rowProduct p H H, ite_eq_left rfl]

/-- **The trace of the padded block of a map over one pin** (Lemma 15.16, Lemma 15.17): for magic passages and a
pin-diagonal `g` vanishing off the rows over `p`, with `c_w(p,p)ᴴ c_w(p,p) g_p = g_p`,
`tr (uᴴ u ((Σ_x c_V(x,p) ⊗ g_x) ⊗ 1)) = tr c_V(p,p) · tr c_D(p,p) · tr g_p`. -/
theorem trace_padBlock_onePin {cV : Matrix (ZV × X) (X × ZV) ℂ} {cw : Matrix (Zw × X) (X × Zw) ℂ}
    {cD : Matrix (ZD × X) (X × ZD) ℂ} (hV : CheckerboardBlockProjections cV) (hw : CheckerboardBlockProjections cw)
    (hD : CheckerboardBlockProjections cD) (p : X) {g : Matrix (X × Zw) (X × Zw) ℂ}
    (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0) (hrow : ∀ x a j, x ≠ p → g (x, a) j = 0)
    (hfix : (passageBlock cw p p)ᴴ * passageBlock cw p p * pointBlock p g = pointBlock p g) :
    ((cableBlock3 cV cw cD p)ᴴ * cableBlock3 cV cw cD p *
        (pointBlock p (ltensorMat cV g) ⊗ₖ (1 : Matrix ZD ZD ℂ))).trace =
      (passageBlock cV p p).trace * (passageBlock cD p p).trace * (pointBlock p g).trace := by
  have hgx : ∀ x, x ≠ p → pointBlock x g = 0 := fun x hx => by
    ext a b
    rw [pointBlock_apply, hrow x a _ hx, Matrix.zero_apply]
  have hB : pointBlock p (ltensorMat cV g) = passageBlock cV p p ⊗ₖ pointBlock p g := by
    rw [pointBlock_ltensorMat_of_magic hV hg, Finset.sum_eq_single p (fun x _ h => by
        rw [hgx x h, kronecker_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  have hq : passageBlock cw p p * pointBlock p g = pointBlock p g := by
    have e := hfix
    rw [(hw.hermitian p p).eq, hw.columnProduct p p p, ite_eq_left rfl] at e
    exact e
  rw [cableBlock_conj_mul_self hV hw hD p, hB]
  simp only [cableBlock3, Matrix.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_eq_single p (fun H _ h => by
      refine Finset.sum_eq_zero fun K _ => ?_
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, hV.columnProduct p K p]
      split_ifs with hK
      · rw [hK, Matrix.trace_kronecker, Matrix.trace_kronecker, ← hq, ← Matrix.mul_assoc,
          hw.columnProduct p H p, ite_eq_right h, Matrix.zero_mul, Matrix.trace_zero, mul_zero, zero_mul]
      · rw [zero_kronecker, zero_kronecker, Matrix.trace_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single p (fun K _ h => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, hV.columnProduct p K p, ite_eq_right h, zero_kronecker,
        zero_kronecker, Matrix.trace_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hV.columnProduct p p p, ite_eq_left rfl, Matrix.trace_kronecker,
    Matrix.trace_kronecker, hq, Matrix.mul_one]
  ring

variable {ZA : Type} [Fintype ZA] [DecidableEq ZA]

/-- **The trace of the padded block of a map over one pin, whiskered on the right by a word `A`**
(Lemma 15.16, Lemma 15.17): for magic passages, `c_(wA)(H,K) = Σ_L c_w(L,K) ⊗ c_A(H,L)`, a
pin-diagonal `g` vanishing off the rows over
`p` with `c_w(p,p)ᴴ c_w(p,p) g_p = g_p`, and any `K_A`,
`tr (uᴴ u ((Σ_τ c_V(τ,p) ⊗ ((Σ_σ c_w(σ,τ) ⊗ K_σ) (g_τ ⊗ 1))) ⊗ 1)) =
  tr c_V(p,p) · (Σ_H tr (c_A(H,p) K_p) · tr c_D(p,H)) · tr g_p`. -/
theorem trace_padBlock_whiskerRight_onePin {cV : Matrix (ZV × X) (X × ZV) ℂ} {cw : Matrix (Zw × X) (X × Zw) ℂ}
    {cA : Matrix (ZA × X) (X × ZA) ℂ} {cwA : Matrix ((Zw × ZA) × X) (X × (Zw × ZA)) ℂ}
    {cD : Matrix (ZD × X) (X × ZD) ℂ} (hV : CheckerboardBlockProjections cV) (hw : CheckerboardBlockProjections cw)
    (hwA : CheckerboardBlockProjections cwA) (hD : CheckerboardBlockProjections cD)
    (hcab : ∀ H K : X, passageBlock cwA H K = ∑ L : X, passageBlock cw L K ⊗ₖ passageBlock cA H L) (p : X)
    {g : Matrix (X × Zw) (X × Zw) ℂ} (hrow : ∀ x a j, x ≠ p → g (x, a) j = 0)
    (hfix : (passageBlock cw p p)ᴴ * passageBlock cw p p * pointBlock p g = pointBlock p g)
    (KA : Matrix (X × ZA) (X × ZA) ℂ) :
    ((cableBlock3 cV cwA cD p)ᴴ * cableBlock3 cV cwA cD p *
        ((∑ τ : X, passageBlock cV τ p ⊗ₖ ((∑ σ : X, passageBlock cw σ τ ⊗ₖ pointBlock σ KA) *
          (pointBlock τ g ⊗ₖ (1 : Matrix ZA ZA ℂ)))) ⊗ₖ (1 : Matrix ZD ZD ℂ))).trace =
      (passageBlock cV p p).trace *
        (∑ H : X, (passageBlock cA H p * pointBlock p KA).trace * (passageBlock cD p H).trace) *
        (pointBlock p g).trace := by
  have hgx : ∀ x, x ≠ p → pointBlock x g = 0 := fun x hx => by
    ext a b
    rw [pointBlock_apply, hrow x a _ hx, Matrix.zero_apply]
  have hq : passageBlock cw p p * pointBlock p g = pointBlock p g := by
    have e := hfix
    rw [(hw.hermitian p p).eq, hw.columnProduct p p p, ite_eq_left rfl] at e
    exact e
  have hX : (∑ σ : X, passageBlock cw σ p ⊗ₖ pointBlock σ KA) * (pointBlock p g ⊗ₖ (1 : Matrix ZA ZA ℂ)) =
      pointBlock p g ⊗ₖ pointBlock p KA := by
    rw [Matrix.sum_mul, Finset.sum_eq_single p (fun σ _ h => by
        rw [← mul_kronecker_mul, ← hq, ← Matrix.mul_assoc, hw.columnProduct p σ p, ite_eq_right h, Matrix.zero_mul,
          zero_kronecker]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [← mul_kronecker_mul, hq, Matrix.mul_one]
  have hS : (∑ τ : X, passageBlock cV τ p ⊗ₖ ((∑ σ : X, passageBlock cw σ τ ⊗ₖ pointBlock σ KA) *
      (pointBlock τ g ⊗ₖ (1 : Matrix ZA ZA ℂ)))) = passageBlock cV p p ⊗ₖ (pointBlock p g ⊗ₖ pointBlock p KA) := by
    rw [Finset.sum_eq_single p (fun τ _ h => by
        rw [hgx τ h, zero_kronecker, Matrix.mul_zero, kronecker_zero]) (fun h => absurd (Finset.mem_univ _) h), hX]
  have hC : ∀ H, passageBlock cwA H p * (pointBlock p g ⊗ₖ pointBlock p KA) =
      pointBlock p g ⊗ₖ (passageBlock cA H p * pointBlock p KA) := by
    intro H
    rw [hcab, Matrix.sum_mul, Finset.sum_eq_single p (fun L _ h => by
        rw [← mul_kronecker_mul, ← hq, ← Matrix.mul_assoc, hw.columnProduct p L p, ite_eq_right h, Matrix.zero_mul,
          zero_kronecker]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [← mul_kronecker_mul, hq]
  rw [cableBlock_conj_mul_self hV hwA hD p, hS]
  simp only [cableBlock3, Matrix.sum_mul, Matrix.trace_sum]
  refine (Finset.sum_congr rfl fun H _ => ?_).trans (by rw [Finset.mul_sum, Finset.sum_mul])
  rw [Finset.sum_eq_single p (fun K _ h => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, hV.columnProduct p K p, ite_eq_right h, zero_kronecker,
        zero_kronecker, Matrix.trace_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hV.columnProduct p p p, ite_eq_left rfl, hC, Matrix.trace_kronecker,
    Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.mul_one]
  ring

/-- **The trace of the padded block of a tensor product of two maps over one pin** (Lemma 15.16, Lemma 15.17): as
`trace_padBlock_whiskerRight_onePin`, with the second map `K` also fixed by `c_A(p,p)ᴴ c_A(p,p)` on its block at `p`:
`tr (uᴴ u ((Σ_τ c_V(τ,p) ⊗ ((Σ_σ c_w(σ,τ) ⊗ K_σ) (g_τ ⊗ 1))) ⊗ 1)) = tr c_V(p,p) · tr c_D(p,p) · tr K_p · tr g_p`. -/
theorem trace_padBlock_tensor_onePin {cV : Matrix (ZV × X) (X × ZV) ℂ} {cw : Matrix (Zw × X) (X × Zw) ℂ}
    {cA : Matrix (ZA × X) (X × ZA) ℂ} {cwA : Matrix ((Zw × ZA) × X) (X × (Zw × ZA)) ℂ}
    {cD : Matrix (ZD × X) (X × ZD) ℂ} (hV : CheckerboardBlockProjections cV) (hw : CheckerboardBlockProjections cw)
    (hA : CheckerboardBlockProjections cA) (hwA : CheckerboardBlockProjections cwA)
    (hD : CheckerboardBlockProjections cD)
    (hcab : ∀ H K : X, passageBlock cwA H K = ∑ L : X, passageBlock cw L K ⊗ₖ passageBlock cA H L) (p : X)
    {g : Matrix (X × Zw) (X × Zw) ℂ} (hrow : ∀ x a j, x ≠ p → g (x, a) j = 0)
    (hfix : (passageBlock cw p p)ᴴ * passageBlock cw p p * pointBlock p g = pointBlock p g)
    {KA : Matrix (X × ZA) (X × ZA) ℂ}
    (hfixA : (passageBlock cA p p)ᴴ * passageBlock cA p p * pointBlock p KA = pointBlock p KA) :
    ((cableBlock3 cV cwA cD p)ᴴ * cableBlock3 cV cwA cD p *
        ((∑ τ : X, passageBlock cV τ p ⊗ₖ ((∑ σ : X, passageBlock cw σ τ ⊗ₖ pointBlock σ KA) *
          (pointBlock τ g ⊗ₖ (1 : Matrix ZA ZA ℂ)))) ⊗ₖ (1 : Matrix ZD ZD ℂ))).trace =
      (passageBlock cV p p).trace * (passageBlock cD p p).trace * (pointBlock p KA).trace *
        (pointBlock p g).trace := by
  have hqA : passageBlock cA p p * pointBlock p KA = pointBlock p KA := by
    have e := hfixA
    rw [(hA.hermitian p p).eq, hA.columnProduct p p p, ite_eq_left rfl] at e
    exact e
  have hs : (∑ H : X, (passageBlock cA H p * pointBlock p KA).trace * (passageBlock cD p H).trace) =
      (pointBlock p KA).trace * (passageBlock cD p p).trace := by
    rw [Finset.sum_eq_single p (fun H _ h => by
        rw [← hqA, ← Matrix.mul_assoc, hA.columnProduct p H p, ite_eq_right h, Matrix.zero_mul, Matrix.trace_zero,
          zero_mul]) (fun h => absurd (Finset.mem_univ _) h), hqA]
  rw [trace_padBlock_whiskerRight_onePin hV hw hwA hD hcab p hrow hfix KA, hs]
  ring

end SymPlGH.Evaluation.Odd.Fine
