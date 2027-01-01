module

public import SymPlGH.Paper.Section15StepsLiftsMorita
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43: the cap of the leg as a map of bimodules, for charts with either leg

The statements of `Section15StepsLiftsMorita` for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`): the cap `ev : H ⊗ M → 𝒩` of the leg is a map of bimodules that balances the middle,
`ev (l(η) ⊗ 1) = L_η ev`, `ev (1 ⊗ r(η)) = R_η ev`, `ev (r(η) ⊗ 1) = ev (1 ⊗ l(η))`; it is cut by the legs,
`ev (Q ⊗ P) = ev`; the string `V Vᵛ` returning to the place is the concatenation of the two cut legs,
`E ε = ε (P ⊗ Q)`.

* `cupMap_conj_adjRightGen`: the cap of `Vᵛ V` commutes with the right action.
* `legCap_leftGen`, `legCap_rightGen`, `legCap_balanceGen`, `legCap_cutGen`.
* `returning_host_concatGen`: `E ε_{V,Vᵛ} = ε_{V,Vᵛ} (P ⊗ Q)`.
* `normCap_coisoGen`: the normalised cap is a coisometry.

Paper: Lemma 15.43; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)

local notation "Fo" => shoreFamily M
local notation "G" => CodeFamily.Tup (shoreFamily M) sort

variable (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (L : LegPlaceLaws K sort pc)

include L in
/-- The cap of `Vᵛ V` commutes with the right action: `cup^* r_{Vᵛ V}(η) = R_η cup^*`. -/
theorem cupMap_conj_adjRightGen (η : G → ℂ) :
    (cupMap Fo (q := q) sort)ᴴ * adjRight Fo sort (K.strCarrier [false, true]) η =
      listRight Fo sort η * (cupMap Fo (q := q) sort)ᴴ := by
  have h := adjRight_carrierHom sort _ _ _ L.legCap_hom η
  rw [show adjRight Fo sort (K.strCarrier []) η = listRight Fo sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)
    from adjRight_unitC sort η] at h
  rw [cupMap_conj_eq]
  set X : Matrix (G × Unit) (G × strType q [false, true]) ℂ := (1 : Matrix G G ℂ) ⊗ₖ legCapVec q with hX
  have e1 : X.submatrix (fun g : G => (g, ())) id * adjRight Fo sort (K.strCarrier [false, true]) η =
      (X * adjRight Fo sort (K.strCarrier [false, true]) η).submatrix (fun g : G => (g, ())) id := by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  have h' : X * adjRight Fo sort (K.strCarrier [false, true]) η =
      (listRight Fo sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)) * X := h
  rw [e1, h']
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Fintype.sum_unique, Matrix.one_apply_eq, mul_one]


include L in
/-- **The cap is right linear**: `ev (1 ⊗ r(η)) = R_η ev`. -/
theorem legCap_rightGen (η : G → ℂ) :
    (legCap K sort pc) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjRight Fo sort (K.strCarrier [true]) η) = listRight Fo sort η * (legCap K sort pc) := by
  have hc : ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjRight Fo sort (K.strCarrier [true]) η) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        adjRight Fo sort (K.strCarrier [true]) η) * ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legMs,
      adjLeft_adjRight_comm]
  unfold legCap
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, Matrix.mul_assoc (cupMap Fo (q := q) sort)ᴴ,
    strConcat_single_adjRight, ← Matrix.mul_assoc, cupMap_conj_adjRightGen M K sort pc L]
  simp only [Matrix.mul_assoc]

/-- **The cap is left linear**: `ev (l(η) ⊗ 1) = L_η ev`. -/
theorem legCap_leftGen (η : G → ℂ) :
    (legCap K sort pc) * (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) = listLeft Fo sort η * (legCap K sort pc) := by
  have hc : ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) * (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legHs,
      adjLeft_adjRight_comm]
  have hl : strConcatTo K sort [false] [true] [false, true] rfl *
      (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      adjLeft (Y := strType q [false, true]) Fo sort η *
        strConcatTo K sort [false] [true] [false, true] rfl := by
    have h := strConcat_adjLeft (K := K) (sort := sort) [false] [true] η
    exact h
  unfold legCap
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, Matrix.mul_assoc (cupMap Fo (q := q) sort)ᴴ, hl,
    ← Matrix.mul_assoc, cupMap_conj_adjLeft]
  simp only [Matrix.mul_assoc]

/-- **The cap balances the middle**: `ev (r(η) ⊗ 1) = ev (1 ⊗ l(η))`, at a central place. -/
theorem legCap_balanceGen (hy : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc) (η : G → ℂ) :
    (legCap K sort pc) * (adjRight Fo sort (K.strCarrier [false]) η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
    (legCap K sort pc) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjLeft (Y := strType q [true]) Fo sort η) := by
  have hr := isRightActionOf_adjRight (Y := strType q [false]) (sort := sort) (K.strCarrier [false])
  have hl := isLeftActionOf_adjLeft (Y := strType q [true]) (sort := sort) (F := Fo)
  have hQ : (legHs K sort pc) * adjRight Fo sort (K.strCarrier [false]) η =
      adjRight Fo sort (K.strCarrier [false]) η * (legHs K sort pc) := by
    rw [legHs, ← hr.mul, ← hr.mul, hy]
  have hP : (legMs (q := q) sort pc) * adjLeft (Y := strType q [true]) Fo sort η = adjLeft Fo sort η * (legMs (q := q) sort pc) := by
    rw [legMs, ← hl.mul, ← hl.mul, hy]
  have hb : strConcatTo K sort [false] [true] [false, true] rfl *
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ adjLeft (Y := strType q [true]) Fo sort η) =
      strConcatTo K sort [false] [true] [false, true] rfl *
        (adjRight Fo sort (K.strCarrier [false]) η ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
    have h := strConcat_balance (K := K) (sort := sort) [false] [true] η
    exact h
  have c1 : ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) * (adjRight Fo sort (K.strCarrier [false]) η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjRight Fo sort (K.strCarrier [false]) η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hQ]
  have c2 : ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjLeft (Y := strType q [true]) Fo sort η) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        adjLeft (Y := strType q [true]) Fo sort η) * ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul (legHs K sort pc) 1 (legMs (q := q) sort pc)
        (adjLeft (Y := strType q [true]) Fo sort η),
      ← Matrix.mul_kronecker_mul 1 (legHs K sort pc) (adjLeft (Y := strType q [true]) Fo sort η)
        (legMs (q := q) sort pc), Matrix.mul_one, Matrix.one_mul, hP]
  unfold legCap
  simp only [Matrix.mul_assoc]
  rw [c1, c2, ← Matrix.mul_assoc (strConcatTo K sort [false] [true] [false, true] rfl),
    ← Matrix.mul_assoc (strConcatTo K sort [false] [true] [false, true] rfl), hb]

/-- **The cap is cut by the legs**: `ev (Q ⊗ P) = ev`. -/
theorem legCap_cutGen (hQ : (legHs K sort pc) * (legHs K sort pc) = (legHs K sort pc)) (hP : (legMs (q := q) sort pc) * (legMs (q := q) sort pc) = (legMs (q := q) sort pc)) : (legCap K sort pc) * ((legHs K sort pc) ⊗ₖ (legMs (q := q) sort pc)) = (legCap K sort pc) := by
  unfold legCap
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ, hP]

/-- **The host is the concatenation of the two cut legs**: `E ε_{V,Vᵛ} = ε_{V,Vᵛ} (P ⊗ Q)`. -/
theorem returning_host_concatGen :
    returning K sort pc (padded []) *
        strConcatTo K sort [true] [false] (padded []) rfl =
      strConcatTo K sort [true] [false] (padded []) rfl * ((legMs (q := q) sort pc) ⊗ₖ (legHs K sort pc)) := by
  have hl : adjLeft (Y := strType q (padded [])) Fo sort pc *
      strConcatTo K sort [true] [false] (padded []) rfl =
      strConcatTo K sort [true] [false] (padded []) rfl *
        (adjLeft (Y := strType q [true]) Fo sort pc ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
    have h := strConcat_adjLeft (K := K) (sort := sort) [true] [false] pc
    exact h.symm
  have hr : strConcatTo K sort [true] [false] (padded []) rfl *
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        adjRight Fo sort (K.strCarrier [false]) pc) =
      adjRight Fo sort (K.strCarrier (padded [])) pc *
        strConcatTo K sort [true] [false] (padded []) rfl :=
    strConcat_single_adjRight K sort true [false] pc
  unfold returning returnProj
  rw [Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- **The normalised cap `a = c^{-1/2} ev` is a coisometry**, `a a^* = 1`, when `ev ev^* = c` with `c > 0`. -/
theorem normCap_coisoGen (c : ℝ) (hc : 0 < c) (h : (legCap K sort pc) * (legCap K sort pc)ᴴ = (c : ℂ) • 1) :
    ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • (legCap K sort pc)) * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • (legCap K sort pc))ᴴ = 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  have key : (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have e : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    rw [e]; simp
  rw [key, one_smul]

end Shores

end SymPlGH.Paper.Section15Steps
