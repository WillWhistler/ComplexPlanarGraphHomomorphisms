module

public import SymPlGH.Paper.Section15StepsCapsUncutColsTrace

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the diagonal of `κ`

The vector `κ W = ∑_s (diag W) · v_s ⊗ u_s`, concatenated and read on its diagonal, is a constant multiple of the
diagonal of the host element `W` itself: the corner projection `Z' = ∑_s Ū'_m(·, s) Ū'_m(·, s)^*` has the constant
diagonal `|T| / q`, and the chart `G'` of the host carries `d ⊗ e_y` to a matrix with the diagonal `q^{-1/2}` times the
class indicator of `d`, the core being a Hadamard matrix.

* `cornerU_apply'`, `cornerActF_apply`: the corner vectors and the action of `A^p` in coordinates;
* `returning_cornerActF`: the action of `A^p` keeps the corner wire returning to the place;
* `kappaDiag`: **the diagonal of `κ W` is a multiple of the diagonal of `W`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "T'" => pair.leftSupport
local notation "FF" => ListTupC M k × strType q [false]
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "tv" => Evaluation.Frames.tensorVec

theorem cornerU_apply' (s : T') (h : NN) (y : strType q [true]) :
    cornerU M k r s (h, y) = pR h * cornerUR charts y.1 s := by
  rw [cornerU, legThetaTrue_apply, listLeft_pR_mulVecColumn M k r]

theorem assocAdj_mulVec_tv (d : NN × T' → ℂ) (w : FF → ℂ) :
    (Carrier.assocMat NN T' FF)ᴴ *ᵥ tv d w = fun p => d (p.1, p.2.1) * w p.2.2 := by
  funext ⟨g₁, φ, f⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((g₁, φ), f)]
  · simp [Carrier.assocMat, Matrix.conjTranspose_apply, Evaluation.Frames.tensorVec]
  · rintro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (a = g₁ ∧ b = φ ∧ c = f) := by rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    simp only [Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [if_neg this, star_zero, zero_mul]
  · simp

theorem firstLetterActionFalse_mulVec (V : T' × FF → ℂ) (g' : NN) (t : strType q [false]) :
    (firstLetterActionC M k false [] *ᵥ V) (g', t) =
      ∑ φ : T', (if (charts.left.row t.1).2 = φ then 1 else 0) * V (φ, (g', t)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_eq_single (g', t)]
  · obtain ⟨x, u⟩ := t
    simp [firstLetterActionC, legColAction, Matrix.diagonal_apply]
  · rintro ⟨g'', x', u'⟩ _ hne
    obtain ⟨x, u⟩ := t
    simp only [firstLetterActionC, Matrix.of_apply, legColAction, Matrix.diagonal_apply]
    by_cases h1 : g' = g''
    · subst h1
      have hx : x ≠ x' := fun h => hne (by rw [h, Subsingleton.elim u u'])
      simp [hx]
    · simp [h1]
  · simp

theorem kronFla_mulVec (V : NN × (T' × FF) → ℂ) (g₁ g' : NN) (t : strType q [false]) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ firstLetterActionC M k false []) *ᵥ V) (g₁, (g', t)) =
      ∑ φ : T', (if (charts.left.row t.1).2 = φ then 1 else 0) * V (g₁, (φ, (g', t))) := by
  rw [one_kron_mulVec_apply']
  exact firstLetterActionFalse_mulVec M k (fun p => V (g₁, p)) g' t

theorem leftActMap_mulVec_apply (U : NN × FF → ℂ) (g : NN) (t : strType q [false]) :
    (leftActMap (F := OF) (listL k) (strType q [false]) *ᵥ U) (g, t) =
      ∑ g₁ : NN, ∑ g₂ : NN, (OF).frameMul (listL k) g (g₁, g₂) * U (g₁, (g₂, t)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g₂ _ => ?_
  rw [Finset.sum_eq_single t]
  · simp [leftActMap, adjLeft, listLeft, leftMulM, Matrix.kroneckerMap_apply, Pi.single_apply]
  · intro t' _ ht
    simp [leftActMap, adjLeft, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ht]
  · simp

/-- **The action of `A^p` on `(Vᵛ)^p` in coordinates**: `((d ⊗ w))(g, t) = ∑_φ [t ∈ φ] (d_φ · w_t)(g)`. -/
theorem cornerActF_apply (d : NN × T' → ℂ) (w : FF → ℂ) (g : NN) (t : strType q [false]) :
    (cornerActF M k *ᵥ tv d w) (g, t) =
      ∑ φ : T', (if (charts.left.row t.1).2 = φ then 1 else 0) *
        (OF).frameProd (listL k) (fun h => d (h, φ)) (fun h => w (h, t)) g := by
  rw [cornerActF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, assocAdj_mulVec_tv, leftActMap_mulVec_apply]
  simp only [kronFla_mulVec, CodeFamily.frameProd, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun φ _ => by ring

/-- The multiplication of the letter of `(Vᵛ)^p` by the indicator of a fine class. -/
abbrev flaMat (φ : T') : Matrix (NN × strType q [false]) (NN × strType q [false]) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ))

theorem legColUnit_mulVec_apply (φ : T') (w : Fin q × Unit → ℂ) (x : Fin q) (u : Unit) :
    ((legColAction (charts := charts) φ ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ w) (x, u) =
      (if (charts.left.row x).2 = φ then 1 else 0) * w (x, u) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x, u)]
  · simp [legColAction, Matrix.kroneckerMap_apply]
  · rintro ⟨x', u'⟩ _ hne
    have hx : x ≠ x' := fun h' => hne (by rw [h', Subsingleton.elim u u'])
    simp [legColAction, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hx]
  · simp

theorem flaMat_apply (φ : T') (w : FF → ℂ) (h : NN) (t : strType q [false]) :
    (flaMat M k φ *ᵥ w) (h, t) = (if (charts.left.row t.1).2 = φ then 1 else 0) * w (h, t) := by
  erw [one_kron_mulVec_apply']
  obtain ⟨x, u⟩ := t
  exact legColUnit_mulVec_apply (charts := charts) φ (fun c => w (h, c)) x u

/-- **The action of `A^p` as a sum over the fine classes.** -/
theorem cornerActF_eq_sum (d : NN × T' → ℂ) (w : FF → ℂ) :
    cornerActF M k *ᵥ tv d w = ∑ φ : T', adjLeft (OF) (listL k) (fun h => d (h, φ)) *ᵥ (flaMat M k φ *ᵥ w) := by
  funext ⟨g, t⟩
  rw [cornerActF_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [adjLeft_mulVec_apply']
  simp only [flaMat_apply]
  by_cases hφ : (charts.left.row t.1).2 = φ
  · simp only [hφ, if_true, one_mul]
  · simp only [hφ, if_false, zero_mul]
    simp [CodeFamily.frameProd]

include M in
theorem flaMat_falseHom (φ : T') :
    FalseHom ((KK).strCarrier [false]) ((KK).strCarrier [false])
      (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) := by
  refine FalseHom.falseKron (P := M.Rv) (R := M.Rv) (fun a b => legColAction_comm_Rv M a b φ) ?_
  intro a b
  rw [Matrix.mul_one, Matrix.one_mul]

/-- **The action of `A^p` keeps the corner wire returning to the place.** -/
theorem returning_cornerActF (d : NN × T' → ℂ) (w : FF → ℂ) :
    returning (KK) (listL k) pR [false] *ᵥ (cornerActF M k *ᵥ tv d w) =
      cornerActF M k *ᵥ tv d (returning (KK) (listL k) pR [false] *ᵥ w) := by
  rw [cornerActF_eq_sum, cornerActF_eq_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hF := adjRight_falseHom k ((KK).strCarrier [false]) ((KK).strCarrier [false]) _ (flaMat_falseHom M φ) pR
  have hL := adjLeft_kron_comm (F := OF) (listL k)
    (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) pR
  set dφ : NN → ℂ := fun h => d (h, φ)
  set rP := adjRight (OF) (listL k) ((KK).strCarrier [false]) pR
  set lProgram := adjLeft (Y := strType q [false]) (OF) (listL k) pR
  have a : ∀ X : FF → ℂ, rP *ᵥ (adjLeft (OF) (listL k) dφ *ᵥ X) = adjLeft (OF) (listL k) dφ *ᵥ (rP *ᵥ X) := by
    intro X; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adjLeft_adjRight_comm]
  have b : ∀ X : FF → ℂ, rP *ᵥ (flaMat M k φ *ᵥ X) = flaMat M k φ *ᵥ (rP *ᵥ X) := by
    intro X; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact congrArg (· *ᵥ X) hF.symm
  have c : ∀ X : FF → ℂ, lProgram *ᵥ (adjLeft (OF) (listL k) dφ *ᵥ X) = adjLeft (OF) (listL k) dφ *ᵥ (lProgram *ᵥ X) := by
    intro X
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← adjLeft_mul, ← adjLeft_mul, pR_centralColumn M k r]
  have e : ∀ X : FF → ℂ, lProgram *ᵥ (flaMat M k φ *ᵥ X) = flaMat M k φ *ᵥ (lProgram *ᵥ X) := by
    intro X; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact congrArg (· *ᵥ X) hL.symm
  change (lProgram * rP) *ᵥ _ = _ *ᵥ (flaMat M k φ *ᵥ ((lProgram * rP) *ᵥ w))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, a, b, c, e]

theorem frameProd_smul_right (v w : NN → ℂ) (c : ℂ) :
    (OF).frameProd (listL k) v (c • w) = c • (OF).frameProd (listL k) v w := by
  funext z
  simp only [CodeFamily.frameProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The diagonal of one term of `κ W`.** -/
theorem kappaTerm_diag (s : T') (d : NN × T' → ℂ) (g : NN) (x : Fin q) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ deltaStr (q := q) false) *ᵥ
        (strConcat (KK) (listL k) [false] [true] *ᵥ
          tv (returning (KK) (listL k) pR [false] *ᵥ (cornerActF M k *ᵥ tv d (cornerV M k r s)))
            (returning (KK) (listL k) pR [true] *ᵥ cornerU M k r s))) (g, x) =
      cornerUR charts x s * star (cornerUR charts x s) *
        (OF).frameProd (listL k) (fun h => d (h, (charts.left.row x).2)) pR g := by
  rw [deltaStr_mulVec_apply M k false, returning_cornerU M k r s]
  erw [strConcat_mulVec_tensorVec_applyColumn M k [false] [true]]
  have hU : (fun h => cornerU M k r s (h, (strAppendEquiv [false] [true] (x, (x, ()))).2)) =
      cornerUR charts x s • pR := by
    funext h
    rw [cornerU_apply' M k r, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [hU, adjRight_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, adjRight_returning_mulVec M k r,
    returning_cornerActF M k r, returning_cornerV M k r s]
  have e := cornerActF_apply M k d (cornerV M k r s) g (strAppendEquiv [false] [true] (x, (x, ()))).1
  erw [e]
  rw [Finset.sum_eq_single (charts.left.row x).2]
  · have hV : (fun h => cornerV M k r s (h, (strAppendEquiv [false] [true] (x, (x, ()))).1)) =
        star (cornerUR charts x s) • pR := by
      funext h
      rw [cornerV_apply M k r, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [hV, frameProd_smul_right M k, Pi.smul_apply, smul_eq_mul]
    change cornerUR charts x s * ((if (charts.left.row x).2 = (charts.left.row x).2 then 1 else 0) * _) = _
    rw [if_pos rfl, one_mul, mul_assoc]
  · intro φ _ hφ
    change (if (charts.left.row x).2 = φ then (1 : ℂ) else 0) * _ = 0
    rw [if_neg (Ne.symm hφ), zero_mul]
  · simp

theorem diagIns_adj_apply (W : NN × strType q [true, false] → ℂ) (g : NN) (φ : T') :
    ((diagIns M k r)ᴴ *ᵥ W) (g, φ) = ∑ y : Fin q, ((hostStrChartC M k r)ᴴ *ᵥ W) (g, (φ, y)) := by
  rw [diagIns, conjTranspose_mul, ← Matrix.mulVec_mulVec, conjTranspose_kronecker, conjTranspose_one,
    one_kron_mulVec_apply', Fintype.sum_prod_type]
  rw [Finset.sum_eq_single φ]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp [vecInsR, Matrix.conjTranspose_apply]
  · intro φ' _ hφ
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [vecInsR, Matrix.conjTranspose_apply, hφ]
  · simp

include M in
theorem core_unit (x y : Fin q) :
    (core D.presentation)ᴴ x y * star ((core D.presentation)ᴴ x y) = 1 := by
  rw [Matrix.conjTranspose_apply, star_star]
  exact Unitary.star_mul_self_of_mem (M.hadamard.apply_mem y x)

/-- **The diagonal of the chart of the host**: `(H ζ)(g, x, x) = q^{-1/2} c ∑_y (p · ζ_{[x], y})(g)`. -/
theorem hostChart_diag (ζ : NN × (T' × Fin q) → ℂ) (g : NN) (x : Fin q) :
    (hostStrChartC M k r *ᵥ ζ) (g, (x, (x, ()))) =
      hadamardClassScale (Fin q) * hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) *
        ∑ y : Fin q, (listLeft (OF) (listL k) pR *ᵥ fun h => ζ (h, ((charts.left.row x).2, y))) g := by
  rw [show hostStrChartC M k r = listLeft (OF) (listL k) pR ⊗ₖ (hostZChartR charts).submatrix hostStrEquiv id from rfl]
  erw [kronMulVec_apply']
  have hG : ∀ w : T' × Fin q, ((hostZChartR charts).submatrix hostStrEquiv id) (x, (x, ())) w =
      hadamardClassScale (Fin q) *
        (if (charts.left.row x).2 = w.1 then hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
          else 0) := by
    rintro ⟨φ, y⟩
    change hadamardClassScale (Fin q) * (fineIncidence charts.left x φ * (core D.presentation)ᴴ x y *
      star ((core D.presentation)ᴴ x y)) = _
    rw [mul_assoc (fineIncidence charts.left x φ), core_unit M, mul_one, fineIncidence_apply]
  simp only [hG, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [Finset.sum_eq_single (charts.left.row x).2]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [if_true]
    ring
  · intro φ _ hφ
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hφ]
  · simp

/-- The constant of the diagonal of `κ`: `(|T| / q) / (q^{-1/2} (|T|/q)^{1/2})`. -/
def kappaConst (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℂ :=
  ((Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) : ℕ) : ℂ)⁻¹ /
    (hadamardClassScale (Fin q) * hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))

theorem hadamardClassScale_ne_zero' (X : Type) [Fintype X] [Nonempty X] : hadamardClassScale X ≠ 0 := by
  intro h
  have e := hadamardClassScale_mul_self (D := X)
  rw [h, zero_mul] at e
  exact (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) e.symm

/-- **The diagonal of `κ W` is a multiple of the diagonal of `W`.** -/
theorem kappaDiag (W : NN × strType q [true, false] → ℂ) :
    ∑ s : T', ((1 : Matrix NN NN ℂ) ⊗ₖ deltaStr (q := q) false) *ᵥ
        (strConcat (KK) (listL k) [false] [true] *ᵥ
          tv (returning (KK) (listL k) pR [false] *ᵥ (cornerActF M k *ᵥ tv ((diagIns M k r)ᴴ *ᵥ W) (cornerV M k r s)))
            (returning (KK) (listL k) pR [true] *ᵥ cornerU M k r s)) =
      kappaConst pair • (((1 : Matrix NN NN ℂ) ⊗ₖ deltaStr (q := q) true) *ᵥ
        (returning (KK) (listL k) pR [true, false] *ᵥ W)) := by
  have hq : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.leftSupport).1⟩
  have hne : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  have s1 := hadamardClassScale_ne_zero' (Fin q)
  have s2 := hadamardClassScale_ne_zero' (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
  funext ⟨g, x⟩
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deltaStr_mulVec_apply M k true]
  simp only [kappaTerm_diag M k r]
  rw [← Finset.sum_mul]
  have hZ : ∑ s : T', cornerUR charts x s * star (cornerUR charts x s) =
      ((Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) : ℕ) : ℂ)⁻¹ := by
    have e := M.leftPosition_diag charts.left.referenceClass x
    rw [(cornerProjR_block M).1] at e
    rw [← e, cornerZR, Matrix.mul_apply]
    rfl
  rw [hZ, ← pR_centralColumn M k r, ← listLeft_mulVec]
  have hR : returning (KK) (listL k) pR [true, false] *ᵥ W = hostStrChartC M k r *ᵥ ((hostStrChartC M k r)ᴴ *ᵥ W) := by
    rw [Matrix.mulVec_mulVec, hostStrChart_coiso]
  rw [hR, hostChart_diag M k r]
  have hd : (fun h => ((diagIns M k r)ᴴ *ᵥ W) (h, (charts.left.row x).2)) =
      ∑ y : Fin q, fun h => ((hostStrChartC M k r)ᴴ *ᵥ W) (h, ((charts.left.row x).2, y)) := by
    funext h
    rw [diagIns_adj_apply, Finset.sum_apply]
  rw [hd, Matrix.mulVec_sum, Finset.sum_apply, kappaConst]
  field_simp

end SymPlGH.Paper.Section15Steps.Corner
