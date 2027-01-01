module

public import SymPlGH.Paper.Section13StepsNumbering

/-!
# Lemma 13.22 (a criterion for a carried decomposition): the map `ε_i` and the first display

The setting is that of `StepsNumbering.criterion` (Lemma 13.22): `L` is the code `s` of a family of label wires
with `n + 2` labels, `υ = θ` a decomposition of `Y`, and `υ' = θ' : Y ⊗ L → Y` a map commuting with the passages
of `L`, with `Q'_a = θ'(· ⊗ e_a)` projections of sum `1` and `θ = θ' P_{LY}`. The second display of the lemma,
`P_{NY} Θ_i P_{NY}^{-1} = ∑_a Q'_a ⊗ lm_{γ_i(e_a)}`, is the second part of `StepsNumbering.criterion`. Here:

* `epsMap`: `ε_i := P_{NL} β_i^* : N → L ⊗ N`;
* `epsMap_eq`: `ε_i(η) = ∑_a e_a ⊗ γ_i(e_a) η` (`epsFormula`);
* `criterion_first_display`: `P_{NY} Θ_i = (υ' ⊗ 1)(1 ⊗ ε_i) P_{NY}`;
* `criterion_displays`: Lemma 13.22 in full: the carried decomposition, both displays and the formula for `ε_i`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.NumberedWires
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- **The map `ε_i := P_{NL} β_i^*`** of Lemma 13.22, from `N` to `L ⊗ N`. -/
def epsMap (i : Fin (n + 2)) : Matrix (F.X s × H) H ℂ :=
  numPass F s n (F.cross s s) * (numberedBeta F s n i)ᴴ

/-- The map `η ↦ ∑_a e_a ⊗ γ_i(e_a) η` on `N`. -/
def epsFormula (i : Fin (n + 2)) : Matrix (F.X s × H) H ℂ :=
  Matrix.of fun p t' => (leftMulM m (fun k => F.slotImage s n i p.1 k ()) * O) p.2 t'

/-- `β_i^*` applied to the unit: `β_i^*(1) = ∑_a γ_i(e_a) ⊗ e_a`. -/
theorem numberedBeta_adjoint_unit (i : Fin (n + 2)) :
    (numberedBeta F s n i)ᴴ *ᵥ F.regularUnit s n = fun p => slotMat F s n i p.1 p.2 := by
  funext ⟨η, a⟩
  simp only [mulVec, dotProduct, numberedBeta_adjoint_apply, rightImage, rightMulM, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have e := congrFun (congrFun (regularProjection_slotMat F s n i) η) a
  rw [Matrix.mul_apply] at e
  rw [← e]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← numUnit_left_apply F s n η t, Finset.sum_mul]
  simp only [slotMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem numberedBeta_adjoint_mul_O (i : Fin (n + 2)) :
    (numberedBeta F s n i)ᴴ * O = (numberedBeta F s n i)ᴴ := by
  ext ⟨η, a⟩ k
  simp only [Matrix.mul_apply, numberedBeta_adjoint_apply]
  have := congrFun (congrFun (rightMulM_regularProjection F s n (fun k => F.slotImage s n i a k ())) η) k
  rw [Matrix.mul_apply] at this
  simpa only [rightImage] using this

theorem epsFormula_mul_O (i : Fin (n + 2)) : epsFormula F s n i * O = epsFormula F s n i := by
  ext ⟨a, t⟩ k
  have h : (leftMulM m (fun k => F.slotImage s n i a k ()) * O) * O =
      leftMulM m (fun k => F.slotImage s n i a k ()) * O := by
    rw [Matrix.mul_assoc, F.regularProjection_idem s n]
  exact congrFun (congrFun h t) k

theorem sum_in4 {α γ δ ε ζ : Type} [Fintype α] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (G : α → γ → δ → ε → ζ → ℂ) :
    ∑ a, ∑ c, ∑ d, ∑ e, ∑ f, G a c d e f = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, G a c d e f := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]

/-- `P_{NY}` carries the right action of `w ∈ N` to the right multiplication by `w` on the factor `N`. -/
theorem numPass_rightAct {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {w : H → ℂ}
    (hw : InN F s n w) :
    numPass F s n (P.pass s) * rightAct F s n (P.pass s) w =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m w) * numPass F s n (P.pass s) := by
  have prod := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n P).2.2.2.2
  rw [matrixPassNatural_iff_block] at prod
  set Pn := numPass F s n (P.pass s) with hPn
  have prodE : ∀ (v u₁ u₂ : H) (y' y : Y), ∑ w, m w (u₁, u₂) * Pn (y', v) (w, y) =
      ∑ w₁, ∑ w₂, m v (w₁, w₂) * ∑ y'', Pn (y', w₁) (u₁, y'') * Pn (y'', w₂) (u₂, y) := by
    intro v u₁ u₂ y' y
    have e := congrFun (congrFun (prod v (u₁, u₂)) y') y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock_successiveCablePassage,
      Fintype.sum_prod_type, passageBlock, Matrix.mul_apply] at e
    exact e
  have hpp : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O := numPass_mul_adjoint F s n P
  have ppE : ∀ (y₃ y : Y) (w₂ b : H), ∑ s', ∑ y'', Pn (y₃, w₂) (s', y'') * Pnᴴ (s', y'') (y, b) =
      if y₃ = y then O w₂ b else 0 := by
    intro y₃ y w₂ b
    have e := congrFun (congrFun hpp (y₃, w₂)) (y, b)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [e]
    simp [kroneckerMap_apply, Matrix.one_apply]
  have hw' : ∀ k, ∑ b, O k b * w b = w k := fun k => congrFun hw k
  ext ⟨y', v⟩ ⟨u, y⟩
  simp only [rightAct, rightActM, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ← hPn]
  calc ∑ η, ∑ y'', Pn (y', v) (η, y'') * ∑ s', m η (u, s') * ∑ b, Pnᴴ (s', y'') (y, b) * w b
      = ∑ y'', ∑ s', (∑ η, m η (u, s') * Pn (y', v) (η, y'')) * ∑ b, Pnᴴ (s', y'') (y, b) * w b := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y'' _ => ?_)
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s' _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun η _ => by ring))
    _ = ∑ y'', ∑ s', ∑ w₁, ∑ w₂, ∑ y₃, ∑ b, m v (w₁, w₂) * Pn (y', w₁) (u, y₃) *
          (Pn (y₃, w₂) (s', y'') * Pnᴴ (s', y'') (y, b)) * w b := by
        refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun s' _ => ?_
        rw [prodE, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun y₃ _ => Finset.sum_congr rfl fun b _ => by ring)
    _ = ∑ w₁, ∑ w₂, ∑ y₃, ∑ b, ∑ y'', ∑ s', m v (w₁, w₂) * Pn (y', w₁) (u, y₃) *
          (Pn (y₃, w₂) (s', y'') * Pnᴴ (s', y'') (y, b)) * w b := by
        rw [Finset.sum_congr rfl fun y'' _ => sum_in4 (fun s' w₁ w₂ y₃ b => m v (w₁, w₂) * Pn (y', w₁) (u, y₃) *
          (Pn (y₃, w₂) (s', y'') * Pnᴴ (s', y'') (y, b)) * w b)]
        exact sum_in4 (fun y'' w₁ w₂ y₃ b => ∑ s', m v (w₁, w₂) * Pn (y', w₁) (u, y₃) *
          (Pn (y₃, w₂) (s', y'') * Pnᴴ (s', y'') (y, b)) * w b)
    _ = ∑ w₁, ∑ w₂, ∑ y₃, ∑ b, m v (w₁, w₂) * Pn (y', w₁) (u, y₃) *
          (∑ s', ∑ y'', Pn (y₃, w₂) (s', y'') * Pnᴴ (s', y'') (y, b)) * w b := by
        refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ =>
          Finset.sum_congr rfl fun y₃ _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ w₁, ∑ w₂, m v (w₁, w₂) * w w₂ * Pn (y', w₁) (u, y) := by
        simp only [ppE]
        refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
        rw [Finset.sum_eq_single y]
        · simp only [ite_true]
          rw [← hw' w₂]
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        · intro b _ hb; simp [hb]
        · simp
    _ = _ := by
        rw [Finset.sum_eq_single y']
        · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, rightMulM, Matrix.of_apply,
            Finset.sum_mul]
        · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
        · simp

/-- **The formula for `ε_i`** (Lemma 13.22): `P_{NL} β_i^*(η) = ∑_a e_a ⊗ γ_i(e_a) η`. -/
theorem epsMap_eq (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) :
    epsMap F s n i = epsFormula F s n i := by
  set Pn := numPass F s n (F.cross s s) with hPn
  set B := (numberedBeta F s n i)ᴴ with hB
  -- both sides vanish off `N`
  have hMO : epsMap F s n i * O = epsMap F s n i := by
    rw [epsMap, Matrix.mul_assoc, numberedBeta_adjoint_mul_O]
  suffices h : ∀ w : H → ℂ, InN F s n w → epsMap F s n i *ᵥ w = epsFormula F s n i *ᵥ w by
    rw [← hMO, ← epsFormula_mul_O]
    ext p b
    have e := congrFun (h (fun j => O j b) (inN_column F s n b)) p
    simpa only [Matrix.mul_apply, mulVec, dotProduct] using e
  intro w hw
  have hu := rightMulM_unit F s n hw
  have act := (numberedBeta_adjoint_actions F s n full i w hw).2
  -- `β^* w = (right action of w) β^* 1`
  have step1 : B *ᵥ w = lineRightAct F s n w *ᵥ (B *ᵥ F.regularUnit s n) := by
    conv_lhs => rw [← hu]
    rw [mulVec_mulVec, mulVec_mulVec, hB, act]
  -- `P_{NL} β^* 1 = ∑_a e_a ⊗ γ_i(e_a)`
  have line : numPass F s n ((F.lineCarrier s).pass s) * (slotMat F s n i ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i) * (F.lineCarrier s).pass s :=
    numPass_slotMat F s n full (F.lineCarrier s) i
  have cup : (F.cross s s) *ᵥ (fun q : F.X s × F.X s => if q.1 = q.2 then (1 : ℂ) else 0) =
      fun q => if q.1 = q.2 then 1 else 0 := by
    have e := congrArg (fun M => M *ᵥ (fun _ : F.X s => (1 : ℂ))) (F.fixesCopy s)
    simp only [← mulVec_mulVec] at e
    have c : copyMatrix (F.X s) *ᵥ (fun _ => (1 : ℂ)) = fun q : F.X s × F.X s => if q.1 = q.2 then 1 else 0 := by
      funext ⟨a, b⟩
      simp only [copyMatrix, mulVec, dotProduct, mul_one]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]; intro h; exact absurd h.symm hab
    rw [c] at e
    exact e
  have bu : B *ᵥ F.regularUnit s n =
      (slotMat F s n i ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) *ᵥ (fun q => if q.1 = q.2 then 1 else 0) := by
    rw [hB, numberedBeta_adjoint_unit]
    funext ⟨η, a⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul]
    simp
  have pb : Pn *ᵥ (B *ᵥ F.regularUnit s n) = fun p => slotMat F s n i p.2 p.1 := by
    rw [bu, mulVec_mulVec]
    have l2 : Pn * (slotMat F s n i ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i) * F.cross s s := line
    rw [l2, ← mulVec_mulVec, cup]
    funext ⟨a, t⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp
  have ra := numPass_rightAct F s n (F.lineCarrier s) hw
  have ra' : Pn * lineRightAct F s n w = ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ rightMulM m w) * Pn := ra
  rw [epsMap, ← mulVec_mulVec, step1, mulVec_mulVec, ra', ← mulVec_mulVec, pb]
  funext ⟨a, k⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, epsFormula, Matrix.of_apply,
    rightMulM, leftMulM, Matrix.mul_apply]
  -- `∑_t (∑_s m k (t, s) w s) γ_a(t) = ∑_t' (∑_j (lm γ_a)_{k j} O_{j t'}) w t'`
  have hw' : ∀ j, ∑ t', O j t' * w t' = w j := fun j => congrFun hw j
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  calc ∑ t, (∑ s', m k (t, s') * w s') * slotMat F s n i t a
      = ∑ j, (∑ t, m k (t, j) * F.slotImage s n i a t ()) * w j := by
        simp only [Finset.sum_mul, slotMat, Matrix.of_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        symm
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← hw' x₁]
        simp only [Finset.mul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- `(υ' ⊗ 1)(1 ⊗ ε_i)` as a matrix on `Y ⊗ N`. -/
def thetaEps {Y : Type} [Fintype Y] [DecidableEq Y] (θ' : Matrix Y (Y × F.X s) ℂ) (i : Fin (n + 2)) :
    Matrix (Y × H) (Y × H) ℂ :=
  (θ' ⊗ₖ (1 : Matrix H H ℂ)).submatrix id (Equiv.prodAssoc Y (F.X s) H).symm *
    ((1 : Matrix Y Y ℂ) ⊗ₖ epsMap F s n i)

theorem thetaEps_eq (full : Fintype.card (F.X s) = n + 2) {Y : Type} [Fintype Y] [DecidableEq Y]
    (θ' : Matrix Y (Y × F.X s) ℂ) (i : Fin (n + 2)) :
    thetaEps F s n θ' i = ∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ
      (leftMulM m (fun k => F.slotImage s n i a k ()) * O) := by
  rw [thetaEps, epsMap_eq F s n full]
  ext ⟨y, t⟩ ⟨y', t'⟩
  erw [Matrix.mul_apply]
  rw [Matrix.sum_apply]
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, id, kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
    Matrix.one_apply, Matrix.of_apply, epsFormula, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Lemma 13.22, the first display**: `P_{NY} Θ_i = (υ' ⊗ 1)(1 ⊗ ε_i) P_{NY}`. -/
theorem criterion_first_display (full : Fintype.card (F.X s) = n + 2) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : F.Carrier Y) (D : Decomposition F s P) (θ' : Matrix Y (Y × F.X s) ℂ)
    (passes' : ∀ a b, passageBlock (P.pass s) a b * θ' =
      θ' * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b)
    (herm' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)).IsHermitian)
    (idem' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)) * (Matrix.of fun y y' => θ' y (y', a)) =
      Matrix.of fun y y' => θ' y (y', a))
    (sum' : ∑ a, (Matrix.of fun y y' => θ' y (y', a)) = 1)
    (hθ : D.θ = θ' * P.pass s) (i : Fin (n + 2)) :
    numPass F s n (P.pass s) * Theta F s n D i = thetaEps F s n θ' i * numPass F s n (P.pass s) := by
  have second := (criterion F s n full P D θ' passes' herm' idem' sum' hθ).2 i
  have iso : (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) = O ⊗ₖ (1 : Matrix Y Y ℂ) :=
    (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n P).2.1
  have supp : Theta F s n D i * (O ⊗ₖ (1 : Matrix Y Y ℂ)) = Theta F s n D i :=
    ((theta_numberedParts F s n full P D).1 i).1.2
  calc numPass F s n (P.pass s) * Theta F s n D i
      = numPass F s n (P.pass s) * (Theta F s n D i * (O ⊗ₖ (1 : Matrix Y Y ℂ))) := by rw [supp]
    _ = numPass F s n (P.pass s) * Theta F s n D i * (numPass F s n (P.pass s))ᴴ *
          numPass F s n (P.pass s) := by rw [← iso]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [second, thetaEps_eq F s n full]

/-- **Lemma 13.22, in full**: under the hypotheses of the criterion, the decomposition is carried by the
projections `Q'_a` with `h'_{ia} = γ_i(e_a)`; the map `ε_i = P_{NL} β_i^*` is `η ↦ ∑_a e_a ⊗ γ_i(e_a) η`; and
`P_{NY} Θ_i = (υ' ⊗ 1)(1 ⊗ ε_i) P_{NY}` and `P_{NY} Θ_i P_{NY}^{-1} = ∑_a Q'_a ⊗ lm_{γ_i(e_a)}`. -/
theorem criterion_displays (full : Fintype.card (F.X s) = n + 2) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : F.Carrier Y) (D : Decomposition F s P) (θ' : Matrix Y (Y × F.X s) ℂ)
    (passes' : ∀ a b, passageBlock (P.pass s) a b * θ' =
      θ' * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b)
    (herm' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)).IsHermitian)
    (idem' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)) * (Matrix.of fun y y' => θ' y (y', a)) =
      Matrix.of fun y y' => θ' y (y', a))
    (sum' : ∑ a, (Matrix.of fun y y' => θ' y (y', a)) = 1)
    (hθ : D.θ = θ' * P.pass s) :
    IsCarried F s n P D (fun a => Matrix.of fun y y' => θ' y (y', a)) ∧
      (∀ i, epsMap F s n i = epsFormula F s n i) ∧
      (∀ i, numPass F s n (P.pass s) * Theta F s n D i = thetaEps F s n θ' i * numPass F s n (P.pass s)) ∧
      ∀ i, numPass F s n (P.pass s) * Theta F s n D i * (numPass F s n (P.pass s))ᴴ =
        ∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ
          (leftMulM m (fun k => F.slotImage s n i a k ()) * O) :=
  ⟨(criterion F s n full P D θ' passes' herm' idem' sum' hθ).1, fun i => epsMap_eq F s n full i,
    fun i => criterion_first_display F s n full P D θ' passes' herm' idem' sum' hθ i,
    (criterion F s n full P D θ' passes' herm' idem' sum' hθ).2⟩


end SymPlGH.Paper.StepsNumbering
