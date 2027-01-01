module

public import SymPlGH.Evaluation.Odd.Fine.ReaderCovariance
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor
public import SymPlGH.Evaluation.Odd.Fine.RefineCorner
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

/-!
# The comparison of openings and the tensor products with identities on the whole reference
(Lemmas 13.19 and 15.17)

See Lemmas 13.19 and 15.17.

The multiplication map `J = (m ⊗ 1)(1 ⊗ c₁ᴴ ⊗ 1)` of two openings is natural on the first factor for maps commuting
with the transported right actions (`jt_natural_left'`) and on the second factor for maps commuting with the left
multiplications, through the passage of the reference (`jt_whiskerLeft`). Hence the comparison `F(Y) ⊗ F(Z) ≅
F(Y ⊗ Z)` of the openings at a corner `V` carries a map of openings tensored with an identity, extended to the whole
reference (`cornerExtend`), to the extended map tensored with the identity on the right (`openWhiskerRight`,
`OpenedCarrierData.cornerExtend_tensorMap_right`) or through the passage on the left (`openWhiskerLeft`,
`OpenedCarrierData.cornerExtend_tensorMap_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {Y Y' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]

/-- **A map commuting with the transported right multiplications passes the multiplication map on the first
factor.** -/
theorem jt_natural_left' (P : Record.RefPassage X Y ℂ) (P' : Record.RefPassage X Y' ℂ)
    (Θ : Matrix (X × Y') (X × Y) ℂ)
    (hΘ : ∀ z, Θ * Record.passRightAct (refRegAlgebra laws) P z =
      Record.passRightAct (refRegAlgebra laws) P' z * Θ) :
    Record.jt (refRegAlgebra laws) P' Z * (Θ ⊗ₖ (1 : Matrix (X × Z) (X × Z) ℂ)) =
      openWhiskerRight Z Θ * Record.jt (refRegAlgebra laws) P Z := by
  ext ⟨i, w, w'⟩ ⟨⟨a, x⟩, ⟨t, x'⟩⟩
  have h := congrFun (congrFun (hΘ (Pi.single t 1)) (i, w)) (a, x)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Record.jt, openWhiskerRight, of_apply] at h ⊢
  simp only [ite_mul, mul_ite, mul_one, zero_mul, mul_zero, Prod.mk.injEq, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  by_cases hw : w' = x'
  · subst hw
    simp only [ite_true]
    exact h.symm
  · simp [hw]

/-- A matrix on the first two factors tensored with a matrix on the third. -/
def firstTensorR {W W' : Type} (Θ : Matrix (X × Y) (X × Y) ℂ) (ρ : Matrix W' W ℂ) :
    Matrix (X × (Y × W')) (X × (Y × W)) ℂ :=
  Matrix.of fun p q => Θ (p.1, p.2.1) (q.1, q.2.1) * ρ p.2.2 q.2.2

/-- **The multiplication map carries a right multiplication tensored with a matrix on the second factor to the
transported right action**: `J (1 ⊗ (R(h) ⊗ ρ)) = (c⁻¹ (1 ⊗ R(h)) c ⊗ ρ) J`. -/
theorem jt_mul_kron_rightMul' {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (A : Record.RegAlgebra X ℂ) (hA : A.Assoc) (P : Record.RefPassage X Y ℂ) (h : X → ℂ) (ρ : Matrix W' W ℂ) :
    Record.jt A P W' * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (Record.rightMulR A h ⊗ₖ ρ)) =
      firstTensorR (Record.passRightAct A P h) ρ * Record.jt A P W := by
  ext ⟨i, w, w'⟩ ⟨⟨a, x⟩, ⟨t, x'⟩⟩
  have key := congrFun (congrFun (passRightAct_mul_single A hA P h t) (i, w)) (a, x)
  rw [Matrix.mul_apply, Matrix.sum_apply] at key
  simp only [Matrix.smul_apply, smul_eq_mul] at key
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Record.jt, firstTensorR, of_apply]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Prod.mk.injEq, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  rw [Fintype.sum_prod_type] at key
  calc _ = (∑ t₂, Record.rightMulR A h t₂ t * Record.passRightAct A P (Pi.single t₂ 1) (i, w) (a, x)) *
        ρ w' x' := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [← key, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

theorem openWhiskerLeft_rightMul {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1) (h : X → ℂ) (ρ : Matrix W' W ℂ) :
    openWhiskerLeft c (Record.rightMulR (refRegAlgebra laws) h ⊗ₖ ρ) =
      firstTensorR (Record.passRightAct (refRegAlgebra laws) (refPassageOf c cu cu') h) ρ := by
  ext ⟨r, t', z⟩ ⟨b, t, y⟩
  rw [openWhiskerLeft_apply]
  simp only [firstTensorR, of_apply, Record.passRightAct, refPassageOf, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_eq_single t₁ (fun x _ hx => Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h hx)
    (fun h => absurd (Finset.mem_univ t₁) h)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem openWhiskerLeft_addRight {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (c : Matrix (Y × X) (X × Y) ℂ) (g g' : Matrix (X × W') (X × W) ℂ) :
    openWhiskerLeft c (g + g') = openWhiskerLeft c g + openWhiskerLeft c g' := by
  unfold openWhiskerLeft
  have : onSecondC Y (g + g') = onSecondC Y g + onSecondC Y g' := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp only [onSecondC, of_apply, Matrix.add_apply]; split_ifs <;> simp
  rw [this, Matrix.mul_add, Matrix.add_mul]

theorem openWhiskerLeft_zeroRight {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (c : Matrix (Y × X) (X × Y) ℂ) : openWhiskerLeft c (0 : Matrix (X × W') (X × W) ℂ) = 0 := by
  unfold openWhiskerLeft
  have : onSecondC Y (0 : Matrix (X × W') (X × W) ℂ) = 0 := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [onSecondC]
  rw [this, Matrix.mul_zero, Matrix.zero_mul]

theorem openWhiskerLeft_finsetSum {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] {ι : Type}
    (s : Finset ι) (c : Matrix (Y × X) (X × Y) ℂ) (g : ι → Matrix (X × W') (X × W) ℂ) :
    openWhiskerLeft c (∑ i ∈ s, g i) = ∑ i ∈ s, openWhiskerLeft c (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact openWhiskerLeft_zeroRight c
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, openWhiskerLeft_addRight, ih]

include laws in
/-- **A map commuting with the left multiplications passes the multiplication map on the second factor**:
`J (1 ⊗ G) = (c ⊗ 1)ᴴ (1 ⊗ G) (c ⊗ 1) J`. -/
theorem jt_whiskerLeft {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1) {G : Matrix (X × W') (X × W) ℂ}
    (hG : LeftLin m G) :
    Record.jt (refRegAlgebra laws) (refPassageOf c cu cu') W' * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ G) =
      openWhiskerLeft c G * Record.jt (refRegAlgebra laws) (refPassageOf c cu cu') W := by
  rw [eq_sum_frobRight laws hG]
  simp only [sum_kron_right, Matrix.mul_sum, openWhiskerLeft_finsetSum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  have e : frobRight m (fcol η G w' w) =
      Record.rightMulR (refRegAlgebra laws) (fun g => fcol η G w' w g ()) := rfl
  rw [e, jt_mul_kron_rightMul' _ (refRegAlgebra_assoc laws), openWhiskerLeft_rightMul c cu cu']

theorem openWhiskerRight_mul_openWhiskerRight {W Y'' : Type} [Fintype W] [DecidableEq W] [Fintype Y''] [DecidableEq Y'']
    (A : Matrix (X × Y'') (X × Y') ℂ) (B : Matrix (X × Y') (X × Y) ℂ) :
    openWhiskerRight W A * openWhiskerRight W B = openWhiskerRight W (A * B) := by
  ext ⟨a, y, w⟩ ⟨b, y', w'⟩
  simp only [openWhiskerRight, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  by_cases hw : w = w' <;> simp [hw]

theorem openWhiskerRight_kron_one {W : Type} [Fintype W] [DecidableEq W] (S : Matrix X X ℂ) :
    openWhiskerRight W (S ⊗ₖ (1 : Matrix Y Y ℂ)) = S ⊗ₖ (1 : Matrix (Y × W) (Y × W) ℂ) := by
  ext ⟨a, y, w⟩ ⟨b, y', w'⟩
  simp only [openWhiskerRight, of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : y = y' <;> by_cases h2 : w = w' <;> simp [h1, h2]


theorem onSecondC_adjoint {T P Q : Type} [DecidableEq T] (g : Matrix P Q ℂ) :
    (onSecondC T g)ᴴ = onSecondC T gᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [onSecondC, conjTranspose_apply, of_apply]
  by_cases h : a = a'
  · subst h; simp
  · simp [h, Ne.symm h]

section Corner

variable {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D₁ D₁' D₂ : OpenedCarrierData laws std hV hp)

omit [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z] in
/-- The opened right action is the transported right action of the record. -/
theorem passRightAct_eq_openedRight (D : OpenedCarrierData laws std hV hp) (z : X → ℂ) :
    Record.passRightAct (refRegAlgebra laws) D.recPass z =
      openedRight m η D.c (frobeniusLeftAction m (Matrix.of fun g (_ : Unit) => z g)) := by
  rw [openedRight_eq_passRight D.c D.cu D.cu', SymPlGH.Evaluation.Odd.Codes.FrameChain.leftAction_unit_right laws]
  rfl

/-- **The right action through the passage commutes with the extension of a map of openings at the corner.** -/
theorem cornerExtend_right {φ : Matrix (Fin r × D₁'.Y) (Fin r × D₁.Y) ℂ}
    (hr : ∀ T ∈ regularAlg m laws, φ * D₁.rightW T = D₁'.rightW T * φ) (z : X → ℂ) :
    cornerExtend V φ * Record.passRightAct (refRegAlgebra laws) D₁.recPass z =
      Record.passRightAct (refRegAlgebra laws) D₁'.recPass z * cornerExtend V φ := by
  set T := frobeniusLeftAction m (Matrix.of fun g (_ : Unit) => z g)
  have hT : T ∈ regularAlg m laws := frobeniusLeftAction_intertwines _ _ laws.assoc
  rw [passRightAct_eq_openedRight, passRightAct_eq_openedRight]
  have e1 : D₁.Wᴴ * openedRight m η D₁.c T = D₁.rightW T * D₁.Wᴴ := by
    have h := D₁.proj_openedRight T
    calc D₁.Wᴴ * openedRight m η D₁.c T = D₁.Wᴴ * (D₁.W * D₁.Wᴴ * openedRight m η D₁.c T) := by
          rw [← Matrix.mul_assoc D₁.Wᴴ, ← Matrix.mul_assoc D₁.Wᴴ, D₁.W_iso, Matrix.one_mul]
      _ = D₁.rightW T * D₁.Wᴴ := by rw [h]; simp only [rightW, Matrix.mul_assoc]
  have e2 : D₁'.W * D₁'.rightW T = openedRight m η D₁'.c T * D₁'.W := D₁'.W_right T
  unfold cornerExtend
  rw [← D₁.W_adj, ← W]
  change D₁'.W * φ * D₁.Wᴴ * openedRight m η D₁.c T = openedRight m η D₁'.c T * (D₁'.W * φ * D₁.Wᴴ)
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc D₁'.W, hr T hT, ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]

/-- **The comparison of the openings carries a map tensored on the right with an identity to the map tensored on the
right with the identity of the carrier**, on the whole reference. -/
theorem cornerExtend_tensorMap_right {φ : Matrix (Fin r × D₁'.Y) (Fin r × D₁.Y) ℂ}
    (hr : ∀ T ∈ regularAlg m laws, φ * D₁.rightW T = D₁'.rightW T * φ) :
    cornerExtend V (tensorMap D₁' D₂ * (φ ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) *
        (tensorMap D₁ D₂)ᴴ) = openWhiskerRight D₂.Y (cornerExtend V φ) := by
  set Φ := cornerExtend V φ
  have hΦ : Φ = D₁'.W * φ * D₁.Wᴴ := by rw [D₁.W_adj]; rfl
  set P₁ := (V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)
  set P := (V * Vᴴ) ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)
  set P₀ := (V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)
  set J := jMat D₁ D₂
  set J' := jMat D₁' D₂
  have hmid : (D₁'.W ⊗ₖ D₂.W) * (φ ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) * (D₁.W ⊗ₖ D₂.W)ᴴ =
      (Φ ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) *
        ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, D₂.W_proj, hΦ]
  have hJ2 : J * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) = P₀ * J := by
    rw [← jMat_balanced D₁ D₂ hp, D₁.pass, jMat_left D₁ D₂ hp]
  have hnat : J' * (Φ ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) = openWhiskerRight D₂.Y Φ * J :=
    jt_natural_left' D₁.recPass D₁'.recPass Φ (cornerExtend_right D₁ D₁' hr)
  have hco : J * Jᴴ = 1 := jMat_coisometry D₁ D₂
  have hP : P = openWhiskerRight D₂.Y ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) :=
    (openWhiskerRight_kron_one _).symm
  have hP₀ : P₀ = openWhiskerRight D₂.Y P₁ := (openWhiskerRight_kron_one _).symm
  have hΦl : ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) * Φ = Φ := by
    rw [hΦ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D₁'.proj_W]
  have hΦr : Φ * P₁ = Φ := by
    have h := congrArg conjTranspose D₁.proj_W
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one] at h
    rw [hΦ, Matrix.mul_assoc, h]
  have h_vv : (V ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) _ ℂ)) = P :=
    cornerKron_mul _ _
  have hVV₀ : ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))ᴴ) * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) _ ℂ)) = P₀ := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one, cornerKron_mul]
  unfold cornerExtend
  unfold tensorMap
  rw [conjTranspose_mul, conjTranspose_mul]
  calc (V ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)) * J' * (D₁'.W ⊗ₖ D₂.W) *
          (φ ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) *
          ((D₁.W ⊗ₖ D₂.W)ᴴ * (Jᴴ * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))ᴴ))) *
        (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))
      = P * J' * ((D₁'.W ⊗ₖ D₂.W) * (φ ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) *
          (D₁.W ⊗ₖ D₂.W)ᴴ) * Jᴴ * P₀ := by
        rw [← h_vv, ← hVV₀]; simp only [Matrix.mul_assoc]
    _ = P * (J' * (Φ ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ))) *
          (((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) * Jᴴ) * P₀ := by
        rw [hmid]; simp only [Matrix.mul_assoc]
    _ = P * openWhiskerRight D₂.Y Φ * (J * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ
          ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)))) * Jᴴ * P₀ := by
        rw [hnat]; simp only [Matrix.mul_assoc]
    _ = P * openWhiskerRight D₂.Y Φ * P₀ * (J * Jᴴ) * P₀ := by
        rw [hJ2]; simp only [Matrix.mul_assoc]
    _ = openWhiskerRight D₂.Y Φ := by
        rw [hco, Matrix.mul_one, hP, hP₀, openWhiskerRight_mul_openWhiskerRight,
            openWhiskerRight_mul_openWhiskerRight, openWhiskerRight_mul_openWhiskerRight,
          hΦl, hΦr, hΦr]

omit [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z] in
/-- **The passage of the reference through a passed carrier carries the corner projection.** -/
theorem c_corner (D : OpenedCarrierData laws std hV hp) :
    D.c * ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ (V * Vᴴ)) * D.c := by
  have hcomm : ∀ a, V * Vᴴ * frobeniusLeftAction m a = frobeniusLeftAction m a * (V * Vᴴ) := fun a =>
    hV.central _ (frobeniusLeftAction_intertwines _ _ laws.assoc)
  have hR : frobRight m (V * Vᴴ * η) = V * Vᴴ := (eq_frobRight_of_comm laws _ hcomm).symm
  have h := D.pass
  unfold PassesCarrier openedRight at h
  rw [hR] at h
  calc D.c * ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ))
      = D.c * (D.cᴴ * ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ (V * Vᴴ)) * D.c) := by rw [h]
    _ = ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ (V * Vᴴ)) * D.c := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.cu', Matrix.one_mul]

/-- **The comparison of the openings carries a map tensored on the left with an identity to the map tensored on the
left through the passage of the reference**, on the whole reference. -/
theorem cornerExtend_tensorMap_left (D₂' : OpenedCarrierData laws std hV hp)
    {φ : Matrix (Fin r × D₂'.Y) (Fin r × D₂.Y) ℂ} (hl : CornerLeftComm m laws V φ) :
    cornerExtend V (tensorMap D₁ D₂' * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ φ) *
        (tensorMap D₁ D₂)ᴴ) = openWhiskerLeft D₁.c (cornerExtend V φ) := by
  set Φ := cornerExtend V φ
  have hΦ : Φ = D₂'.W * φ * D₂.Wᴴ := by rw [D₂.W_adj]; rfl
  set P := (V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)
  set P₀ := (V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)
  set J := jMat D₁ D₂
  set J' := jMat D₁ D₂'
  have hmid : (D₁.W ⊗ₖ D₂'.W) * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ φ) * (D₁.W ⊗ₖ D₂.W)ᴴ =
      (((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂'.Y) (X × D₂'.Y) ℂ)) *
        ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Φ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    rw [D₁.W_proj, hΦ]
  have hJ1 : J' * (((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂'.Y) (X × D₂'.Y) ℂ)) = P * J' :=
    jMat_left D₁ D₂' hp
  have hlin : LeftLin m Φ := leftLin_cornerExtend laws hV hl
  have hnat : J' * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Φ) = openWhiskerLeft D₁.c Φ * J :=
    jt_whiskerLeft D₁.c D₁.cu D₁.cu' hlin
  have hco : J * Jᴴ = 1 := jMat_coisometry D₁ D₂
  have hVh : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hΦl : ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂'.Y D₂'.Y ℂ)) * Φ = Φ := by
    rw [hΦ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D₂'.proj_W]
  have hΦr : Φ * ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = Φ := by
    have h := congrArg conjTranspose D₂.proj_W
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one] at h
    rw [hΦ, Matrix.mul_assoc, h]
  have eL : P * (passFirstC D₁.c D₂'.Y)ᴴ =
      (passFirstC D₁.c D₂'.Y)ᴴ * onSecondC D₁.Y ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂'.Y D₂'.Y ℂ)) := by
    have e := congrArg conjTranspose (passFirstC_wire (Y := D₂'.Y) (V * Vᴴ) (c_corner D₁))
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, onSecondC_adjoint,
      conjTranspose_kronecker, conjTranspose_one, hVh] at e
    exact e
  have eR : passFirstC D₁.c D₂.Y * P₀ =
      onSecondC D₁.Y ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * passFirstC D₁.c D₂.Y :=
    passFirstC_wire (Y := D₂.Y) (V * Vᴴ) (c_corner D₁)
  have hPl : P * openWhiskerLeft D₁.c Φ = openWhiskerLeft D₁.c Φ := by
    unfold openWhiskerLeft
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eL, Matrix.mul_assoc _ (onSecondC _ _) (onSecondC _ Φ),
      onSecondC_mul, hΦl]
  have hPr : openWhiskerLeft D₁.c Φ * P₀ = openWhiskerLeft D₁.c Φ := by
    unfold openWhiskerLeft
    rw [Matrix.mul_assoc, eR, ← Matrix.mul_assoc, Matrix.mul_assoc _ (onSecondC _ Φ) (onSecondC _ _),
      onSecondC_mul, hΦr]
  have h_vv : (V ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) _ ℂ)) = P :=
    cornerKron_mul _ _
  have hVV₀ : ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))ᴴ) * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) _ ℂ)) = P₀ := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one, cornerKron_mul]
  unfold cornerExtend tensorMap
  rw [conjTranspose_mul, conjTranspose_mul]
  calc (V ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)) * J' * (D₁.W ⊗ₖ D₂'.W) *
          ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ φ) *
          ((D₁.W ⊗ₖ D₂.W)ᴴ * (Jᴴ * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))ᴴ))) *
        (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))
      = P * J' * ((D₁.W ⊗ₖ D₂'.W) * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ φ) *
          (D₁.W ⊗ₖ D₂.W)ᴴ) * Jᴴ * P₀ := by
        rw [← h_vv, ← hVV₀]; simp only [Matrix.mul_assoc]
    _ = P * (J' * (((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂'.Y) (X × D₂'.Y) ℂ))) *
          ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Φ) * Jᴴ * P₀ := by
        rw [hmid]; simp only [Matrix.mul_assoc]
    _ = P * P * (J' * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ Φ)) * Jᴴ * P₀ := by
        rw [hJ1]; simp only [Matrix.mul_assoc]
    _ = P * P * openWhiskerLeft D₁.c Φ * (J * Jᴴ) * P₀ := by
        rw [hnat]; simp only [Matrix.mul_assoc]
    _ = openWhiskerLeft D₁.c Φ := by
        rw [hco, Matrix.mul_one, Matrix.mul_assoc P, hPl, hPl, hPr]

end OpenedCarrierData

end Corner

end SymPlGH.Evaluation.Odd.Fine
