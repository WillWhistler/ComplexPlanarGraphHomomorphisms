module

public import SymPlGH.Evaluation.Odd.Fine.CarrierTensorIso
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.BalancedCoherence
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorUnit
public import SymPlGH.Evaluation.Odd.Structure.PositionLaws

/-!
# The middle action of a central element on an opened tensor product (Section 44)

Lemma 15.16 (for any opposite slot `i`, right multiplication by its
point on `M = zW` is read by merging that slot and capping the passage at the output point. On a
coefficient `b ⊗ x` its formula before the `z` cut is the sum of `b γ_i(e_J) ⊗ C_J x` over slot
colours; in the chart `p𝒜 ⊗_K pN'p` of `E_p` this action is the unit in the first factor times the opened right
outer action at copy `k`),
Lemmas 13.19 and 13.25 (the right action through the passage; the tensor rule).

For carriers opened at a component and an element `T` of the reference that is central in it, the
right action of `z = Vᴴ T V` on the first factor of `F(Y) ⊗_K F(Y')`, read on `F(Y ⊗ Y')` through the
comparison `F(Y) ⊗_K F(Y') ≅ F(Y ⊗ Y')`, is the right action of `z` on `F(Y)` tensored with the
identity of `Y'`:

* `Record.passRightAct_comm_central`: the right action of a central element commutes with every
  right action;
* `Record.jt_middle_central`: the multiplication map carries the right action of a central element
  on the first factor to the right action on the first factor of the product;
* `OpenedCarrierData.rightMulR_eq_of_central`, `OpenedCarrierData.jMat_middle`,
  `OpenedCarrierData.tensorMap_middle`: the same for the opened multiplication map and for the
  comparison `g` compressed to the component;
* `OpenedCarrierData.mat_unitRight_letter`: the right action of `z` on the opened carrier is
  `rightW T`;
* `OpenedCarrierData.tensorIso_middle`, `carrierTensorIso_middle`:
  `mat (Φ⁻¹ ≫ (r_{F(Y)}(z) ▷ F(Y')) ≫ Φ) = (rightW T ⊗ 1)` reassociated to `Fin r × (Y × Y')`;
* `OuterOpening.position_middle`: the same for the position of a point carrying the point flips at a
  slot of the joint old opening.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

namespace Record

open Matrix
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The right action of a central element commutes with every right action.** -/
theorem passRightAct_comm_central (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜)
    (z : Λ → 𝕜) (central : leftMulR A z = rightMulR A z) (t : Λ) :
    passRightAct A P (Pi.single t 1) * passRightAct A P z =
      passRightAct A P z * passRightAct A P (Pi.single t 1) := by
  rw [passRightAct_single_mul A hA, passRightAct_eq_sum A P z, Finset.sum_mul]
  have e : ∀ s, (z s • passRightAct A P (Pi.single s 1)) * passRightAct A P (Pi.single t 1) =
      ∑ t₂, (z s * leftMulR A (Pi.single t 1) t₂ s) • passRightAct A P (Pi.single t₂ 1) := by
    intro s
    rw [Matrix.smul_mul, passRightAct_single_mul A hA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t₂ _ => by rw [smul_smul]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hc := congrFun (congrFun central t₂) t
  simp only [leftMulR, rightMulR, Matrix.of_apply] at hc ⊢
  rw [hc]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Entries of `J̃ (M ⊗ 1)`. -/
theorem jt_mul_kron_apply (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (M : Matrix (Λ × Y) (Λ × Y) 𝕜)
    (i : Λ) (w : Y) (w' : Y') (a : Λ) (y : Y) (b : Λ) (y' : Y') :
    (jt A P Y' * (M ⊗ₖ (1 : Matrix (Λ × Y') (Λ × Y') 𝕜))) (i, (w, w')) ((a, y), (b, y')) =
      (passRightAct A P (Pi.single b 1) * M) (i, w) (a, y) * if w' = y' then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (b, y')]
  · simp only [jt, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    ring
  · intro q' _ hq
    simp [kroneckerMap_apply, hq]
  · simp

/-- Entries of `(M ⊗ 1) J̃`, with `M ⊗ 1` reassociated. -/
theorem submatrix_kron_mul_jt_apply (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜)
    (M : Matrix (Λ × Y) (Λ × Y) 𝕜) (i : Λ) (w : Y) (w' : Y') (a : Λ) (y : Y) (b : Λ) (y' : Y') :
    ((M ⊗ₖ (1 : Matrix Y' Y' 𝕜)).submatrix (Equiv.prodAssoc Λ Y Y').symm (Equiv.prodAssoc Λ Y Y').symm *
        jt A P Y') (i, (w, w')) ((a, y), (b, y')) =
      (M * passRightAct A P (Pi.single b 1)) (i, w) (a, y) * if w' = y' then 1 else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single w']
  · simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one, jt, Matrix.of_apply]
    ring
  · intro u' _ hu
    simp [Matrix.submatrix_apply, kroneckerMap_apply, Ne.symm hu]
  · simp

/-- **The middle action of a central element**: on the multiplication map, the right action of a
central element on the first factor is its right action on the first factor of the product. -/
theorem jt_middle_central (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜)
    (central : leftMulR A z = rightMulR A z) :
    jt A P Y' * (passRightAct A P z ⊗ₖ (1 : Matrix (Λ × Y') (Λ × Y') 𝕜)) =
      (passRightAct A P z ⊗ₖ (1 : Matrix Y' Y' 𝕜)).submatrix (Equiv.prodAssoc Λ Y Y').symm
        (Equiv.prodAssoc Λ Y Y').symm * jt A P Y' := by
  ext ⟨i, w, w'⟩ ⟨⟨a, y⟩, ⟨b, y'⟩⟩
  rw [jt_mul_kron_apply, submatrix_kron_mul_jt_apply, passRightAct_comm_central A hA P z central b]

end Record

namespace Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

include laws in
/-- **A central element of the reference is also its right multiplication**: `R_(T η) = T`. -/
theorem rightMulR_eq_of_central {T : Matrix X X ℂ} (central : ∀ T' ∈ regularAlg m laws, T * T' = T' * T) :
    Record.rightMulR (refRegAlgebra laws) (fun g => (T * η) g ()) = T := by
  ext i a
  set ea : Matrix X Unit ℂ := Matrix.of fun x _ => if x = a then 1 else 0 with hea
  have hmem : frobeniusLeftAction m ea ∈ regularAlg m laws :=
    frobeniusLeftAction_intertwines m ea laws.assoc
  have h1 : frobeniusLeftAction m ea * η = ea := leftAction_unit laws ea
  have h2 : (frobeniusLeftAction m ea * (T * η)) i () = T i a := by
    rw [← Matrix.mul_assoc, ← central _ hmem, Matrix.mul_assoc, h1, Matrix.mul_apply]
    simp [hea]
  rw [← h2, Matrix.mul_apply]
  simp only [Record.rightMulR, refRegAlgebra, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [Structure.frobeniusLeftAction_apply]
  simp [hea]

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- The right action of the corner in the coordinates `W`, moved past `Wᴴ`. -/
theorem rightW_mul_Wadj (T : Matrix X X ℂ) : D₁.rightW T * D₁.Wᴴ = D₁.Wᴴ * openedRight m η D₁.c T := by
  calc D₁.rightW T * D₁.Wᴴ = D₁.Wᴴ * (openedRight m η D₁.c T * (D₁.W * D₁.Wᴴ)) := by
        simp only [rightW, Matrix.mul_assoc]
    _ = D₁.Wᴴ * (D₁.W * D₁.Wᴴ) * openedRight m η D₁.c T := by
        rw [← D₁.proj_openedRight]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, D₁.W_iso, Matrix.one_mul]

/-- **The opened multiplication map carries the right action of a central element on the first
factor to the right action on the first factor of the product.** -/
theorem jMat_middle {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws)
    (central : ∀ T' ∈ regularAlg m laws, T * T' = T' * T) :
    jMat D₁ D₂ * (openedRight m η D₁.c T ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) =
      (openedRight m η D₁.c T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).submatrix (Equiv.prodAssoc X D₁.Y D₂.Y).symm
        (Equiv.prodAssoc X D₁.Y D₂.Y).symm * jMat D₁ D₂ := by
  have hc : Record.leftMulR (refRegAlgebra laws) (fun g => (T * η) g ()) =
      Record.rightMulR (refRegAlgebra laws) (fun g => (T * η) g ()) := by
    rw [leftMulR_eq_of_mem hT, rightMulR_eq_of_central central]
  rw [openedRight_eq_passRight (laws := laws) D₁.c D₁.cu D₁.cu' T]
  exact Record.jt_middle_central (refRegAlgebra laws) (refRegAlgebra_assoc laws) D₁.recPass _ hc

/-- **The compressed comparison carries the right action of a central element on the first factor
to the right action on the first factor of the tensor carrier.** -/
theorem tensorMap_middle {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws)
    (central : ∀ T' ∈ regularAlg m laws, T * T' = T' * T) :
    tensorMap D₁ D₂ * (D₁.rightW T ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      (D₁.rightW T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).submatrix (Equiv.prodAssoc (Fin r) D₁.Y D₂.Y).symm
        (Equiv.prodAssoc (Fin r) D₁.Y D₂.Y).symm * tensorMap D₁ D₂ := by
  have e1 : (D₁.W ⊗ₖ D₂.W) * (D₁.rightW T ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      (openedRight m η D₁.c T ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) * (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, W_right, Matrix.mul_one, Matrix.one_mul]
  have hV' : (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      ((Vᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).submatrix
        (Equiv.prodAssoc (Fin r) D₁.Y D₂.Y).symm (Equiv.prodAssoc X D₁.Y D₂.Y).symm := by
    rw [kronecker_assoc', one_kronecker_one]
  have e2 : (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
      (openedRight m η D₁.c T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).submatrix (Equiv.prodAssoc X D₁.Y D₂.Y).symm
        (Equiv.prodAssoc X D₁.Y D₂.Y).symm =
      (D₁.rightW T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).submatrix (Equiv.prodAssoc (Fin r) D₁.Y D₂.Y).symm
        (Equiv.prodAssoc (Fin r) D₁.Y D₂.Y).symm * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) := by
    rw [hV', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, ← W_adj, rightW_mul_Wadj]
  unfold tensorMap
  calc (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) *
        (D₁.rightW T ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (jMat D₁ D₂ *
          (openedRight m η D₁.c T ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ))) * (D₁.W ⊗ₖ D₂.W) := by
        rw [Matrix.mul_assoc _ (D₁.W ⊗ₖ D₂.W), e1]; simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          (openedRight m η D₁.c T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).submatrix (Equiv.prodAssoc X D₁.Y D₂.Y).symm
            (Equiv.prodAssoc X D₁.Y D₂.Y).symm * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) := by
        rw [jMat_middle D₁ D₂ hT central]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]

/-- **The right action of a central element of the reference on the opened carrier** is `rightW`. -/
theorem mat_unitRight_letter (D : OpenedCarrierData laws std hV hp) (T : regularAlg m laws)
    (hz : ∀ a, (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV) * a = a * ⟨cornerHom hV T, T, rfl⟩) :
    BimCat.mat (unitRight (BimCat.centralUnit _ hz) D.letter) = D.rightW (T : Matrix X X ℂ) := by
  rw [BimCat.mat_unitRight]
  refine (Supported.cornerRight_mk D.supported T).trans ?_
  change (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c T * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = _
  rw [rightW, W_adj]
  rfl

/-- **The middle action of a central element** (the proof of Lemma 15.16): through the comparison
`Φ : F(Y) ⊗_K F(Y') ≅ F(Y ⊗ Y')`, the right action of `z = Vᴴ T V` on the first factor is the right
action of `z` on `F(Y)` tensored with the identity of `Y'`, reassociated to `Fin r × (Y × Y')`. -/
theorem tensorIso_middle (c₃ hc passMul pass) (T : regularAlg m laws)
    (central : ∀ T' ∈ regularAlg m laws, (T : Matrix X X ℂ) * T' = T' * T)
    (hz : ∀ a, (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV) * a = a * ⟨cornerHom hV T, T, rfl⟩) :
    BimCat.mat ((tensorIso D₁ D₂ c₃ hc passMul pass).inv ≫
        (unitRight (BimCat.centralUnit _ hz) D₁.letter ▷ D₂.letter) ≫
        (tensorIso D₁ D₂ c₃ hc passMul pass).hom) =
      (D₁.rightW (T : Matrix X X ℂ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).submatrix
        (Equiv.prodAssoc (Fin r) D₁.Y D₂.Y).symm (Equiv.prodAssoc (Fin r) D₁.Y D₂.Y).symm := by
  have hbal : ∀ a, tensorMapB D₁ D₂ c₃ hc passMul pass * (D₁.letter.bim.right (op a) ⊗ₖ
      (1 : Matrix D₂.letter.bim.ι D₂.letter.bim.ι ℂ)) =
      tensorMapB D₁ D₂ c₃ hc passMul pass *
        ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ D₂.letter.bim.left a) :=
    fun a => by
      rw [letter_right, letter_left, unop_op]
      exact tensorMap_balanced D₁ D₂ (Supported.pre a).2
  have hTP : tensorMapB D₁ D₂ c₃ hc passMul pass *
      D₁.letter.bim.balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability =
      tensorMapB D₁ D₂ c₃ hc passMul pass :=
    D₁.letter.bim.mul_balancing_of_balanced D₂.letter.bim _ _ hbal
  have hPT : D₁.letter.bim.balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability *
      (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ = (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ := by
    rw [← D₁.letter.bim.balancing_conjTranspose D₂.letter.bim, ← conjTranspose_mul, hTP]
  have hEE := (BimCat.bc D₁.letter D₂.letter).range
  have hmid : BimCat.mat ((tensorIso D₁ D₂ c₃ hc passMul pass).inv ≫
        (unitRight (BimCat.centralUnit _ hz) D₁.letter ▷ D₂.letter) ≫
        (tensorIso D₁ D₂ c₃ hc passMul pass).hom) =
      tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E *
        ((BimCat.bc D₁.letter D₂.letter).Eᴴ *
          (BimCat.mat (unitRight (BimCat.centralUnit _ hz) D₁.letter) ⊗ₖ
            (1 : Matrix D₂.letter.bim.ι D₂.letter.bim.ι ℂ)) * (BimCat.bc D₁.letter D₂.letter).E) *
        (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E)ᴴ := rfl
  have hcut : tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E *
        ((BimCat.bc D₁.letter D₂.letter).Eᴴ *
          (BimCat.mat (unitRight (BimCat.centralUnit _ hz) D₁.letter) ⊗ₖ
            (1 : Matrix D₂.letter.bim.ι D₂.letter.bim.ι ℂ)) * (BimCat.bc D₁.letter D₂.letter).E) *
        (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E)ᴴ =
      tensorMapB D₁ D₂ c₃ hc passMul pass *
        (BimCat.mat (unitRight (BimCat.centralUnit _ hz) D₁.letter) ⊗ₖ
          (1 : Matrix D₂.letter.bim.ι D₂.letter.bim.ι ℂ)) * (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (BimCat.bc D₁.letter D₂.letter).E (BimCat.bc D₁.letter D₂.letter).Eᴴ
        (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ, hEE, hPT,
      ← Matrix.mul_assoc (BimCat.bc D₁.letter D₂.letter).E (BimCat.bc D₁.letter D₂.letter).Eᴴ, hEE,
      ← Matrix.mul_assoc (tensorMapB D₁ D₂ c₃ hc passMul pass)
        (D₁.letter.bim.balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability), hTP]
  rw [hmid, hcut, mat_unitRight_letter D₁ T hz]
  show tensorMap D₁ D₂ * (D₁.rightW (T : Matrix X X ℂ) ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) *
    (tensorMap D₁ D₂)ᴴ = _
  rw [tensorMap_middle D₁ D₂ T.2 central, Matrix.mul_assoc, tensorMap_coisometry, Matrix.mul_one]

end OpenedCarrierData

section Resolution

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] (P : F.Carrier Y) (Q : F.Carrier Z)
  {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ} (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)

/-- **The middle action of a central element on a slot resolution** (the proof of Lemma 15.16):
`mat (Φ⁻¹ ≫ (r_{F(P)}(z) ▷ F(Q)) ≫ Φ) = (r_{F(P)}(z) ⊗ 1)`, reassociated to `Fin r × (Y × Z)`, for
`z = Vᴴ T V` with `T` central in the reference. -/
theorem carrierTensorIso_middle (passP passQ passPQ) (T : R.refAlg)
    (central : ∀ T' ∈ R.refAlg, (T : Matrix (Fin k) (Fin k) ℂ) * T' = T' * T)
    (hz : ∀ a, (⟨cornerHom hV' T, T, rfl⟩ : cornerAlg hV') * a = a * ⟨cornerHom hV' T, T, rfl⟩) :
    BimCat.mat ((carrierTensorIso R P Q hV' hp' passP passQ passPQ).inv ≫
        (unitRight (BimCat.centralUnit _ hz) (carrierData R P hV' hp' passP).letter ▷
          (carrierData R Q hV' hp' passQ).letter) ≫
        (carrierTensorIso R P Q hV' hp' passP passQ passPQ).hom) =
      (BimCat.mat (unitRight (BimCat.centralUnit _ hz) (carrierData R P hV' hp' passP).letter) ⊗ₖ
          (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc (Fin r') Y Z).symm
        (Equiv.prodAssoc (Fin r') Y Z).symm := by
  rw [OpenedCarrierData.mat_unitRight_letter]
  exact OpenedCarrierData.tensorIso_middle (carrierData R P hV' hp' passP) (carrierData R Q hV' hp' passQ)
    (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) passPQ T
    central hz

end Resolution

end Fine

namespace OuterOpening

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y Z : Type}
  [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] (P : F.Carrier Y) (Q : F.Carrier Z) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)

/-- **The middle action of a position** (the proof of Lemma 15.16): for a point `x` carrying the
point flips and a slot `i`, the right action of the position `z_i(x)` on the first factor of
`F(P) ⊗_K F(Q)`, read on `F(P ⊗ Q)`, is the right action of `z_i(x)` on `F(P)` tensored with the
identity of `Q`. -/
theorem position_middle (passP passQ passPQ) {s : σ} {x : F.X s} (flips : F.PointFlips s x)
    (i : Fin (O.n + 2)) :
    BimCat.mat ((carrierTensorIso O.res P Q hV hp passP passQ passPQ).inv ≫
        (unitRight (O.unitPos hV flips i) (carrierData O.res P hV hp passP).letter ▷
          (carrierData O.res Q hV hp passQ).letter) ≫
        (carrierTensorIso O.res P Q hV hp passP passQ passPQ).hom) =
      ((carrierData O.res P hV hp passP).rightW (O.position x i : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc (Fin r) Y Z).symm
        (Equiv.prodAssoc (Fin r) Y Z).symm :=
  OpenedCarrierData.tensorIso_middle (carrierData O.res P hV hp passP) (carrierData O.res Q hV hp passQ)
    (F.compPass (P.tensor Q) O.sort O.res.ι) (CodeFamily.compPass_tensor O.res P Q) (O.res.compPass_mul' _)
    passPQ (O.position x i) (O.position_central flips i) (O.cornerPos_central hV flips i)

end OuterOpening

end SymPlGH.Evaluation.Odd
