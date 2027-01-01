module

public import SymPlGH.Evaluation.Odd.Fine.CarrierEncodings
public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary
public import SymPlGH.Evaluation.Odd.Fine.PairCut
public import SymPlGH.Evaluation.Odd.Record.LineCups
public import SymPlGH.Decision.Compile.Bal.OddCol.FlatBend

/-!
# The encodings of the genuine dual through the unitary dual comparison (Section 44)

Section 44 (`j(p) = η ⊗ p`), Lemma 13.19 (the genuine dual of an opened carrier is
the opening of its dual carrier).

For two carriers `P`, `Q` on one coordinate set with the copy cap `∑_y ⟨e_y ⊗ e_y|` and the copy cup
`∑_y |e_y ⊗ e_y⟩`:

* `carrierTensorIso_inv_carrierEnc`: the comparison of the openings carries `j_{P ⊗ Q}(e_y ⊗ e_{y'})` to
  `j_P(e_y) ⋆ j_Q(e_{y'})`;
* `carrierCoev_copy_unitVec`: **the opened copy cup at the unit is `∑_y j_P(e_y) ⋆ j_Q(e_y)`**;
* `W_carrierEnc`: an encoding in the coordinates `W` of the opening is `η ⊗ e_y`, at a full corner;
* `presentLeft_balancedVec_carrierEnc`: the free presentation on the left reads the balanced class `j_P(e_y) ⋆ w` as
  `e_y ⊗ w`, so the balanced classes on the left of the encodings determine their right factors
  (`eq_of_sum_balancedVec_carrierEnc`);
* `dualCarrierHom_carrierEnc`: **the unitary comparison of the genuine dual of `F(P)` with `F(Q)` carries the
  conjugate encodings `j_P(e_y)ᵛ` to the encodings `j_Q(e_y)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Compile.Bal.OddCol (mat_whiskerLeft_balancedVec)
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

section Present

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)
  (Z : BimCat (cornerRefFrobenius hV))

/-- **The free presentation on the left reads `j(e_y) ⋆ w` as `e_y ⊗ w`.** -/
theorem presentLeft_balancedVec_carrierEnc (y : Y) (w : Z.bim.ι → ℂ) :
    presentLeft R hV hp P Z pP *ᵥ balancedVec (M := FO R hV hp P pP) (N := Z) (carrierEnc R hV hp P pP y) w =
      fun q => (if q.1 = y then 1 else 0) * w q.2 := by
  set B := (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability
  set U := unitTensor R hV hp P pP ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)
  have hB : B * B = B := (FO R hV hp P pP).bim.balancing_idem Z.bim _
  have hBh : Bᴴ = B := (FO R hV hp P pP).bim.balancing_conjTranspose Z.bim _
  have hcoiso : Uᴴ * B * U = 1 := by
    have h := presentMap_coisometry R hV hp P Z pP
    change Uᴴ * B * (Uᴴ * B)ᴴ = 1 at h
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hBh, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB] at h
    rwa [← Matrix.mul_assoc] at h
  have hx : (fun p : (FO R hV hp P pP).bim.ι × Z.bim.ι => carrierEnc R hV hp P pP y p.1 * w p.2) =
      U *ᵥ fun q : Y × Z.bim.ι => (if q.1 = y then 1 else 0) * w q.2 := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, U]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single p.2]
      · simp only [↓reduceIte, mul_one, one_mul]
        rfl
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    · intro y' _ hy'
      simp [hy']
    · simp
  change (presentMap R hV hp P Z pP * (BimCat.bc (FO R hV hp P pP) Z).E) *ᵥ
      ((BimCat.bc (FO R hV hp P pP) Z).Eᴴ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, (BimCat.bc (FO R hV hp P pP) Z).range, hx, Matrix.mulVec_mulVec]
  change (Uᴴ * B * B * U) *ᵥ _ = _
  rw [Matrix.mul_assoc Uᴴ B B, hB, hcoiso, Matrix.one_mulVec]

/-- **An encoding in the coordinates `W` of the opening is `η ⊗ e_y`**, at a full corner. -/
theorem W_carrierEnc (h_vv : V * Vᴴ = 1) (y : Y) :
    (carrierData R P hV hp pP).W *ᵥ carrierEnc R hV hp P pP y =
      fun q => R.unitCol q.1 () * if q.2 = y then 1 else 0 := by
  have hcol : V *ᵥ (fun a => (Vᴴ * R.unitCol) a ()) = fun i => R.unitCol i () := by
    funext i
    have h := congrFun (congrFun (show V * (Vᴴ * R.unitCol) = R.unitCol by
      rw [← Matrix.mul_assoc, h_vv, Matrix.one_mul]) i) ()
    rw [Matrix.mul_apply] at h
    exact h
  have e := kronecker_mulVec_prod V (1 : Matrix Y Y ℂ) (fun a => (Vᴴ * R.unitCol) a ())
    (fun y' => if y' = y then (1 : ℂ) else 0)
  rw [Matrix.one_mulVec, hcol] at e
  exact e

/-- **The balanced classes on the left of the encodings determine their right factors.** -/
theorem eq_of_sum_balancedVec_carrierEnc (a b : Y → Z.bim.ι → ℂ)
    (h : ∑ y, balancedVec (M := FO R hV hp P pP) (N := Z) (carrierEnc R hV hp P pP y) (a y) =
      ∑ y, balancedVec (M := FO R hV hp P pP) (N := Z) (carrierEnc R hV hp P pP y) (b y)) : a = b := by
  have hsum : ∀ c : Y → Z.bim.ι → ℂ, presentLeft R hV hp P Z pP *ᵥ
      (∑ y, balancedVec (M := FO R hV hp P pP) (N := Z) (carrierEnc R hV hp P pP y) (c y)) =
        fun q => c q.1 q.2 := by
    intro c
    have e1 := Matrix.mulVec_sum (presentLeft R hV hp P Z pP) Finset.univ
      (fun y => balancedVec (M := FO R hV hp P pP) (N := Z) (carrierEnc R hV hp P pP y) (c y))
    have e2 : ∑ y, presentLeft R hV hp P Z pP *ᵥ
        balancedVec (M := FO R hV hp P pP) (N := Z) (carrierEnc R hV hp P pP y) (c y) =
          ∑ y, fun q : Y × Z.bim.ι => (if q.1 = y then (1 : ℂ) else 0) * c y q.2 :=
      Finset.sum_congr rfl fun y _ => presentLeft_balancedVec_carrierEnc R hV hp P pP Z y (c y)
    have e3 : (∑ y, fun q : Y × Z.bim.ι => (if q.1 = y then (1 : ℂ) else 0) * c y q.2) =
        fun q => c q.1 q.2 := by
      refine funext fun q => ?_
      rw [Finset.sum_apply]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact e1.trans (e2.trans e3)
  funext y z
  exact congrFun ((hsum a).symm.trans ((congrArg (presentLeft R hV hp P Z pP *ᵥ ·) h).trans (hsum b))) (y, z)

end Present

section Copy

variable {W : Type} [Fintype W] [DecidableEq W] (P Q : F.Carrier W)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q)
    (coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ))
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))

/-- **The comparison of the openings carries the encoding of `(y, y')` to `j_P(e_y) ⋆ j_Q(e_{y'})`** (Section 44, the
unit passage `j(p) ⋆ j(q) = j(p ⊗ q)`). -/
theorem carrierTensorIso_inv_carrierEnc (y y' : W) :
    mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv *ᵥ carrierEnc R hV hp (P.tensor Q) pPQ (y, y') =
      balancedVec (M := FO R hV hp P pP) (N := FO R hV hp Q pQ) (carrierEnc R hV hp P pP y)
        (carrierEnc R hV hp Q pQ y') := by
  have h := congrArg Matrix.conjTranspose (unitTensor_carrierTensorIso R hV hp P Q pP pQ pPQ)
  have l := Matrix.conjTranspose_mul (unitTensor R hV hp (P.tensor Q) pPQ)ᴴ
    (mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)
  have r := Matrix.conjTranspose_mul (unitTensor R hV hp P pP ⊗ₖ unitTensor R hV hp Q pQ)ᴴ
    (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).E
  rw [conjTranspose_conjTranspose] at l r
  have h3 : mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv * unitTensor R hV hp (P.tensor Q) pPQ =
      (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).Eᴴ *
        (unitTensor R hV hp P pP ⊗ₖ unitTensor R hV hp Q pQ) := l.symm.trans (h.trans r)
  exact congrArg (fun A => fun i => A i (y, y')) h3

/-- **The opened copy cup at the unit is `∑_y j_P(e_y) ⋆ j_Q(e_y)`** (Section 44, the coordinate cup). -/
theorem carrierCoev_copy_unitVec :
    mat (carrierCoev R hV hp P Q hcup pP pQ pU pPQ) *ᵥ unitVec (cornerRefFrobenius hV) =
      ∑ y, balancedVec (M := FO R hV hp P pP) (N := FO R hV hp Q pQ) (carrierEnc R hV hp P pP y)
        (carrierEnc R hV hp Q pQ y) := by
  -- the unit, read on the opened unit carrier
  have h1 : mat (unitCarrierIso R hV hp pU).hom *ᵥ unitVec (cornerRefFrobenius hV) =
      fun q : Fin r × Unit => (Vᴴ * R.unitCol) q.1 () :=
    (BimCat.seedHom_mulVec_unitVec _ _ (OpenedCarrierData.seedVec_central
      (compPass_unitC_passesLiterally R hV hp pU))).trans (funext fun (q : Fin r × Unit) => by
        obtain ⟨a, ⟨⟩⟩ := q
        change (Vᴴ * R.unitCol) a () * (1 : Matrix Unit Unit ℂ) () () = (Vᴴ * R.unitCol) a ()
        rw [Matrix.one_apply_eq, mul_one])
  -- the copy cup on the opened unit
  have h2 : mat (carrierHom R hV hp hcup pU pPQ) *ᵥ (fun q : Fin r × Unit => (Vᴴ * R.unitCol) q.1 ()) =
      fun q : Fin r × (W × W) => (Vᴴ * R.unitCol) q.1 () * if q.2.1 = q.2.2 then 1 else 0 := by
    have hc : (coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ) *ᵥ (fun _ : Unit => (1 : ℂ)) =
        fun z : W × W => if z.1 = z.2 then 1 else 0 := by
      refine funext fun z => ?_
      obtain ⟨i, j⟩ := z
      simp only [Matrix.mulVec, dotProduct, Fintype.univ_punit, Finset.sum_singleton, mul_one]
      exact copy_mul_onesRowAdj i j
    have e := kronecker_mulVec_prod (1 : Matrix (Fin r) (Fin r) ℂ)
      (coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ) (fun a => (Vᴴ * R.unitCol) a ())
      (fun _ : Unit => (1 : ℂ))
    rw [Matrix.one_mulVec, hc] at e
    simp only [mul_one] at e
    exact e
  -- the diagonal of the opened product, split along the coordinates
  have hsplit : (fun q : Fin r × (W × W) => (Vᴴ * R.unitCol) q.1 () * if q.2.1 = q.2.2 then 1 else 0) =
      ∑ y, carrierEnc R hV hp (P.tensor Q) pPQ (y, y) := by
    refine funext fun q => ?_
    obtain ⟨a, i, j⟩ := q
    refine Eq.trans ?_ (Finset.sum_apply (a, (i, j)) Finset.univ
      (fun y => carrierEnc R hV hp (P.tensor Q) pPQ (y, y))).symm
    change (Vᴴ * R.unitCol) a () * (if i = j then 1 else 0) =
      ∑ y : W, (Vᴴ * R.unitCol) a () * if ((i, j) : W × W) = (y, y) then 1 else 0
    rw [← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro y _ hy
        exact ite_eq_right fun h => hy (Prod.mk.inj h).1.symm
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij]
      exact (Finset.sum_eq_zero fun y _ =>
        ite_eq_right fun h => hij ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)).symm
  change ((mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv * mat (carrierHom R hV hp hcup pU pPQ)) *
    mat (unitCarrierIso R hV hp pU).hom) *ᵥ unitVec (cornerRefFrobenius hV) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
  refine (congrArg (mat (carrierTensorIso R P Q hV hp pP pQ pPQ).inv *ᵥ ·) hsplit).trans ?_
  refine (Matrix.mulVec_sum _ _ _).trans ?_
  exact Finset.sum_congr rfl fun y _ => carrierTensorIso_inv_carrierEnc R hV hp P Q pP pQ pPQ y y

end Copy

section Dual

variable {W : Type} [Fintype W] [DecidableEq W] (P Q : F.Carrier W)
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F)
    (CodeFamily.Carrier.onesRow W * (coordinateCopy (C := W))ᴴ))
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q)
    (coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ))
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))
  (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι) (V * Vᴴ))
  (pUP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor P) sort R.ι) (V * Vᴴ))
  (pPU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V * Vᴴ))
  (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pPQ_P : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor P) sort R.ι) (V * Vᴴ))
  (pP_QP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor P)) sort R.ι) (V * Vᴴ))
  (pQP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Q.tensor P).tensor Q) sort R.ι) (V * Vᴴ))
  (pQ_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (snakeL : CodeFamily.Carrier.rightUnitorMat W * ((1 : Matrix W W ℂ) ⊗ₖ
      (CodeFamily.Carrier.onesRow W * (coordinateCopy (C := W))ᴴ)) *
      (CodeFamily.Carrier.assocMat W W W)ᴴ * ((coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ) ⊗ₖ
        (1 : Matrix W W ℂ)) * (CodeFamily.Carrier.leftUnitorMat W)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat W * ((CodeFamily.Carrier.onesRow W * (coordinateCopy (C := W))ᴴ) ⊗ₖ
      (1 : Matrix W W ℂ)) * CodeFamily.Carrier.assocMat W W W * ((1 : Matrix W W ℂ) ⊗ₖ
        (coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ)) *
      (CodeFamily.Carrier.rightUnitorMat W)ᴴ = 1)

/-- **The unitary comparison of the genuine dual of `F(P)` with `F(Q)` carries the conjugate encodings to the
encodings** Section 44, Lemma 13.19: `u(j_P(e_y)ᵛ) = j_Q(e_y)` for the copy cap and cup. -/
theorem dualCarrierHom_carrierEnc (y : W) :
    mat (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
      snakeR) *ᵥ star (carrierEnc R hV hp P pP y) = carrierEnc R hV hp Q pQ y := by
  have hcoev := dualCarrierHom_coev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
    snakeL snakeR copy_cap_gram copy_cup_gram
  have hL : mat ((carrierData R P hV hp pP).letter.dualCoev ≫ ((carrierData R P hV hp pP).letter ◁
      dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR)) *ᵥ
        unitVec (cornerRefFrobenius hV) =
      ∑ y, balancedVec (M := FO R hV hp P pP) (N := FO R hV hp Q pQ) (carrierEnc R hV hp P pP y)
        (mat (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
          snakeR) *ᵥ star (carrierEnc R hV hp P pP y)) := by
    rw [BimCat.mat_comp, ← Matrix.mulVec_mulVec]
    erw [carrierEnc_coev R hV hp P pP]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun y _ => mat_whiskerLeft_balancedVec _ _ _ _
  have hR := carrierCoev_copy_unitVec R hV hp P Q hcup pP pQ pU pPQ
  rw [hcoev] at hL
  have key := eq_of_sum_balancedVec_carrierEnc R hV hp P pP (FO R hV hp Q pQ) _ _ (hL.symm.trans hR)
  exact congrFun key y

end Dual

end SymPlGH.Evaluation.Odd.Fine
