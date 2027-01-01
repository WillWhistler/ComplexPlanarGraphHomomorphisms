module

public import SymPlGH.Evaluation.Odd.Fine.PresentCutTwo
public import SymPlGH.Evaluation.Odd.Fine.CarrierTensorIso
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut of a carrier map of two letters and its two-fold presentations (Lemma 15.16)

Lemma 15.16 (the construction of the lift: the projection `P_B` of a word of two letters
acting on the probe; the padding: the free presentations `pK ⊗ D_L` and `D_L ⊗ pK` of the cut probe,
letter by letter, the two consecutive contractions on two inputs being the free presentation of
`pF(D_L ⊗ D_L)`), the proof of Lemma 15.16 (the free presentation of an opening), and
Lemma 13.19 (`F(P) ⊗_K F(Q) ≅ F(P ⊗ Q)`).

* `OpenedCarrierData.tensorMap_unitMat`, the comparison
  of the openings carries the products of the unit vectors `1 ⊗ y` of two openings to the unit vectors of the
  opening of the tensor carrier; `unitTensor_carrierTensorIso`: `ûᴴ_{PQ} T = (û_P ⊗ û_Q)ᴴ E` through
  `T : F(P) ⊗ F(Q) ≅ F(P ⊗ Q)`;
* `BimTree.Shift.Q_mul_cmp`: a shift of bracketings reassociates the flat coordinates;
* `presentLeft_carrierTensorIso`, `presentRight_carrierTensorIso`: **the free presentations of
  `F(P ⊗ Q) ⊗ W` and of `W ⊗ F(P ⊗ Q)` through `T` are the iterated free presentations** after the
  associators;
* `pairMap`, `pairCut`: a carrier map `A` of `P ⊗ P` on `F(P) ⊗ F(P)` through `T`, and its cut on the two
  letters of the cut `D ↪ F(P)` by a position, unital, multiplicative and compatible with adjoints
  (`pairCut_id`, `pairCut_comp`, `adj_pairCut`), the product of the cuts on a product of carrier maps
  (`pairCut_kron`); `pairDescent`: its descent to the two probe letters, unital, multiplicative and compatible
  with adjoints for maps commuting with the cabled host passage; `pairCut_reads`, `pairCut_readsR`: **the two-fold
  presentations of the cut read `pairCut A` as `A`** (`ReadsCut₂`, `ReadsCutRight₂`);
* `psiMapMix`, `presentCutMix_eq`: the presentation of the cuts `D₁ ⊗ (D₂ ⊗ W)` of two letters of two carriers is
  the free presentation of `F(P₁ ⊗ P₂)` after the comparison `ψ : D₁ ⊗ (D₂ ⊗ W) → F(P₁ ⊗ P₂) ⊗ W`; `psiMap`,
  `presentCut₂_eq` are the case of one carrier;
* `readsCutMix_of_carrier`: **the presentations of the cuts read a map `g : D₁ ⊗ D₂ → D₂ ⊗ D₁` as a carrier map `T`
  of `P₁ ⊗ P₂ → P₂ ⊗ P₁` when `g` is the cut of the opening of `T`**; `pairCut_reads` is its case of one carrier.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Shift

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A shift reassociates the flat coordinates**: `Q w' cmp = σ Q w`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.BimTree.Shift.Q_mul_cmp {w w' : BimTree F} (S : BimTree.Shift w w') :
    BimTree.Q w' * S.cmp = OrderedCoordinateMatrix.ofEquiv S.σ * BimTree.Q w := by
  unfold BimTree.Shift.cmp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BimTree.Q_range, ← S.P_comm, Matrix.mul_assoc, BimTree.P_Q]

end Shift

section Generic

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

/-- The unit vectors `1 ⊗ y` of an opening. -/
def unitMat (D : OpenedCarrierData laws std hV hp) : Matrix (Fin r × D.Y) D.Y ℂ :=
  Matrix.of fun q y => (Vᴴ * η) q.1 () * if q.2 = y then 1 else 0

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- **The comparison of the openings carries the unit vectors of the two openings to those of the
opening of the tensor carrier**: `Φ ((1 ⊗ y₁) ⊗ (1 ⊗ y₂)) = 1 ⊗ (y₁ ⊗ y₂)`. -/
theorem tensorMap_unitMat (c₃ hc passMul pass) :
    tensorMap D₁ D₂ * (D₁.unitMat ⊗ₖ D₂.unitMat) = (tensor D₁ D₂ c₃ hc passMul pass).unitMat := by
  ext ⟨j, z₁, z₂⟩ ⟨y₁, y₂⟩
  have h := tensorMap_seedCol_right D₁ D₂ (Matrix.of fun (y : D₂.Y) (_ : Unit) => if y = y₂ then (1 : ℂ) else 0)
  have key : ∀ q : Fin r × D₂.Y, D₂.unitMat q y₂ =
      D₂.seedCol (Matrix.of fun (y : D₂.Y) (_ : Unit) => if y = y₂ then (1 : ℂ) else 0) q () := by
    intro q
    simp [seedCol, unitMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have hn : ∀ n : Fin r × D₁.Y, ∑ q : Fin r × D₂.Y, tensorMap D₁ D₂ (j, z₁, z₂) (n, q) * D₂.unitMat q y₂ =
      if (j, z₁) = n then (if z₂ = y₂ then (1 : ℂ) else 0) else 0 := by
    intro n
    have e := congrFun (congrFun h (j, z₁, z₂)) (n, ())
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply] at e
    rw [Finset.sum_comm] at e
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    simp only [key]
    rw [e]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply]
  have e2 : ∀ n : Fin r × D₁.Y, ∑ q : Fin r × D₂.Y, tensorMap D₁ D₂ (j, z₁, z₂) (n, q) *
      (D₁.unitMat n y₁ * D₂.unitMat q y₂) =
      D₁.unitMat n y₁ * (if (j, z₁) = n then (if z₂ = y₂ then (1 : ℂ) else 0) else 0) := by
    intro n
    rw [← hn n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [e2]
  rw [Finset.sum_eq_single (j, z₁) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  change D₁.unitMat (j, z₁) y₁ * (if (j, z₁) = (j, z₁) then (if z₂ = y₂ then (1 : ℂ) else 0) else 0) =
    (Vᴴ * η) j () * (if (z₁, z₂) = (y₁, y₂) then 1 else 0)
  simp only [unitMat, Matrix.of_apply, ite_true]
  by_cases h1 : z₁ = y₁ <;> by_cases h2 : z₂ = y₂ <;> simp [h1, h2]

/-- The unit vectors of an opening, in the coordinates of its letter. -/
def unitVec (D : OpenedCarrierData laws std hV hp) : Matrix D.letter.bim.ι D.Y ℂ := D.unitMat

/-- **The classes of the products of unit vectors through the tensor isomorphism**:
`(û₁ ⊗ û₂)ᴴ Φᴴ T = (û₁ ⊗ û₂)ᴴ E` (`Φᴴ Φ` is the balancing projection). -/
theorem unitVec_tensorIso (c₃ hc passMul pass) :
    (D₁.unitVec ⊗ₖ D₂.unitVec)ᴴ * (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ *
        BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom =
      (D₁.unitVec ⊗ₖ D₂.unitVec)ᴴ * (BimCat.bc D₁.letter D₂.letter).E := by
  have bal := D₁.letter.bim.coisometry_balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability
    (tensorMapB D₁ D₂ c₃ hc passMul pass) (tensorMap_coisometry D₁ D₂)
    (fun a => tensorMap_hbal D₁ D₂ c₃ hc passMul pass a) (card_eq_trace_balancing D₁ D₂ c₃ hc passMul pass)
  change (D₁.unitVec ⊗ₖ D₂.unitVec)ᴴ * (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ *
      (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E) =
    (D₁.unitVec ⊗ₖ D₂.unitVec)ᴴ * (BimCat.bc D₁.letter D₂.letter).E
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ, bal,
    (BimCat.bc D₁.letter D₂.letter).balancing_E]

end OpenedCarrierData

end Generic

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  (P : F.Carrier Y₁) (Q : F.Carrier Y₂) (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q))

/-- **The unit vectors of the opening of `P ⊗ Q` are the products of those of `P` and `Q`** through the
comparison of the openings. -/
theorem tensorMapB_unitTensor :
    OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
        (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ *
      (unitTensor R hV hp P pP ⊗ₖ unitTensor R hV hp Q pQ) = unitTensor R hV hp (P.tensor Q) pPQ :=
  OpenedCarrierData.tensorMap_unitMat (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
    (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ

/-- **The unit vectors of `F(P ⊗ Q)` through `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)`**: `ûᴴ_{PQ} T = (û_P ⊗ û_Q)ᴴ E`. -/
theorem unitTensor_carrierTensorIso :
    (unitTensor R hV hp (P.tensor Q) pPQ)ᴴ * BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom =
      (unitTensor R hV hp P pP ⊗ₖ unitTensor R hV hp Q pQ)ᴴ *
        (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).E := by
  have kv := tensorMapB_unitTensor R hV hp P Q pP pQ pPQ
  have ct : (unitTensor R hV hp (P.tensor Q) pPQ)ᴴ = (unitTensor R hV hp P pP ⊗ₖ unitTensor R hV hp Q pQ)ᴴ *
      (OpenedCarrierData.tensorMapB (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
        (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ)ᴴ := by
    rw [← kv]; exact Matrix.conjTranspose_mul _ _
  rw [ct]
  exact OpenedCarrierData.unitVec_tensorIso (carrierData R P hV hp pP) (carrierData R Q hV hp pQ)
    (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) pPQ

/-- A matrix with rows `Y × (A ⊗ W)`, read with the coordinates `Y × Fin` of the balanced product. -/
def rowsFin {A W : BimCat (cornerRefFrobenius hV)} {Y Z : Type} (N : Matrix (Y × (A ⊗ W).bim.ι) Z ℂ) :
    Matrix (Y × Fin (BimCat.bc A W).d) Z ℂ :=
  N

/-- The associator in the coordinates of the balanced products. -/
def assocCoords (A B W : BimCat (cornerRefFrobenius hV)) :
    Matrix (Fin (BimCat.bc A (B ⊗ W)).d) (Fin (BimCat.bc (A ⊗ B) W).d) ℂ :=
  BimCat.mat (α_ A B W).hom

/-- The inverse associator in the coordinates of the balanced products. -/
def assocInvCoords (A B W : BimCat (cornerRefFrobenius hV)) :
    Matrix (Fin (BimCat.bc (A ⊗ B) W).d) (Fin (BimCat.bc A (B ⊗ W)).d) ℂ :=
  BimCat.mat (α_ A B W).inv

/-- The coordinates of `(A ⊗ B) ⊗ W` with the coordinates `Fin` of `A ⊗ B`. -/
private def Eouter (A B W : BimCat (cornerRefFrobenius hV)) :
    Matrix (Fin (BimCat.bc A B).d × W.bim.ι) (Fin (BimCat.bc (A ⊗ B) W).d) ℂ :=
  (BimCat.bc (A ⊗ B) W).E

/-- The coordinates of `A ⊗ (B ⊗ W)` with the coordinates `Fin` of `B ⊗ W`. -/
private def Einner (A B W : BimCat (cornerRefFrobenius hV)) :
    Matrix (A.bim.ι × Fin (BimCat.bc B W).d) (Fin (BimCat.bc A (B ⊗ W)).d) ℂ :=
  (BimCat.bc A (B ⊗ W)).E

/-- The associator on the flat coordinates. -/
private theorem assoc_flat (A B W : BimCat (cornerRefFrobenius hV)) :
    ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (BimCat.bc B W).E) * Einner R hV A B W * assocCoords R hV A B W =
      OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc A.bim.ι B.bim.ι W.bim.ι) *
        (((BimCat.bc A B).E ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) * Eouter R hV A B W) := by
  have h := BimTree.Shift.Q_mul_cmp (BimTree.Shift.assoc (.leaf A) (.leaf B) (.leaf W))
  simp only [BimTree.Q, Matrix.one_kronecker_one, Matrix.one_mul] at h
  exact h

/-- **The free presentation of `F(P ⊗ Q) ⊗ W` through `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` is the iterated free
presentation** of `F(P) ⊗ (F(Q) ⊗ W)` after the associator (the padding of Lemma 15.16: the presentation
`pK ⊗ D_L` applied to each letter of a word). -/
theorem presentLeft_carrierTensorIso (W : BimCat (cornerRefFrobenius hV)) :
    presentLeft R hV hp (P.tensor Q) W pPQ *
        BimCat.tmat (N := W) (N' := W) (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)
          (1 : Matrix W.bim.ι W.bim.ι ℂ) =
      Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι).symm *
        ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentLeft R hV hp Q W pQ) *
        rowsFin R hV (presentLeft R hV hp P (FO R hV hp Q pQ ⊗ W) pP) *
        assocCoords R hV (FO R hV hp P pP) (FO R hV hp Q pQ) W := by
  set uP := unitTensor R hV hp P pP with huP
  set uQ := unitTensor R hV hp Q pQ with huQ
  -- the left side
  have hA : presentLeft R hV hp (P.tensor Q) W pPQ *
      BimCat.tmat (N := W) (N' := W) (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)
        (1 : Matrix W.bim.ι W.bim.ι ℂ) =
      (((uP ⊗ₖ uQ)ᴴ * (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).E) ⊗ₖ
        (1 : Matrix W.bim.ι W.bim.ι ℂ)) * Eouter R hV (FO R hV hp P pP) (FO R hV hp Q pQ) W := by
    have comm : (FO R hV hp (P.tensor Q) pPQ).bim.balancing W.bim (cornerRefFrobenius hV).toSeparability *
        (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) =
        (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) *
          (FO R hV hp P pP ⊗ FO R hV hp Q pQ).bim.balancing W.bim (cornerRefFrobenius hV).toSeparability :=
      RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability
        (carrierTensorIso R P Q hV hp pP pQ pPQ).hom (𝟙 W)
    have e5 := (BimCat.bc (FO R hV hp (P.tensor Q) pPQ) W).balancing_E
    have r5 := (BimCat.bc (FO R hV hp (P.tensor Q) pPQ) W).range
    have e2 := (BimCat.bc (FO R hV hp P pP ⊗ FO R hV hp Q pQ) W).balancing_E
    rw [presentLeft, presentMap, BimCat.tmat]
    calc (unitTensor R hV hp (P.tensor Q) pPQ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ *
            (FO R hV hp (P.tensor Q) pPQ).bim.balancing W.bim (cornerRefFrobenius hV).toSeparability *
            (BimCat.bc (FO R hV hp (P.tensor Q) pPQ) W).E *
          ((BimCat.bc (FO R hV hp (P.tensor Q) pPQ) W).Eᴴ *
            (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) *
            (BimCat.bc (FO R hV hp P pP ⊗ FO R hV hp Q pQ) W).E)
        = (unitTensor R hV hp (P.tensor Q) pPQ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ *
            ((FO R hV hp (P.tensor Q) pPQ).bim.balancing W.bim (cornerRefFrobenius hV).toSeparability *
              (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))) *
            (BimCat.bc (FO R hV hp P pP ⊗ FO R hV hp Q pQ) W).E := by
          rw [Matrix.mul_assoc _ _ (BimCat.bc (FO R hV hp (P.tensor Q) pPQ) W).E, e5]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (BimCat.bc (FO R hV hp (P.tensor Q) pPQ) W).E, r5]
      _ = (((unitTensor R hV hp (P.tensor Q) pPQ)ᴴ * BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ⊗ₖ
            (1 : Matrix W.bim.ι W.bim.ι ℂ)) * (BimCat.bc (FO R hV hp P pP ⊗ FO R hV hp Q pQ) W).E := by
          rw [comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (BimCat.bc (FO R hV hp P pP ⊗ FO R hV hp Q pQ) W).E, e2,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [unitTensor_carrierTensorIso R hV hp P Q pP pQ pPQ]
          rfl
  rw [hA]
  -- the right side
  have hB1 : rowsFin R hV (presentLeft R hV hp P (FO R hV hp Q pQ ⊗ W) pP) =
      (uP ⊗ₖ (1 : Matrix (Fin (BimCat.bc (FO R hV hp Q pQ) W).d) (Fin (BimCat.bc (FO R hV hp Q pQ) W).d) ℂ))ᴴ *
        Einner R hV (FO R hV hp P pP) (FO R hV hp Q pQ) W := by
    unfold rowsFin Einner
    rw [presentLeft, presentMap, Matrix.mul_assoc, (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ ⊗ W)).balancing_E]
    rfl
  have hB2 : presentLeft R hV hp Q W pQ = (uQ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ *
      (BimCat.bc (FO R hV hp Q pQ) W).E := by
    rw [presentLeft, presentMap, Matrix.mul_assoc, (BimCat.bc (FO R hV hp Q pQ) W).balancing_E]
  have hB3 : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ ((uQ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ *
        (BimCat.bc (FO R hV hp Q pQ) W).E)) *
      ((uP ⊗ₖ (1 : Matrix (Fin (BimCat.bc (FO R hV hp Q pQ) W).d) (Fin (BimCat.bc (FO R hV hp Q pQ) W).d) ℂ))ᴴ *
        Einner R hV (FO R hV hp P pP) (FO R hV hp Q pQ) W) =
      (uP ⊗ₖ (uQ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)))ᴴ *
        (((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ (BimCat.bc (FO R hV hp Q pQ) W).E) *
          Einner R hV (FO R hV hp P pP) (FO R hV hp Q pQ) W) := by
    rw [Matrix.conjTranspose_kronecker uP, Matrix.conjTranspose_one, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_kronecker uP (uQ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)),
      ← Matrix.mul_assoc _ _ (Einner R hV _ _ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hB5 : Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι).symm *
      (uP ⊗ₖ (uQ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)))ᴴ *
      OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (FO R hV hp P pP).bim.ι (FO R hV hp Q pQ).bim.ι W.bim.ι) =
      ((uP ⊗ₖ uQ)ᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_kronecker, Matrix.mul_assoc, ← bim_ofEquiv_assoc_kron, ← Matrix.mul_assoc]
    change Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι).symm * Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι) *
      ((uPᴴ ⊗ₖ uQᴴ) ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) = _
    rw [Coord.permMatrix_symm_mul, Matrix.one_mul]
  rw [hB1, hB2, Matrix.mul_assoc _ ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ _), hB3]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, assoc_flat,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB5, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- A matrix with rows `(A ⊗ W) × Y`, read with the coordinates `Fin × Y` of the balanced product. -/
def rowsFinR {A W : BimCat (cornerRefFrobenius hV)} {Y Z : Type} (N : Matrix ((A ⊗ W).bim.ι × Y) Z ℂ) :
    Matrix (Fin (BimCat.bc A W).d × Y) Z ℂ :=
  N

private theorem inv_flat {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq β]
    [DecidableEq γ] {σ : Matrix α β ℂ} {σi : Matrix β α ℂ} (hσ : σi * σ = 1) {X : Matrix α γ ℂ}
    {Yv : Matrix β δ ℂ} {a : Matrix γ δ ℂ} {ai : Matrix δ γ ℂ} (hai : a * ai = 1) (h : X * a = σ * Yv) :
    Yv * ai = σi * X := by
  calc Yv * ai = σi * σ * Yv * ai := by rw [hσ, Matrix.one_mul]
    _ = σi * (X * a) * ai := by rw [Matrix.mul_assoc σi σ Yv, h]
    _ = σi * X := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hai, Matrix.mul_one]

/-- **The right free presentation of `W ⊗ F(P ⊗ Q)` through `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` is the iterated right
free presentation** of `(W ⊗ F(P)) ⊗ F(Q)` after the inverse associator. -/
theorem presentRight_carrierTensorIso (W : BimCat (cornerRefFrobenius hV)) :
    presentRight R hV hp (P.tensor Q) W pPQ *
        BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ)
          (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) =
      Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y₁ Y₂) *
        (presentRight R hV hp P W pP ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) *
        rowsFinR R hV (presentRight R hV hp Q (W ⊗ FO R hV hp P pP) pQ) *
        assocInvCoords R hV W (FO R hV hp P pP) (FO R hV hp Q pQ) := by
  set uP := unitTensor R hV hp P pP with huP
  set uQ := unitTensor R hV hp Q pQ with huQ
  have hA : presentRight R hV hp (P.tensor Q) W pPQ *
      BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ)
        (BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) =
      ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ ((uP ⊗ₖ uQ)ᴴ * (BimCat.bc (FO R hV hp P pP) (FO R hV hp Q pQ)).E)) *
        Einner R hV W (FO R hV hp P pP) (FO R hV hp Q pQ) := by
    have comm : W.bim.balancing (FO R hV hp (P.tensor Q) pPQ).bim (cornerRefFrobenius hV).toSeparability *
        ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) =
        ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) *
          W.bim.balancing (FO R hV hp P pP ⊗ FO R hV hp Q pQ).bim (cornerRefFrobenius hV).toSeparability :=
      RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability
        (𝟙 W) (carrierTensorIso R P Q hV hp pP pQ pPQ).hom
    have e5 := (BimCat.bc W (FO R hV hp (P.tensor Q) pPQ)).balancing_E
    have r5 := (BimCat.bc W (FO R hV hp (P.tensor Q) pPQ)).range
    have e2 := (BimCat.bc W (FO R hV hp P pP ⊗ FO R hV hp Q pQ)).balancing_E
    rw [presentRight, presentMapR, BimCat.tmat]
    calc ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ unitTensor R hV hp (P.tensor Q) pPQ)ᴴ *
            W.bim.balancing (FO R hV hp (P.tensor Q) pPQ).bim (cornerRefFrobenius hV).toSeparability *
            (BimCat.bc W (FO R hV hp (P.tensor Q) pPQ)).E *
          ((BimCat.bc W (FO R hV hp (P.tensor Q) pPQ)).Eᴴ *
            ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) *
            (BimCat.bc W (FO R hV hp P pP ⊗ FO R hV hp Q pQ)).E)
        = ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ unitTensor R hV hp (P.tensor Q) pPQ)ᴴ *
            (W.bim.balancing (FO R hV hp (P.tensor Q) pPQ).bim (cornerRefFrobenius hV).toSeparability *
              ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)) *
            (BimCat.bc W (FO R hV hp P pP ⊗ FO R hV hp Q pQ)).E := by
          rw [Matrix.mul_assoc _ _ (BimCat.bc W (FO R hV hp (P.tensor Q) pPQ)).E, e5]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (BimCat.bc W (FO R hV hp (P.tensor Q) pPQ)).E, r5]
      _ = ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ
            ((unitTensor R hV hp (P.tensor Q) pPQ)ᴴ * BimCat.mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)) *
            (BimCat.bc W (FO R hV hp P pP ⊗ FO R hV hp Q pQ)).E := by
          rw [comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (BimCat.bc W (FO R hV hp P pP ⊗ FO R hV hp Q pQ)).E,
            e2, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [unitTensor_carrierTensorIso R hV hp P Q pP pQ pPQ]
          rfl
  rw [hA]
  have hB1 : rowsFinR R hV (presentRight R hV hp Q (W ⊗ FO R hV hp P pP) pQ) =
      ((1 : Matrix (Fin (BimCat.bc W (FO R hV hp P pP)).d) (Fin (BimCat.bc W (FO R hV hp P pP)).d) ℂ) ⊗ₖ uQ)ᴴ *
        Eouter R hV W (FO R hV hp P pP) (FO R hV hp Q pQ) := by
    unfold rowsFinR Eouter
    rw [presentRight, presentMapR, Matrix.mul_assoc, (BimCat.bc (W ⊗ FO R hV hp P pP) (FO R hV hp Q pQ)).balancing_E]
    rfl
  have hB2 : presentRight R hV hp P W pP = ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ uP)ᴴ *
      (BimCat.bc W (FO R hV hp P pP)).E := by
    rw [presentRight, presentMapR, Matrix.mul_assoc, (BimCat.bc W (FO R hV hp P pP)).balancing_E]
  have hB3 : ((((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ uP)ᴴ * (BimCat.bc W (FO R hV hp P pP)).E) ⊗ₖ
        (1 : Matrix Y₂ Y₂ ℂ)) *
      (((1 : Matrix (Fin (BimCat.bc W (FO R hV hp P pP)).d) (Fin (BimCat.bc W (FO R hV hp P pP)).d) ℂ) ⊗ₖ uQ)ᴴ *
        Eouter R hV W (FO R hV hp P pP) (FO R hV hp Q pQ)) =
      ((((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ uP)ᴴ ⊗ₖ uQᴴ)) *
        (((BimCat.bc W (FO R hV hp P pP)).E ⊗ₖ (1 : Matrix (FO R hV hp Q pQ).bim.ι (FO R hV hp Q pQ).bim.ι ℂ)) *
          Eouter R hV W (FO R hV hp P pP) (FO R hV hp Q pQ)) := by
    rw [Matrix.conjTranspose_kronecker (1 : Matrix (Fin (BimCat.bc W (FO R hV hp P pP)).d)
        (Fin (BimCat.bc W (FO R hV hp P pP)).d) ℂ) uQ, Matrix.conjTranspose_one, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc _ _ (Eouter R hV _ _ _),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have flat := assoc_flat R hV W (FO R hV hp P pP) (FO R hV hp Q pQ)
  have ai : assocCoords R hV W (FO R hV hp P pP) (FO R hV hp Q pQ) *
      assocInvCoords R hV W (FO R hV hp P pP) (FO R hV hp Q pQ) = 1 := by
    have e := congrArg BimCat.mat (α_ W (FO R hV hp P pP) (FO R hV hp Q pQ)).inv_hom_id
    rw [BimCat.mat_comp, BimCat.mat_id] at e
    exact e
  have flatInv := inv_flat (Coord.permMatrix_symm_mul
      (Equiv.prodAssoc W.bim.ι (FO R hV hp P pP).bim.ι (FO R hV hp Q pQ).bim.ι)) ai flat
  have hB5 : Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y₁ Y₂) *
      ((((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ uP)ᴴ ⊗ₖ uQᴴ)) *
      Coord.permMatrix (Equiv.prodAssoc W.bim.ι (FO R hV hp P pP).bim.ι (FO R hV hp Q pQ).bim.ι).symm =
      ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ (uP ⊗ₖ uQ)ᴴ) := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    change Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y₁ Y₂) *
        (((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ uPᴴ) ⊗ₖ uQᴴ) *
        Coord.permMatrix (Equiv.prodAssoc W.bim.ι (FO R hV hp P pP).bim.ι (FO R hV hp Q pQ).bim.ι).symm = _
    rw [show Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y₁ Y₂) * (((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ uPᴴ) ⊗ₖ uQᴴ) =
        ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ (uPᴴ ⊗ₖ uQᴴ)) *
          Coord.permMatrix (Equiv.prodAssoc W.bim.ι (FO R hV hp P pP).bim.ι (FO R hV hp Q pQ).bim.ι) from
      bim_ofEquiv_assoc_kron _ _ _, Matrix.mul_assoc, Coord.permMatrix_mul_symm, Matrix.mul_one]
  rw [hB1, hB2, Matrix.mul_assoc _ (_ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)), hB3]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, flatInv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB5,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end Resolution

section PairCutMix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂) (pP₁ : CPass R V P₁) (pP₂ : CPass R V P₂)
  (pP₁₂ : CPass R V (P₁.tensor P₂))
  {D₁ D₂ : BimCat (cornerRefFrobenius hV)} (ι₁ : D₁ ⟶ FO R hV hp P₁ pP₁) (ι₂ : D₂ ⟶ FO R hV hp P₂ pP₂)

/-- **The comparison of the cuts of two letters with the opening of `P₁ ⊗ P₂`**:
`D₁ ⊗ (D₂ ⊗ W) → F(P₁) ⊗ (F(P₂) ⊗ W) → (F(P₁) ⊗ F(P₂)) ⊗ W → F(P₁ ⊗ P₂) ⊗ W`. -/
def psiMapMix (W : BimCat (cornerRefFrobenius hV)) : D₁ ⊗ (D₂ ⊗ W) ⟶ FO R hV hp (P₁.tensor P₂) pP₁₂ ⊗ W :=
  (ι₁ ▷ (D₂ ⊗ W)) ≫ (FO R hV hp P₁ pP₁ ◁ (ι₂ ▷ W)) ≫ (α_ (FO R hV hp P₁ pP₁) (FO R hV hp P₂ pP₂) W).inv ≫
    ((carrierTensorIso R P₁ P₂ hV hp pP₁ pP₂ pP₁₂).hom ▷ W)

/-- Its matrix in the coordinates of the balanced products. -/
def matPsiMix (W : BimCat (cornerRefFrobenius hV)) :
    Matrix (Fin (BimCat.bc (FO R hV hp (P₁.tensor P₂) pP₁₂) W).d) (Fin (BimCat.bc D₁ (D₂ ⊗ W)).d) ℂ :=
  BimCat.mat (psiMapMix R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ι₁ ι₂ W)

/-- **The presentation of the cuts of two letters is the free presentation of `F(P₁ ⊗ P₂)` through the
comparison.** -/
theorem presentCutMix_eq (W : BimCat (cornerRefFrobenius hV)) :
    presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ W =
      presentLeft R hV hp (P₁.tensor P₂) W pP₁₂ * matPsiMix R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ι₁ ι₂ W := by
  have k := presentLeft_carrierTensorIso R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ W
  have nat : rowsFin R hV (presentLeft R hV hp P₁ (FO R hV hp P₂ pP₂ ⊗ W) pP₁) *
      BimCat.tmat (M := FO R hV hp P₁ pP₁) (M' := FO R hV hp P₁ pP₁)
        (1 : Matrix (FO R hV hp P₁ pP₁).bim.ι (FO R hV hp P₁ pP₁).bim.ι ℂ) (BimCat.mat (ι₂ ▷ W)) =
      ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ BimCat.tmat (N := W) (N' := W) (BimCat.mat ι₂) (1 : Matrix W.bim.ι W.bim.ι ℂ)) *
        rowsFin R hV (presentLeft R hV hp P₁ (D₂ ⊗ W) pP₁) :=
    presentLeft_natural R hV hp P₁ (D₂ ⊗ W) pP₁ (ι₂ ▷ W)
  have ai : assocCoords R hV (FO R hV hp P₁ pP₁) (FO R hV hp P₂ pP₂) W *
      assocInvCoords R hV (FO R hV hp P₁ pP₁) (FO R hV hp P₂ pP₂) W = 1 := by
    have e := congrArg BimCat.mat (α_ (FO R hV hp P₁ pP₁) (FO R hV hp P₂ pP₂) W).inv_hom_id
    rw [BimCat.mat_comp, BimCat.mat_id] at e
    exact e
  have kr : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ (presentLeft R hV hp P₂ W pP₂ *
      BimCat.tmat (N := W) (N' := W) (BimCat.mat ι₂) (1 : Matrix W.bim.ι W.bim.ι ℂ))) =
      ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentLeft R hV hp P₂ W pP₂) *
        ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ BimCat.tmat (N := W) (N' := W) (BimCat.mat ι₂) (1 : Matrix W.bim.ι W.bim.ι ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e1 : presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ W =
      Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι).symm *
        ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ (presentLeft R hV hp P₂ W pP₂ *
          BimCat.tmat (N := W) (N' := W) (BimCat.mat ι₂) (1 : Matrix W.bim.ι W.bim.ι ℂ))) *
        (rowsFin R hV (presentLeft R hV hp P₁ (D₂ ⊗ W) pP₁) *
          BimCat.tmat (N := D₂ ⊗ W) (N' := D₂ ⊗ W) (BimCat.mat ι₁) (1 : Matrix (D₂ ⊗ W).bim.ι (D₂ ⊗ W).bim.ι ℂ)) :=
    rfl
  have e2 : presentCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ W =
      (Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι).symm *
          ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentLeft R hV hp P₂ W pP₂) *
        rowsFin R hV (presentLeft R hV hp P₁ (FO R hV hp P₂ pP₂ ⊗ W) pP₁)) *
        (BimCat.tmat (M := FO R hV hp P₁ pP₁) (M' := FO R hV hp P₁ pP₁)
          (1 : Matrix (FO R hV hp P₁ pP₁).bim.ι (FO R hV hp P₁ pP₁).bim.ι ℂ) (BimCat.mat (ι₂ ▷ W)) *
        BimCat.tmat (N := D₂ ⊗ W) (N' := D₂ ⊗ W) (BimCat.mat ι₁) (1 : Matrix (D₂ ⊗ W).bim.ι (D₂ ⊗ W).bim.ι ℂ)) := by
    rw [e1, kr]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ
      BimCat.tmat (N := W) (N' := W) (BimCat.mat ι₂) (1 : Matrix W.bim.ι W.bim.ι ℂ)), ← nat]
    simp only [Matrix.mul_assoc]
  have hpsi : matPsiMix R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ι₁ ι₂ W =
      BimCat.tmat (N := W) (N' := W) (BimCat.mat (carrierTensorIso R P₁ P₂ hV hp pP₁ pP₂ pP₁₂).hom)
          (1 : Matrix W.bim.ι W.bim.ι ℂ) *
        assocInvCoords R hV (FO R hV hp P₁ pP₁) (FO R hV hp P₂ pP₂) W *
        BimCat.tmat (M := FO R hV hp P₁ pP₁) (M' := FO R hV hp P₁ pP₁)
          (1 : Matrix (FO R hV hp P₁ pP₁).bim.ι (FO R hV hp P₁ pP₁).bim.ι ℂ) (BimCat.mat (ι₂ ▷ W)) *
        BimCat.tmat (N := D₂ ⊗ W) (N' := D₂ ⊗ W) (BimCat.mat ι₁) (1 : Matrix (D₂ ⊗ W).bim.ι (D₂ ⊗ W).bim.ι ℂ) :=
    rfl
  rw [e2, hpsi, ← Matrix.mul_one (Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι).symm *
      ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentLeft R hV hp P₂ W pP₂) *
      rowsFin R hV (presentLeft R hV hp P₁ (FO R hV hp P₂ pP₂ ⊗ W) pP₁)), ← ai,
    ← Matrix.mul_assoc (Coord.permMatrix (Equiv.prodAssoc Y₁ Y₂ W.bim.ι).symm *
      ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ presentLeft R hV hp P₂ W pP₂) *
      rowsFin R hV (presentLeft R hV hp P₁ (FO R hV hp P₂ pP₂ ⊗ W) pP₁)), ← k]
  simp only [Matrix.mul_assoc]

/-- **The presentations of the cuts of two letters read a map `g` of the cut letters as the carrier map `T` it
induces on the openings** (the padding of Lemma 15.16: the free presentation of the cuts, letter by letter, reads
a carrier map of the word of the two letters as its matrix; Lemma 15.17): when `g` followed by the two cuts and the
comparison `F(P₂) ⊗ F(P₁) ≅ F(P₂ ⊗ P₁)` is the two cuts and the comparison `F(P₁) ⊗ F(P₂) ≅ F(P₁ ⊗ P₂)` followed
by the opening of `T : P₁ ⊗ P₂ → P₂ ⊗ P₁`. -/
theorem readsCutMix_of_carrier (pP₂₁ : CPass R V (P₂.tensor P₁)) {T : Matrix (Y₂ × Y₁) (Y₁ × Y₂) ℂ}
    (hT : CodeFamily.Carrier.Hom (P₁.tensor P₂) (P₂.tensor P₁) T) {g : D₁ ⊗ D₂ ⟶ D₂ ⊗ D₁}
    (hg : g ≫ (ι₂ ⊗ₘ ι₁) ≫ (carrierTensorIso R P₂ P₁ hV hp pP₂ pP₁ pP₂₁).hom =
      (ι₁ ⊗ₘ ι₂) ≫ (carrierTensorIso R P₁ P₂ hV hp pP₁ pP₂ pP₁₂).hom ≫ carrierHom R hV hp hT pP₁₂ pP₂₁) :
    ReadsCutMix R hV hp P₁ P₂ pP₁ pP₂ ι₁ ι₂ g T := by
  intro W
  have keyW := congrArg (fun f => f ▷ W) hg
  simp only [comp_whiskerRight] at keyW
  have coh₁ : (ι₁ ▷ (D₂ ⊗ W)) ≫ (FO R hV hp P₁ pP₁ ◁ (ι₂ ▷ W)) ≫
      (α_ (FO R hV hp P₁ pP₁) (FO R hV hp P₂ pP₂) W).inv = (α_ D₁ D₂ W).inv ≫ ((ι₁ ⊗ₘ ι₂) ▷ W) := by
    rw [MonoidalCategory.tensorHom_def]; monoidal
  have coh₂ : (ι₂ ▷ (D₁ ⊗ W)) ≫ (FO R hV hp P₂ pP₂ ◁ (ι₁ ▷ W)) ≫
      (α_ (FO R hV hp P₂ pP₂) (FO R hV hp P₁ pP₁) W).inv = (α_ D₂ D₁ W).inv ≫ ((ι₂ ⊗ₘ ι₁) ▷ W) := by
    rw [MonoidalCategory.tensorHom_def]; monoidal
  have M : ((α_ D₁ D₂ W).inv ≫ (g ▷ W) ≫ (α_ D₂ D₁ W).hom) ≫ psiMapMix R hV hp P₂ P₁ pP₂ pP₁ pP₂₁ ι₂ ι₁ W =
      psiMapMix R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ι₁ ι₂ W ≫ (carrierHom R hV hp hT pP₁₂ pP₂₁ ▷ W) := by
    simp only [psiMapMix, Category.assoc, reassoc_of% coh₁, reassoc_of% coh₂, Iso.hom_inv_id_assoc]
    rw [keyW]
  have m' : matPsiMix R hV hp P₂ P₁ pP₂ pP₁ pP₂₁ ι₂ ι₁ W *
      matCutMix R hV ((α_ D₁ D₂ W).inv ≫ (g ▷ W) ≫ (α_ D₂ D₁ W).hom) =
      BimCat.tmat (M := FO R hV hp (P₁.tensor P₂) pP₁₂) (M' := FO R hV hp (P₂.tensor P₁) pP₂₁)
        (BimCat.mat (carrierHom R hV hp hT pP₁₂ pP₂₁)) (1 : Matrix W.bim.ι W.bim.ι ℂ) *
        matPsiMix R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ι₁ ι₂ W :=
    (BimCat.mat_comp ((α_ D₁ D₂ W).inv ≫ (g ▷ W) ≫ (α_ D₂ D₁ W).hom)
      (psiMapMix R hV hp P₂ P₁ pP₂ pP₁ pP₂₁ ι₂ ι₁ W)).symm.trans ((congrArg BimCat.mat M).trans
        (BimCat.mat_comp (psiMapMix R hV hp P₁ P₂ pP₁ pP₂ pP₁₂ ι₁ ι₂ W) (carrierHom R hV hp hT pP₁₂ pP₂₁ ▷ W)))
  rw [presentCutMix_eq R hV hp P₂ P₁ pP₂ pP₁ pP₂₁ ι₂ ι₁ W, Matrix.mul_assoc, m', ← Matrix.mul_assoc,
    presentLeft_carrierHomTo R hV hp (P₁.tensor P₂) W pP₁₂ (P₂.tensor P₁) pP₂₁ hT, Matrix.mul_assoc,
    ← presentCutMix_eq]

end PairCutMix

section PairCut

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P) (pPP : CPass R V (P.tensor P))
  {D : BimCat (cornerRefFrobenius hV)} (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The map of the two opened letters of a carrier map of `P ⊗ P`**, through
`F(P) ⊗ F(P) ≅ F(P ⊗ P)`. -/
def pairMap {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A) :
    FO R hV hp P pP ⊗ FO R hV hp P pP ⟶ FO R hV hp P pP ⊗ FO R hV hp P pP :=
  (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hA pPP pPP ≫
    (carrierTensorIso R P P hV hp pP pP pPP).inv

/-- **The cut of a carrier map of `P ⊗ P` on the two letters of the cut `D`** (Lemma 15.16: the projection
`P_B` of a word of two letters, acting on the probe through the free presentation of the cut). -/
def pairCut {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A) :
    D ⊗ D ⟶ D ⊗ D :=
  (ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι)

/-- The cut projection on both letters is the position on the left of the pair. -/
theorem cut_tensor_cut (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP)) :
    (BimCat.adj ι ⊗ₘ BimCat.adj ι) ≫ (ι ⊗ₘ ι) = unitLeft z (FO R hV hp P pP ⊗ FO R hV hp P pP) := by
  have idem : unitLeft z (FO R hV hp P pP) ≫ unitLeft z (FO R hV hp P pP) = unitLeft z (FO R hV hp P pP) := by
    rw [← range, Category.assoc, reassoc_of% iso]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, range, MonoidalCategory.tensorHom_def, whiskerLeft_unitLeft,
    ← unitLeft_eq_unitRight pF, ← comp_whiskerRight, idem, unitLeft_whiskerRight]

/-- The pair map commutes with the cut projection of the two letters. -/
theorem pairMap_cut (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A) :
    (ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) ≫ (ι ⊗ₘ ι) =
      (ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA := by
  rw [cut_tensor_cut R hV hp P pP ι iso range pF, ← unitLeft_natural, ← Category.assoc,
    ← unitLeft_natural, ← unitLeft_whiskerRight, unitLeft_cut R hV hp P pP ι iso range, id_whiskerRight,
    Category.id_comp]

/-- The pair map sends the identity to the identity. -/
theorem pairMap_id : pairMap R hV hp P pP pPP (CodeFamily.Carrier.Hom.id (P.tensor P)) = 𝟙 _ := by
  simp only [pairMap, carrierHom_id, Category.id_comp, Iso.hom_inv_id]

/-- The pair map preserves composition. -/
theorem pairMap_comp {A B : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    (hB : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) B) :
    pairMap R hV hp P pP pPP hA ≫ pairMap R hV hp P pP pPP hB = pairMap R hV hp P pP pPP (hA.comp hB) := by
  simp only [pairMap, Category.assoc, Iso.inv_hom_id_assoc, carrierHom_comp_assoc]

/-- The adjoint of the opened map of a two-letter carrier map is the opened map of its adjoint. -/
theorem adj_pairMap {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A) :
    BimCat.adj (pairMap R hV hp P pP pPP hA) = pairMap R hV hp P pP pPP hA.adjoint := by
  have h := adj_carrierHom R hV hp hA pPP pPP
  change BimCat.adj (carrierHom R hV hp hA pPP pPP) = carrierHom R hV hp hA.adjoint pPP pPP at h
  simp only [pairMap, BimCat.adj_comp_bim', h, Category.assoc]
  rw [show BimCat.adj (carrierTensorIso R P P hV hp pP pP pPP).inv = (carrierTensorIso R P P hV hp pP pP pPP).hom from
    BimCat.adj_adj_host _]
  rfl

/-- The cut of the identity is the identity. -/
theorem pairCut_id (iso : ι ≫ BimCat.adj ι = 𝟙 D) :
    pairCut R hV hp P pP pPP ι (CodeFamily.Carrier.Hom.id (P.tensor P)) = 𝟙 _ := by
  rw [pairCut, pairMap_id, Category.id_comp, MonoidalCategory.tensorHom_comp_tensorHom, iso,
    MonoidalCategory.id_tensorHom_id]

/-- **The cuts compose.** -/
theorem pairCut_comp (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    {A B : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    (hB : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) B) :
    pairCut R hV hp P pP pPP ι hA ≫ pairCut R hV hp P pP pPP ι hB = pairCut R hV hp P pP pPP ι (hA.comp hB) := by
  have h := pairMap_cut R hV hp P pP pPP ι iso range pF hA
  calc pairCut R hV hp P pP pPP ι hA ≫ pairCut R hV hp P pP pPP ι hB
      = ((ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) ≫ (ι ⊗ₘ ι)) ≫
          pairMap R hV hp P pP pPP hB ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) := by
        simp only [pairCut, Category.assoc]
    _ = (ι ⊗ₘ ι) ≫ (pairMap R hV hp P pP pPP hA ≫ pairMap R hV hp P pP pPP hB) ≫
          (BimCat.adj ι ⊗ₘ BimCat.adj ι) := by rw [h]; simp only [Category.assoc]
    _ = _ := by rw [pairMap_comp]; rfl

/-- **The adjoint of the cut is the cut of the adjoint.** -/
theorem adj_pairCut {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A) :
    BimCat.adj (pairCut R hV hp P pP pPP ι hA) = pairCut R hV hp P pP pPP ι hA.adjoint := by
  simp only [pairCut, BimCat.adj_comp_bim', BimCat.adj_tensorHom_bim, BimCat.adj_adj_host, adj_pairMap,
    Category.assoc]

/-- The comparison of the two-fold cut with the opening of `P ⊗ P`:
`D ⊗ (D ⊗ W) → F(P) ⊗ (F(P) ⊗ W) → (F(P) ⊗ F(P)) ⊗ W → F(P ⊗ P) ⊗ W` (`psiMapMix` with one carrier). -/
def psiMap (W : BimCat (cornerRefFrobenius hV)) : D ⊗ (D ⊗ W) ⟶ FO R hV hp (P.tensor P) pPP ⊗ W :=
  (ι ▷ (D ⊗ W)) ≫ (FO R hV hp P pP ◁ (ι ▷ W)) ≫ (α_ (FO R hV hp P pP) (FO R hV hp P pP) W).inv ≫
    ((carrierTensorIso R P P hV hp pP pP pPP).hom ▷ W)

/-- Its matrix in the coordinates of the balanced products. -/
def matPsi (W : BimCat (cornerRefFrobenius hV)) :
    Matrix (Fin (BimCat.bc (FO R hV hp (P.tensor P) pPP) W).d) (Fin (BimCat.bc D (D ⊗ W)).d) ℂ :=
  BimCat.mat (psiMap R hV hp P pP pPP ι W)

/-- **The two-fold presentation of the cut is the free presentation of `F(P ⊗ P)` through the
comparison.** -/
theorem presentCut₂_eq (W : BimCat (cornerRefFrobenius hV)) :
    presentCut₂ R hV hp P W pP ι = presentLeft R hV hp (P.tensor P) W pPP * matPsi R hV hp P pP pPP ι W :=
  presentCutMix_eq R hV hp P P pP pP pPP ι ι W

/-- **The cut of a carrier map of `P ⊗ P` is read by the map in the two-fold presentation of the cut**
(the padding of Lemma 15.16: the free presentation of the cut, letter by letter, reads the projection
`P_B` of a word of two letters as its matrix). -/
theorem pairCut_reads (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A) :
    ReadsCut₂ R hV hp P pP ι (pairCut R hV hp P pP pPP ι hA) A := by
  have key : pairCut R hV hp P pP pPP ι hA ≫ (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom =
      (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hA pPP pPP := by
    have h := pairMap_cut R hV hp P pP pPP ι iso range pF hA
    calc pairCut R hV hp P pP pPP ι hA ≫ (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom
        = ((ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) ≫ (ι ⊗ₘ ι)) ≫
            (carrierTensorIso R P P hV hp pP pP pPP).hom := by simp only [pairCut, Category.assoc]
      _ = (ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom := by
          rw [h, Category.assoc]
      _ = _ := by simp only [pairMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact readsCutMix_of_carrier R hV hp P P pP pP pPP ι ι pPP hA key

/-- The comparison of the two-fold right cut with the opening of `P ⊗ P`:
`(W ⊗ D) ⊗ D → (W ⊗ F(P)) ⊗ F(P) → W ⊗ (F(P) ⊗ F(P)) → W ⊗ F(P ⊗ P)`. -/
private def psiMapR (W : BimCat (cornerRefFrobenius hV)) : (W ⊗ D) ⊗ D ⟶ W ⊗ FO R hV hp (P.tensor P) pPP :=
  ((W ⊗ D) ◁ ι) ≫ ((W ◁ ι) ▷ FO R hV hp P pP) ≫ (α_ W (FO R hV hp P pP) (FO R hV hp P pP)).hom ≫
    (W ◁ (carrierTensorIso R P P hV hp pP pP pPP).hom)

/-- Its matrix in the coordinates of the balanced products. -/
private def matPsiR (W : BimCat (cornerRefFrobenius hV)) :
    Matrix (Fin (BimCat.bc W (FO R hV hp (P.tensor P) pPP)).d) (Fin (BimCat.bc (W ⊗ D) D).d) ℂ :=
  BimCat.mat (psiMapR R hV hp P pP pPP ι W)

/-- **The two-fold right presentation of the cut is the right free presentation of `F(P ⊗ P)` through the
comparison.** -/
private theorem presentCutRight₂_eq (W : BimCat (cornerRefFrobenius hV)) :
    presentCutRight₂ R hV hp P W pP ι =
      presentRight R hV hp (P.tensor P) W pPP * matPsiR R hV hp P pP pPP ι W := by
  have k := presentRight_carrierTensorIso R hV hp P P pP pP pPP W
  have nat : rowsFinR R hV (presentRight R hV hp P (W ⊗ FO R hV hp P pP) pP) *
      BimCat.tmat (N := FO R hV hp P pP) (N' := FO R hV hp P pP) (BimCat.mat (W ◁ ι))
        (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) =
      (BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ) (BimCat.mat ι) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        rowsFinR R hV (presentRight R hV hp P (W ⊗ D) pP) :=
    presentRight_natural R hV hp P (W ⊗ D) pP (W ◁ ι)
  have ai : assocInvCoords R hV W (FO R hV hp P pP) (FO R hV hp P pP) *
      assocCoords R hV W (FO R hV hp P pP) (FO R hV hp P pP) = 1 := by
    have e := congrArg BimCat.mat (α_ W (FO R hV hp P pP) (FO R hV hp P pP)).hom_inv_id
    rw [BimCat.mat_comp, BimCat.mat_id] at e
    exact e
  have kr : ((presentRight R hV hp P W pP *
      BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ) (BimCat.mat ι)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (presentRight R hV hp P W pP ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ) (BimCat.mat ι) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e1 : presentCutRight₂ R hV hp P W pP ι =
      Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y Y) *
        ((presentRight R hV hp P W pP *
          BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ) (BimCat.mat ι)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (rowsFinR R hV (presentRight R hV hp P (W ⊗ D) pP) *
          BimCat.tmat (M := W ⊗ D) (M' := W ⊗ D) (1 : Matrix (W ⊗ D).bim.ι (W ⊗ D).bim.ι ℂ) (BimCat.mat ι)) :=
    rfl
  have e2 : presentCutRight₂ R hV hp P W pP ι =
      (Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y Y) * (presentRight R hV hp P W pP ⊗ₖ (1 : Matrix Y Y ℂ)) *
        rowsFinR R hV (presentRight R hV hp P (W ⊗ FO R hV hp P pP) pP)) *
        (BimCat.tmat (N := FO R hV hp P pP) (N' := FO R hV hp P pP) (BimCat.mat (W ◁ ι))
          (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) *
        BimCat.tmat (M := W ⊗ D) (M' := W ⊗ D) (1 : Matrix (W ⊗ D).bim.ι (W ⊗ D).bim.ι ℂ) (BimCat.mat ι)) := by
    rw [e1, kr]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ) (BimCat.mat ι) ⊗ₖ
      (1 : Matrix Y Y ℂ)), ← nat]
    simp only [Matrix.mul_assoc]
  have hpsi : matPsiR R hV hp P pP pPP ι W =
      BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ)
          (BimCat.mat (carrierTensorIso R P P hV hp pP pP pPP).hom) *
        assocCoords R hV W (FO R hV hp P pP) (FO R hV hp P pP) *
        BimCat.tmat (N := FO R hV hp P pP) (N' := FO R hV hp P pP) (BimCat.mat (W ◁ ι))
          (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) *
        BimCat.tmat (M := W ⊗ D) (M' := W ⊗ D) (1 : Matrix (W ⊗ D).bim.ι (W ⊗ D).bim.ι ℂ) (BimCat.mat ι) :=
    rfl
  rw [e2, hpsi, ← Matrix.mul_one (Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y Y) *
      (presentRight R hV hp P W pP ⊗ₖ (1 : Matrix Y Y ℂ)) *
      rowsFinR R hV (presentRight R hV hp P (W ⊗ FO R hV hp P pP) pP)), ← ai,
    ← Matrix.mul_assoc (Coord.permMatrix (Equiv.prodAssoc W.bim.ι Y Y) *
      (presentRight R hV hp P W pP ⊗ₖ (1 : Matrix Y Y ℂ)) *
      rowsFinR R hV (presentRight R hV hp P (W ⊗ FO R hV hp P pP) pP)), ← k]
  simp only [Matrix.mul_assoc]

/-- **The cut of a carrier map of `P ⊗ P` is read by the map in the two-fold right presentation of the
cut.** -/
theorem pairCut_readsR (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A) :
    ReadsCutRight₂ R hV hp P pP ι (pairCut R hV hp P pP pPP ι hA) A := by
  intro W
  have key : pairCut R hV hp P pP pPP ι hA ≫ (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom =
      (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hA pPP pPP := by
    have h := pairMap_cut R hV hp P pP pPP ι iso range pF hA
    calc pairCut R hV hp P pP pPP ι hA ≫ (ι ⊗ₘ ι) ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom
        = ((ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) ≫ (ι ⊗ₘ ι)) ≫
            (carrierTensorIso R P P hV hp pP pP pPP).hom := by simp only [pairCut, Category.assoc]
      _ = (ι ⊗ₘ ι) ≫ pairMap R hV hp P pP pPP hA ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom := by
          rw [h, Category.assoc]
      _ = _ := by simp only [pairMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have keyW := congrArg (fun f => W ◁ f) key
  simp only [MonoidalCategory.whiskerLeft_comp] at keyW
  have coh : ((W ⊗ D) ◁ ι) ≫ ((W ◁ ι) ▷ FO R hV hp P pP) ≫ (α_ W (FO R hV hp P pP) (FO R hV hp P pP)).hom =
      (α_ W D D).hom ≫ (W ◁ (ι ⊗ₘ ι)) := by
    rw [MonoidalCategory.tensorHom_def']; monoidal
  have M : ((α_ W D D).hom ≫ (W ◁ pairCut R hV hp P pP pPP ι hA) ≫ (α_ W D D).inv) ≫
      psiMapR R hV hp P pP pPP ι W = psiMapR R hV hp P pP pPP ι W ≫ (W ◁ carrierHom R hV hp hA pPP pPP) := by
    simp only [psiMapR, Category.assoc, reassoc_of% coh, Iso.inv_hom_id_assoc]
    rw [keyW]
  have m' : matPsiR R hV hp P pP pPP ι W *
      matCutR₂ R hV ((α_ W D D).hom ≫ (W ◁ pairCut R hV hp P pP pPP ι hA) ≫ (α_ W D D).inv) =
      BimCat.tmat (M := W) (M' := W) (1 : Matrix W.bim.ι W.bim.ι ℂ) (BimCat.mat (carrierHom R hV hp hA pPP pPP)) *
        matPsiR R hV hp P pP pPP ι W :=
    (BimCat.mat_comp ((α_ W D D).hom ≫ (W ◁ pairCut R hV hp P pP pPP ι hA) ≫ (α_ W D D).inv)
      (psiMapR R hV hp P pP pPP ι W)).symm.trans ((congrArg BimCat.mat M).trans
        (BimCat.mat_comp (psiMapR R hV hp P pP pPP ι W) (W ◁ carrierHom R hV hp hA pPP pPP)))
  rw [presentCutRight₂_eq R hV hp P pP pPP ι W, Matrix.mul_assoc, m', ← Matrix.mul_assoc,
    presentRight_carrierHom R hV hp (P.tensor P) W pPP hA, Matrix.mul_assoc]

end PairCut

section PairDescent

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P) (pPP : CPass R V (P.tensor P))

variable {A : EndAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {hl : A.Laws}
  {hs : A.Snake} (X : A.FrobeniusProbe hl hs) (ι : X.DF.obj ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

end PairDescent

end SymPlGH.Evaluation.Odd.Fine
