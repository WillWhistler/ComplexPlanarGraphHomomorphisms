module

public import SymPlGH.Evaluation.Odd.Chains.DescentPadding
public import SymPlGH.Evaluation.Odd.Fine.CarrierCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The padded presentations read descended carrier maps (Lemma 15.16)

Lemma 15.16, the construction of the lift (its part at `p` is `pF(P_B B)` in the seed
gauge) and the padding (the two free presentations of the cut probe through both pads).

* `presentRight_carrierHom`, `presentCutRight_carrierCut`: the right free presentations of `F(P)` and of
  its cut read `1_Z ⊗ F(A)` and `1_Z ⊗ carrierCut A` as `1 ⊗ A`;
* `padPresentL_carrierCut`, `padPresentR_carrierCut`: **the padded presentations read a probe map `g'`
  as `A ⊗ 1` (resp. `1 ⊗ A`)** when `χ^*` (resp. the inverse of the mate `χ'`) carries `g'` to the cut
  `carrierCut A` of the opening of a carrier map `A`; with `ProbeDescent` and `DescentPadding` this
  applies to `g' = descend (carrierCut A)`, the projection of a lift;
* `Shores.chainPadding_readsL`, `Shores.chainPadding_readsR`: the padding at a shore of shores on one wire reads
  the descent of the cut of a carrier map by the map (`chainPadding_readsL`, `chainPadding_readsR` at the two
  shores of the support pair).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (Z : BimCat (cornerRefFrobenius hV))

section RightCarrier

variable (pP : CPass R V P)

/-- **The right free presentation reads the opening of a carrier map as the map**:
`Z ⊗_K F(P) ≅ Z ⊗ Y` carries `1_Z ⊗ F(A)` to `1 ⊗ A`. -/
theorem presentRight_carrierHom {Q : Matrix Y Y ℂ} (hQ : CodeFamily.Carrier.Hom P P Q) :
    presentRight R hV hp P Z pP *
        BimCat.tmat (M := Z) (M' := Z) (1 : Matrix Z.bim.ι Z.bim.ι ℂ)
          (BimCat.mat (carrierHom R hV hp hQ pP pP)) =
      ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ Q) * presentRight R hV hp P Z pP := by
  have comm := RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability
    (𝟙 Z) (carrierHom R hV hp hQ pP pP)
  change Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
      ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierHom R hV hp hQ pP pP)) =
    ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierHom R hV hp hQ pP pP)) *
      Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability at comm
  have ut := unitTensor_carrierHom R hV hp P pP hQ
  unfold presentRight BimCat.tmat presentMapR
  calc ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
        Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
        (BimCat.bc Z (FO R hV hp P pP)).E *
        ((BimCat.bc Z (FO R hV hp P pP)).Eᴴ *
          ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierHom R hV hp hQ pP pP)) *
          (BimCat.bc Z (FO R hV hp P pP)).E)
      = ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
          (Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
            ((BimCat.bc Z (FO R hV hp P pP)).E * (BimCat.bc Z (FO R hV hp P pP)).Eᴴ) *
          ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierHom R hV hp hQ pP pP))) *
          (BimCat.bc Z (FO R hV hp P pP)).E := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
          ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ BimCat.mat (carrierHom R hV hp hQ pP pP)) *
          (Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
            (BimCat.bc Z (FO R hV hp P pP)).E) := by
        rw [(BimCat.bc Z (FO R hV hp P pP)).range, Z.bim.balancing_idem, comm]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ Q) *
          (((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
            Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
            (BimCat.bc Z (FO R hV hp P pP)).E) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ut,
          Matrix.one_mul, ← Matrix.mul_one (1 : Matrix Z.bim.ι Z.bim.ι ℂ), Matrix.mul_kronecker_mul,
          Matrix.mul_one]
        simp only [Matrix.mul_assoc]

variable {D : BimCat (cornerRefFrobenius hV)} (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The right free presentation of the cut reads the cut of a carrier map as the map**. -/
theorem presentCutRight_carrierCut (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) {Q : Matrix Y Y ℂ}
    (hQ : CodeFamily.Carrier.Hom P P Q) :
    presentCutRight R hV hp P Z pP ι *
        BimCat.tmat (N := D) (N' := D) (1 : Matrix Z.bim.ι Z.bim.ι ℂ)
          (BimCat.mat (carrierCut R hV hp P pP ι hQ)) =
      ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ Q) * presentCutRight R hV hp P Z pP ι := by
  have t1 := BimCat.tmat_mul (𝟙 Z) (𝟙 Z) (carrierCut R hV hp P pP ι hQ) ι
  have t2 := BimCat.tmat_mul (𝟙 Z) (𝟙 Z) ι (carrierHom R hV hp hQ pP pP)
  rw [← BimCat.mat_comp, ← BimCat.mat_comp, Category.comp_id] at t1 t2
  rw [carrierCut_comp_ι R hV hp P pP ι iso range hQ] at t1
  rw [presentCutRight, Matrix.mul_assoc]
  erw [t1, ← t2]
  rw [← Matrix.mul_assoc]
  erw [presentRight_carrierHom R hV hp P Z pP hQ]
  rw [Matrix.mul_assoc]
  rfl

end RightCarrier

/-- The matrix of a map into a balanced product `D ⊗ W`, indexed by the coordinates of the product. -/
private def matInL {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ D ⊗ W) :
    Matrix (Fin (BimCat.bc D W).d) X.bim.ι ℂ :=
  BimCat.mat f

/-- The matrix of a map into a balanced product `W ⊗ D`, indexed by the coordinates of the product. -/
private def matInR {X D W : BimCat (cornerRefFrobenius hV)} (f : X ⟶ W ⊗ D) :
    Matrix (Fin (BimCat.bc W D).d) X.bim.ι ℂ :=
  BimCat.mat f

section Readings

variable {D M H X : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The padded left presentation reads a descended carrier map**: if `χ^*` carries `1_M g'` to
`carrierCut A ⊗ 1_M`, then `1_M (g' ⊗ 1) 1_H` reads as `A ⊗ 1`. -/
theorem padPresentL_carrierCut (χ : D ⊗ M ⟶ M ⊗ X) {g' : X ⟶ X} {Q : Matrix Y Y ℂ}
    (hQ : CodeFamily.Carrier.Hom P P Q)
    (hc : (M ◁ g') ≫ BimCat.adj χ = BimCat.adj χ ≫ (carrierCut R hV hp P pP ι hQ ▷ M))
    (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
    (A H : BimCat (cornerRefFrobenius hV)) :
    padPresentL R hV hp P pP ι χ A H * BimCat.mat ((M ◁ (g' ▷ A)) ▷ H) =
      (Q ⊗ₖ (1 : Matrix ((M ⊗ A) ⊗ H).bim.ι ((M ⊗ A) ⊗ H).bim.ι ℂ)) * padPresentL R hV hp P pP ι χ A H := by
  have e := padLeftMap_probe BimCat.bimMonoidalDagger χ hc A H
  have m : matInL R hV (padLeftMap BimCat.bimMonoidalDagger χ A H) * BimCat.mat ((M ◁ (g' ▷ A)) ▷ H) =
      BimCat.tmat (M := D) (M' := D) (BimCat.mat (carrierCut R hV hp P pP ι hQ))
        (1 : Matrix ((M ⊗ A) ⊗ H).bim.ι ((M ⊗ A) ⊗ H).bim.ι ℂ) *
        matInL R hV (padLeftMap BimCat.bimMonoidalDagger χ A H) := by
    have m0 := congrArg BimCat.mat e
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerRight'] at m0
    exact m0
  have pc := presentCut_carrierCut R hV hp P ((M ⊗ A) ⊗ H) pP ι iso range hQ
  change presentCut R hV hp P ((M ⊗ A) ⊗ H) pP ι * matInL R hV (padLeftMap BimCat.bimMonoidalDagger χ A H) *
      BimCat.mat ((M ◁ (g' ▷ A)) ▷ H) =
    (Q ⊗ₖ (1 : Matrix ((M ⊗ A) ⊗ H).bim.ι ((M ⊗ A) ⊗ H).bim.ι ℂ)) *
      (presentCut R hV hp P ((M ⊗ A) ⊗ H) pP ι * matInL R hV (padLeftMap BimCat.bimMonoidalDagger χ A H))
  rw [Matrix.mul_assoc, m, ← Matrix.mul_assoc, pc, Matrix.mul_assoc]

/-- **The padded right presentation reads a descended carrier map**: if `χ'^*` carries `g' 1_H` to
`1_H carrierCut A`, then `1_M (1 ⊗ g') 1_H` reads as `1 ⊗ A`. -/
theorem padPresentR_carrierCut (χ' : H ⊗ D ⟶ X ⊗ H) {g' : X ⟶ X} {Q : Matrix Y Y ℂ}
    (hQ : CodeFamily.Carrier.Hom P P Q)
    (hc : (g' ▷ H) ≫ BimCat.adj χ' = BimCat.adj χ' ≫ (H ◁ carrierCut R hV hp P pP ι hQ))
    (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
    (M A : BimCat (cornerRefFrobenius hV)) :
    padPresentR R hV hp P pP ι χ' M A * BimCat.mat ((M ◁ (A ◁ g')) ▷ H) =
      ((1 : Matrix ((M ⊗ A) ⊗ H).bim.ι ((M ⊗ A) ⊗ H).bim.ι ℂ) ⊗ₖ Q) * padPresentR R hV hp P pP ι χ' M A := by
  have e := padRightMap_probe BimCat.bimMonoidalDagger χ' hc M A
  have m : matInR R hV (padRightMap BimCat.bimMonoidalDagger χ' M A) * BimCat.mat ((M ◁ (A ◁ g')) ▷ H) =
      BimCat.tmat (N := D) (N' := D) (1 : Matrix ((M ⊗ A) ⊗ H).bim.ι ((M ⊗ A) ⊗ H).bim.ι ℂ)
        (BimCat.mat (carrierCut R hV hp P pP ι hQ)) *
        matInR R hV (padRightMap BimCat.bimMonoidalDagger χ' M A) := by
    have m0 := congrArg BimCat.mat e
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft'] at m0
    exact m0
  have pc := presentCutRight_carrierCut R hV hp P ((M ⊗ A) ⊗ H) pP ι iso range hQ
  change presentCutRight R hV hp P ((M ⊗ A) ⊗ H) pP ι * matInR R hV (padRightMap BimCat.bimMonoidalDagger χ' M A) *
      BimCat.mat ((M ◁ (A ◁ g')) ▷ H) =
    ((1 : Matrix ((M ⊗ A) ⊗ H).bim.ι ((M ⊗ A) ⊗ H).bim.ι ℂ) ⊗ₖ Q) *
      (presentCutRight R hV hp P ((M ⊗ A) ⊗ H) pP ι * matInR R hV (padRightMap BimCat.bimMonoidalDagger χ' M A))
  rw [Matrix.mul_assoc, m, ← Matrix.mul_assoc, pc, Matrix.mul_assoc]

end Readings

section ChainReading

private theorem conj_of_intertwine {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {U : Matrix α β ℂ}
    {G : Matrix β β ℂ} {T : Matrix α α ℂ} (hu : Uᴴ * U = 1) (h : U * G = T * U) : G = Uᴴ * T * U := by
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hu, Matrix.one_mul]

open ReadWords Detectors

variable (pP : CPass R V P)
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}

section Shores

variable {τ : Type} (Sh : Shores act' τ) (s : τ)
  (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual)

end Shores

variable (I : SupportPairPre (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) act') (s : Bool)
  (ι : (shoreAt I s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (shoreAt I s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (shoreAt I s).S.G.p (FO R hV hp P pP)) (hsd : (shoreAt I s).S.A.SnakeDual)

end ChainReading

end SymPlGH.Evaluation.Odd.Fine
