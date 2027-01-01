module

public import SymPlGH.Evaluation.Odd.Fine.PresentSeed
public import SymPlGH.Evaluation.Odd.Fine.PaddedUnits
public import SymPlGH.Evaluation.Odd.Detectors.PaddedProjection
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.BimUnitEnd
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Fine.PresentCutTwo

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readings of the padded ordinary passage of a probe letter (Lemma 15.16)

Lemma 15.16 and its padding (conjugating the padded relative crossing by the two presentations
gives the ordinary unitary (2), with genuine unitary mates and the unit flip; (2) passes literally every
transparent state `pK → Z_T` at its value on the unit of `pK`, by the unit flip of the old passage), and
the proof of Lemma 15.16 (the unit of the descended probe from the unit of `D` through `χ`).

For the padded presentations of a probe letter in the coordinates of words (`wordPadding`):

* if the Morita factor `χ` carries the unit of the cut `D` to the unit `η_X` of the probe
  (`χ (η_D ⊗ 1_M) = 1_M ⊗ η_X`), and the image of `η_D` in the opened carrier is the seed of a vector `w` cut by
  the position, then the left presentation reads the padded unit `1_M (η_X ⊗ 1_A) 1_H` as `w ⊗ 1`
  (`wordPadding_unitL`); the mirror through `χ'` with `χ'(1_H ⊗ η_D) = η_X ⊗ 1_H` gives the right presentation
  (`wordPadding_unitR`). These are the unit readings of the carrier flip of the ordinary passage
  (`PaddingData.carrierFlip_of_unitReading`).
* if `D` passes a state `e₀` of the padded unit `M H` through `χ` and `χ'` as through the unit, the ordinary
  passage through the unit sends `x ⊗ e₀ v` to `e₀ v ⊗ x` for every vector `v` of the unit on which the two free
  presentations of the cut agree (`wordPadding_flipUnit`, from `padPresent_throughUnit`): the host flip of
  `PaddingData.hostFlip_of_transparent`;
* for the cut `D ↪ F(P)` by an idempotent position `z` passing `F(P)`, beside the unit: the free presentation has
  range `1 ⊗ z` (`presentCut_unit_mul_adj`, `presentCut_unit_range`), and the left presentation, the unitors of `D`
  and the right presentation send `x ⊗ z(1)` to `z(1) ⊗ x` (`presentCut_unit_swap`: `z(1)` commutes with the vectors
  `1 ⊗ y` of `F(P)` since `z` passes `F(P)`); so `v = z(1)` serves, and a state `u` of `M H` passed by `D` as through
  the unit gives the host flip (`wordPadding_flipUnit_of_pass`);
* the padding of a nonzero state is nonzero at the padded state `u` at `z(1)`, by the snake of `M`
  (`paddedState_ne_zero`, `wordPadding_padMap_ne_zero`);
* the right presentations read a state of `X ⊗ X` as a cup with matrix `W` when its inverse cable through `χ'` is a
  state of the cut letters read by the two-fold right presentation as `1 ⊗ vec W` (`wordPadding_cup`);
* `wordPadding_projectionRule`: **(Lemma 15.16) at the padded ordinary passage (2)** (Lemma 13.3 at
  (2)), from these readings
  (`PaddingData.projectionRule_of_readings`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains ReadWords Detectors
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

variable {R hV} in
/-- The matrix of a map between balanced products, indexed by the coordinates of the products. -/
abbrev matBB {D₁ W₁ W₂ D₂ : BimCat (cornerRefFrobenius hV)} (f : D₁ ⊗ W₁ ⟶ W₂ ⊗ D₂) :
    Matrix (Fin (BimCat.bc W₂ D₂).d) (Fin (BimCat.bc D₁ W₁).d) ℂ :=
  BimCat.mat f

variable {R hV} in
/-- The matrix of a map out of a balanced product, indexed by the coordinates of the product. -/
abbrev matOfBal {D₁ W₁ X : BimCat (cornerRefFrobenius hV)} (f : D₁ ⊗ W₁ ⟶ X) :
    Matrix X.bim.ι (Fin (BimCat.bc D₁ W₁).d) ℂ :=
  BimCat.mat f

section ActionVectors

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}

/-- The right action map on `u ⊗ v`, `v` a vector of the unit, is the right action of the element of `v`. -/
theorem actR_mulVec_tvec (M : BimCat Fr) (u : M.bim.ι → ℂ) (v : (𝟙_ (BimCat Fr)).bim.ι → ℂ) :
    BimCat.actR M *ᵥ (fun (q : M.bim.ι × (𝟙_ (BimCat Fr)).bim.ι) => u q.1 * v q.2) =
      M.bim.right (MulOpposite.op (∑ j, v j • Fr.b j)) *ᵥ u := by
  funext m
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, BimCat.actR, Matrix.of_apply, Finset.op_sum,
    MulOpposite.op_smul, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring

/-- The left action map on `v ⊗ u`, `v` a vector of the unit, is the left action of the element of `v`. -/
theorem actL_mulVec_tvec (M : BimCat Fr) (v : (𝟙_ (BimCat Fr)).bim.ι → ℂ) (u : M.bim.ι → ℂ) :
    BimCat.actL M *ᵥ (fun (q : (𝟙_ (BimCat Fr)).bim.ι × M.bim.ι) => v q.1 * u q.2) =
      M.bim.left (∑ j, v j • Fr.b j) *ᵥ u := by
  funext m
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, BimCat.actL, Matrix.of_apply, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring

end ActionVectors

section PaddedFlip

variable {D M H X : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)

/-- **The padded passage through the unit on the free presentations of the cut** (the padding of Lemma 15.16: the
unit flip of the old passage): if `D` passes a state `e₀` of the padded unit `M H` through `χ` and `χ'` as
through the
unit (`hpass`), the padded passage of the probe through the unit, read by the presentations after `1 ⊗ e₀` and the
free presentation of `D ⊗ K`, is the right free presentation of `K ⊗ D` after the unitors of `D`, followed by
`e₀ ⊗ 1`. -/
theorem padPresent_throughUnit (χ : D ⊗ M ⟶ M ⊗ X) (χ' : H ⊗ D ⟶ X ⊗ H)
    (e₀ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (M ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗ H)
    (hu : (presentCut R hV hp P ((M ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗ H) pP ι)ᴴ *
      presentCut R hV hp P ((M ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗ H) pP ι = 1)
    (hpass : (D ◁ e₀) ≫ BimCat.adj (padLeftMap BimCat.bimMonoidalDagger χ (𝟙_ _) H) ≫
        ((M ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ▷ H) ≫ padRightMap BimCat.bimMonoidalDagger χ' M (𝟙_ _) =
      ((ρ_ D).hom ≫ (λ_ D).inv) ≫ (e₀ ▷ D)) :
    padPresentR R hV hp P pP ι χ' M (𝟙_ _) * BimCat.mat ((M ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ▷ H) *
        (padPresentL R hV hp P pP ι χ (𝟙_ _) H)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat e₀) *
        presentCut R hV hp P (𝟙_ _) pP ι =
      (BimCat.mat e₀ ⊗ₖ (1 : Matrix Y Y ℂ)) * presentCutRight R hV hp P (𝟙_ _) pP ι *
        matBB ((ρ_ D).hom ≫ (λ_ D).inv) := by
  have hmid : matBalR (padRightMap BimCat.bimMonoidalDagger χ' M (𝟙_ _)) *
      BimCat.mat ((M ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ▷ H) *
      (matBalL (padLeftMap BimCat.bimMonoidalDagger χ (𝟙_ _) H))ᴴ *
      BimCat.tmat (M := D) (M' := D) (1 : Matrix D.bim.ι D.bim.ι ℂ) (BimCat.mat e₀) =
      BimCat.tmat (N := D) (N' := D) (BimCat.mat e₀) (1 : Matrix D.bim.ι D.bim.ι ℂ) *
        matBB ((ρ_ D).hom ≫ (λ_ D).inv) :=
    congrArg BimCat.mat hpass
  have nat := presentCut_natural R hV hp P (𝟙_ _) pP ι e₀
  have natR := presentCutRight_natural R hV hp P (𝟙_ _) pP ι e₀
  change presentCutRight R hV hp P ((M ⊗ 𝟙_ _) ⊗ H) pP ι *
      matBalR (padRightMap BimCat.bimMonoidalDagger χ' M (𝟙_ _)) *
      BimCat.mat ((M ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ▷ H) *
      (presentCut R hV hp P ((M ⊗ 𝟙_ _) ⊗ H) pP ι *
        matBalL (padLeftMap BimCat.bimMonoidalDagger χ (𝟙_ _) H))ᴴ *
      ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat e₀) * presentCut R hV hp P (𝟙_ _) pP ι = _
  rw [Matrix.mul_assoc _ ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat e₀), ← nat, Matrix.conjTranspose_mul]
  calc _ = presentCutRight R hV hp P ((M ⊗ 𝟙_ _) ⊗ H) pP ι *
        (matBalR (padRightMap BimCat.bimMonoidalDagger χ' M (𝟙_ _)) *
          BimCat.mat ((M ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ▷ H) *
          (matBalL (padLeftMap BimCat.bimMonoidalDagger χ (𝟙_ _) H))ᴴ *
          ((presentCut R hV hp P ((M ⊗ 𝟙_ _) ⊗ H) pP ι)ᴴ *
            presentCut R hV hp P ((M ⊗ 𝟙_ _) ⊗ H) pP ι) *
          BimCat.tmat (M := D) (M' := D) (1 : Matrix D.bim.ι D.bim.ι ℂ) (BimCat.mat e₀)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hu, Matrix.mul_one, hmid, ← Matrix.mul_assoc, natR]

end PaddedFlip

section CutUnit

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The free presentation of the cut beside the unit has range the position**: `P P^* = 1 ⊗ z` for the cut
`D ↪ F(P)` by a position `z` passing `F(P)`. -/
theorem presentCut_unit_mul_adj (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
    (pF : UnitCommutes z (FO R hV hp P pP)) :
    presentCut R hV hp P (𝟙_ _) pP ι * (presentCut R hV hp P (𝟙_ _) pP ι)ᴴ =
      (1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat z := by
  have e : (BimCat.adj ι ▷ 𝟙_ (BimCat (cornerRefFrobenius hV))) ≫ (ι ▷ 𝟙_ (BimCat (cornerRefFrobenius hV))) =
      FO R hV hp P pP ◁ z := by
    rw [← comp_whiskerRight, range, unitLeft_eq_unitRight pF, ← whiskerLeft_unitLeft, unitLeft_unit]
  have m : BimCat.tmat (N := 𝟙_ (BimCat (cornerRefFrobenius hV))) (N' := 𝟙_ (BimCat (cornerRefFrobenius hV)))
        (BimCat.mat ι) (1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
          (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) *
      BimCat.tmat (N := 𝟙_ (BimCat (cornerRefFrobenius hV))) (N' := 𝟙_ (BimCat (cornerRefFrobenius hV)))
        (BimCat.mat ι)ᴴ (1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
          (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) =
      BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp P pP)
        (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) (BimCat.mat z) :=
    congrArg BimCat.mat e
  rw [presentCut, Matrix.conjTranspose_mul, BimCat.tmat_conjTranspose, Matrix.conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (presentLeft R hV hp P _ pP)ᴴ, m, ← Matrix.mul_assoc,
    presentLeft_natural, Matrix.mul_assoc, (presentLeft_unitary R hV hp P _ pP).1, Matrix.mul_one]

/-- **The vectors of an idempotent position lie in the range of the free presentation of the cut beside the
unit**: `P P^* (x ⊗ z c) = x ⊗ z c`. -/
theorem presentCut_unit_range (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
    (pF : UnitCommutes z (FO R hV hp P pP)) (hz : z ≫ z = z)
    (c : (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι → ℂ) (xv : Y → ℂ) :
    (presentCut R hV hp P (𝟙_ _) pP ι * (presentCut R hV hp P (𝟙_ _) pP ι)ᴴ) *ᵥ
        (fun q => xv q.1 * (BimCat.mat z *ᵥ c) q.2) = fun q => xv q.1 * (BimCat.mat z *ᵥ c) q.2 := by
  have hm : BimCat.mat z * BimCat.mat z = BimCat.mat z := congrArg BimCat.mat hz
  rw [presentCut_unit_mul_adj R hV hp P pP ι range pF, PaddingData.one_kron_mulVec_tvec, Matrix.mulVec_mulVec,
    hm]

/-- **The two free presentations of the cut agree at the position** (the padding of Lemma 15.16: `pP` is free on the
left with `pK ⊗ D_L` and on the right with `D_L ⊗ pK`): beside the unit, the left presentation of `D ⊗ K`, the
unitors of `D` and the right presentation of `K ⊗ D` send `x ⊗ z(1)` to `z(1) ⊗ x`, for the cut `D ↪ F(P)` by an
idempotent position `z` passing `F(P)`. -/
theorem presentCut_unit_swap (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
    (pF : UnitCommutes z (FO R hV hp P pP)) (hz : z ≫ z = z) (xv : Y → ℂ) :
    (presentCutRight R hV hp P (𝟙_ _) pP ι * matBB ((ρ_ D).hom ≫ (λ_ D).inv) *
        (presentCut R hV hp P (𝟙_ _) pP ι)ᴴ) *ᵥ
        (fun q => xv q.1 * (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) q.2) =
      fun q => (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) q.1 * xv q.2 := by
  -- the element of the position
  obtain ⟨p, hpdef⟩ : ∃ p, p = BimCat.unitElt (cornerRefFrobenius hV) z := ⟨_, rfl⟩
  have hvp : ∑ j, (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) j • (cornerRefFrobenius hV).b j = p := by
    rw [hpdef]
    rfl
  have hmat : BimCat.mat z = (cornerRefFrobenius hV).leftMat p := by
    rw [hpdef]
    exact BimCat.mat_eq_leftMat (cornerRefFrobenius hV) z
  have hpc : ∀ a, p * a = a * p := by
    intro a
    apply (cornerRefFrobenius hV).leftMat_injective
    have h : BimCat.mat z * (cornerRefFrobenius hV).leftMat a = (cornerRefFrobenius hV).leftMat a * BimCat.mat z :=
      z.left_comm a
    rw [hmat] at h
    rw [map_mul, map_mul, h]
  have hpp : p * p = p := by
    apply (cornerRefFrobenius hV).leftMat_injective
    have h : BimCat.mat z * BimCat.mat z = BimCat.mat z := congrArg BimCat.mat hz
    rw [hmat] at h
    rw [map_mul, h]
  have hzc : z = BimCat.centralUnit p hpc := BimCat.mat_injective (by rw [BimCat.mat_centralUnit]; exact hmat)
  have hW : BimCat.mat (unitLeft z (FO R hV hp P pP)) = (FO R hV hp P pP).bim.left p := by
    rw [hzc]
    exact BimCat.mat_unitLeft p hpc (FO R hV hp P pP)
  have hLR : (FO R hV hp P pP).bim.left p = (FO R hV hp P pP).bim.right (MulOpposite.op p) :=
    (BimCat.unitCommutes_iff p hpc (FO R hV hp P pP)).1 (hzc ▸ pF)
  -- the unitors of the cut are those of the opened carrier, compressed by the cut
  have hcat : (BimCat.adj ι ▷ 𝟙_ (BimCat (cornerRefFrobenius hV))) ≫ ((ρ_ D).hom ≫ (λ_ D).inv) ≫
      (𝟙_ (BimCat (cornerRefFrobenius hV)) ◁ ι) =
      (ρ_ (FO R hV hp P pP)).hom ≫ unitLeft z (FO R hV hp P pP) ≫ (λ_ (FO R hV hp P pP)).inv := by
    simp only [Category.assoc]
    rw [rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, ← Category.assoc (BimCat.adj ι), range]
  have hB : presentCutRight R hV hp P (𝟙_ _) pP ι * matBB ((ρ_ D).hom ≫ (λ_ D).inv) *
      (presentCut R hV hp P (𝟙_ _) pP ι)ᴴ =
      presentRight R hV hp P (𝟙_ _) pP *
        matBB ((ρ_ (FO R hV hp P pP)).hom ≫ unitLeft z (FO R hV hp P pP) ≫ (λ_ (FO R hV hp P pP)).inv) *
        (presentLeft R hV hp P (𝟙_ _) pP)ᴴ := by
    have e : BimCat.tmat (M := 𝟙_ (BimCat (cornerRefFrobenius hV))) (M' := 𝟙_ (BimCat (cornerRefFrobenius hV)))
          (1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ)
          (BimCat.mat ι) * matBB ((ρ_ D).hom ≫ (λ_ D).inv) *
        BimCat.tmat (N := 𝟙_ (BimCat (cornerRefFrobenius hV))) (N' := 𝟙_ (BimCat (cornerRefFrobenius hV)))
          (BimCat.mat ι)ᴴ
          (1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) =
        matBB ((ρ_ (FO R hV hp P pP)).hom ≫ unitLeft z (FO R hV hp P pP) ≫ (λ_ (FO R hV hp P pP)).inv) :=
      congrArg BimCat.mat hcat
    rw [presentCutRight, presentCut, Matrix.conjTranspose_mul, BimCat.tmat_conjTranspose, Matrix.conjTranspose_one,
      ← e]
    simp only [Matrix.mul_assoc]
  have hsplit : presentRight R hV hp P (𝟙_ _) pP *
      matBB ((ρ_ (FO R hV hp P pP)).hom ≫ unitLeft z (FO R hV hp P pP) ≫ (λ_ (FO R hV hp P pP)).inv) *
      (presentLeft R hV hp P (𝟙_ _) pP)ᴴ =
      presentRight R hV hp P (𝟙_ _) pP * matBalR (λ_ (FO R hV hp P pP)).inv *
        BimCat.mat (unitLeft z (FO R hV hp P pP)) *
        (matOfBal (ρ_ (FO R hV hp P pP)).hom * (presentLeft R hV hp P (𝟙_ _) pP)ᴴ) := by
    change presentRight R hV hp P (𝟙_ _) pP * (matBalR (λ_ (FO R hV hp P pP)).inv *
        BimCat.mat (unitLeft z (FO R hV hp P pP)) * matOfBal (ρ_ (FO R hV hp P pP)).hom) *
        (presentLeft R hV hp P (𝟙_ _) pP)ᴴ = _
    simp only [Matrix.mul_assoc]
  -- the right unitor read on the left presentation, the left unitor on the right one
  have h1 : matOfBal (ρ_ (FO R hV hp P pP)).hom * (presentLeft R hV hp P (𝟙_ _) pP)ᴴ =
      BimCat.actR (FO R hV hp P pP) * (unitTensor R hV hp P pP ⊗ₖ
        (1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ)) := by
    have hb : BimCat.actR (FO R hV hp P pP) * (FO R hV hp P pP).bim.balancing
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim (cornerRefFrobenius hV).toSeparability =
        BimCat.actR (FO R hV hp P pP) := BimCat.actR_bal (FO R hV hp P pP)
    have hr := (BimCat.bc (FO R hV hp P pP) (𝟙_ (BimCat (cornerRefFrobenius hV)))).range
    change BimCat.actR (FO R hV hp P pP) * (BimCat.bc (FO R hV hp P pP) (𝟙_ (BimCat (cornerRefFrobenius hV)))).E *
        ((unitTensor R hV hp P pP ⊗ₖ (1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
          (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ))ᴴ *
          (FO R hV hp P pP).bim.balancing (𝟙_ (BimCat (cornerRefFrobenius hV))).bim
            (cornerRefFrobenius hV).toSeparability *
          (BimCat.bc (FO R hV hp P pP) (𝟙_ (BimCat (cornerRefFrobenius hV)))).E)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      RefBimodule.balancing_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.bc _ _).E, hr,
      ← Matrix.mul_assoc, hb, ← Matrix.mul_assoc, hb]
  have h2 : presentRight R hV hp P (𝟙_ _) pP * matBalR (λ_ (FO R hV hp P pP)).inv =
      (BimCat.actL (FO R hV hp P pP) * ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP))ᴴ := by
    have hb : (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
        (cornerRefFrobenius hV).toSeparability * (BimCat.actL (FO R hV hp P pP))ᴴ =
        (BimCat.actL (FO R hV hp P pP))ᴴ := by
      have e := congrArg Matrix.conjTranspose (BimCat.actL_bal (FO R hV hp P pP))
      rw [Matrix.conjTranspose_mul, RefBimodule.balancing_conjTranspose] at e
      exact e
    have hr := (BimCat.bc (𝟙_ (BimCat (cornerRefFrobenius hV))) (FO R hV hp P pP)).range
    change ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
          (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
          (cornerRefFrobenius hV).toSeparability *
        (BimCat.bc (𝟙_ (BimCat (cornerRefFrobenius hV))) (FO R hV hp P pP)).E *
        (BimCat.actL (FO R hV hp P pP) * (BimCat.bc (𝟙_ (BimCat (cornerRefFrobenius hV))) (FO R hV hp P pP)).E)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (BimCat.bc _ _).E,
      hr, Matrix.mul_assoc, hb, Matrix.mul_assoc, hb]
  have h3 : (BimCat.actL (FO R hV hp P pP) * ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP))ᴴ *
      (BimCat.actL (FO R hV hp P pP) * ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)) = 1 := by
    have hc := presentMapR_coisometry R hV hp P (𝟙_ (BimCat (cornerRefFrobenius hV))) pP
    have hL : (BimCat.actL (FO R hV hp P pP))ᴴ * BimCat.actL (FO R hV hp P pP) =
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
          (cornerRefFrobenius hV).toSeparability := BimCat.actL_adj_mul (FO R hV hp P pP)
    have hBB : (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
          (cornerRefFrobenius hV).toSeparability *
        ((𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
          (cornerRefFrobenius hV).toSeparability)ᴴ =
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
          (cornerRefFrobenius hV).toSeparability := by
      rw [RefBimodule.balancing_conjTranspose, RefBimodule.balancing_idem]
    change ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
          (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
          (cornerRefFrobenius hV).toSeparability *
        (((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
          (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
        (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing (FO R hV hp P pP).bim
          (cornerRefFrobenius hV).toSeparability)ᴴ = 1 at hc
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((𝟙_ (BimCat (cornerRefFrobenius hV))).bim.balancing _ _), hBB] at hc
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.actL (FO R hV hp P pP))ᴴ, hL]
    exact hc
  calc (presentCutRight R hV hp P (𝟙_ _) pP ι * matBB ((ρ_ D).hom ≫ (λ_ D).inv) *
        (presentCut R hV hp P (𝟙_ _) pP ι)ᴴ) *ᵥ
        (fun q => xv q.1 * (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) q.2)
      = (BimCat.actL (FO R hV hp P pP) * ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
            (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP))ᴴ *ᵥ
          ((FO R hV hp P pP).bim.left p *ᵥ (BimCat.actR (FO R hV hp P pP) *ᵥ
            ((unitTensor R hV hp P pP ⊗ₖ (1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
              (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ)) *ᵥ
              (fun q => xv q.1 * (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) q.2)))) := by
        rw [hB, hsplit, h2, hW, h1]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (BimCat.actL (FO R hV hp P pP) * ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
            (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP))ᴴ *ᵥ
          ((FO R hV hp P pP).bim.left p *ᵥ ((FO R hV hp P pP).bim.left p *ᵥ (unitTensor R hV hp P pP *ᵥ xv))) := by
        rw [PaddingData.kron_one_mulVec_tvec (unitTensor R hV hp P pP) xv
            (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1),
          actR_mulVec_tvec (FO R hV hp P pP) (unitTensor R hV hp P pP *ᵥ xv)
            (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1), hvp, ← hLR]
    _ = (BimCat.actL (FO R hV hp P pP) * ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
            (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP))ᴴ *ᵥ
          ((BimCat.actL (FO R hV hp P pP) * ((1 : Matrix (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι
            (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)) *ᵥ
            (fun q => (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) q.1 * xv q.2)) := by
        rw [Matrix.mulVec_mulVec (M := (FO R hV hp P pP).bim.left p) (N := (FO R hV hp P pP).bim.left p),
          ← map_mul, hpp, ← hvp,
          ← actL_mulVec_tvec (FO R hV hp P pP) (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1)
            (unitTensor R hV hp P pP *ᵥ xv),
          ← PaddingData.one_kron_mulVec_tvec (unitTensor R hV hp P pP)
            (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) xv,
          Matrix.mulVec_mulVec (M := BimCat.actL (FO R hV hp P pP))]
    _ = fun q => (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) q.1 * xv q.2 := by
        rw [Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]

end CutUnit

section PaddedState

variable {M H : BimCat (cornerRefFrobenius hV)}
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **A padded state is nonzero at the position when its middle is** (Lemma 15.16: the two pads are faithful):
for a state `u` of `M H` with an evaluation `H M → 1` satisfying the snake of `M`, and a position `z` acting as the
identity on the left of `M`, the state `(1_M ⊗ t ⊗ 1_H) u` of a state `t` with `1_M ⊗ t ≠ 0` is nonzero at
`z(1)`. -/
theorem paddedState_ne_zero (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ M ⊗ H)
    (ev : H ⊗ M ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))
    (hsn : (λ_ M).inv ≫ (u ▷ M) ≫ (α_ M H M).hom ≫ (M ◁ ev) ≫ (ρ_ M).hom = 𝟙 M) {A' : BimCat (cornerRefFrobenius hV)}
    (hZ : unitLeft z ((M ⊗ A') ⊗ H) = 𝟙 _) (t : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ A') (ht : M ◁ t ≠ 0) :
    BimCat.mat ((M ◁ t) ▷ H) *ᵥ
        (BimCat.mat (u ≫ ((ρ_ M).inv ▷ H)) *ᵥ (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1)) ≠ 0 := by
  -- the padded state is fixed by the position
  have hzG : z ≫ ((u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H)) = (u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H) := by
    rw [← unitLeft_unit z, unitLeft_natural, hZ, Category.comp_id]
  -- the snake of `M` recovers `1_M ⊗ t` from the padded state
  have hsnake : (λ_ M).inv ≫ (((u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H)) ▷ M) ≫ (α_ (M ⊗ A') H M).hom ≫
      ((M ⊗ A') ◁ ev) ≫ (ρ_ (M ⊗ A')).hom = (ρ_ M).inv ≫ (M ◁ t) := by
    calc (λ_ M).inv ≫ (((u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H)) ▷ M) ≫ (α_ (M ⊗ A') H M).hom ≫
          ((M ⊗ A') ◁ ev) ≫ (ρ_ (M ⊗ A')).hom
        = 𝟙 _ ⊗≫ (u ▷ M) ⊗≫ ((M ◁ t) ▷ (H ⊗ M) ≫ (M ⊗ A') ◁ ev) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (u ▷ M) ⊗≫ ((M ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ◁ ev ≫
            (M ◁ t) ▷ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = ((λ_ M).inv ≫ (u ▷ M) ≫ (α_ M H M).hom ≫ (M ◁ ev) ≫ (ρ_ M).hom) ≫ (ρ_ M).inv ≫ (M ◁ t) := by
          monoidal
      _ = (ρ_ M).inv ≫ (M ◁ t) := by
          rw [hsn, Category.id_comp]
  intro h0
  have h1 : BimCat.mat ((u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H)) *ᵥ (cornerRefFrobenius hV).coordV 1 = 0 := by
    rw [← hzG]
    change (BimCat.mat ((M ◁ t) ▷ H) * BimCat.mat (u ≫ ((ρ_ M).inv ▷ H)) * BimCat.mat z) *ᵥ
      (cornerRefFrobenius hV).coordV 1 = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h0
  have hG0 : (u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H) = 0 := by
    apply BimCat.mat_injective
    rw [BimCat.mat_zero]
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    simp only [Matrix.toLin'_apply, Matrix.zero_mulVec]
    obtain ⟨a, rfl⟩ : ∃ a, (cornerRefFrobenius hV).coordV a = w := ⟨_, (cornerRefFrobenius hV).coordV_sum w⟩
    have hR : BimCat.mat ((u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H)) *
        (cornerRefFrobenius hV).rightMat (MulOpposite.op a) =
        ((M ⊗ A') ⊗ H).bim.right (MulOpposite.op a) * BimCat.mat ((u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H)) :=
      ((u ≫ ((ρ_ M).inv ▷ H)) ≫ ((M ◁ t) ▷ H)).right_comm (MulOpposite.op a)
    rw [← (cornerRefFrobenius hV).rightMat_mulVec a, Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_zero]
  apply ht
  have e := hsnake
  rw [hG0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero] at e
  have e' := congrArg (fun k => (ρ_ M).hom ≫ k) e
  simp only [Limits.comp_zero, Iso.hom_inv_id_assoc] at e'
  exact e'.symm

end PaddedState

section WordUnit

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x : L}
  (χ : D ⊗ read m ⟶ read m ⊗ read x) (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _)
  (χ' : read h ⊗ D ⟶ read x ⊗ read h) (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _)
  (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
  (pF : UnitCommutes z (FO R hV hp P pP)) (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
  (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
  (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)

/-- **The left padded presentation reads the unit of the probe** (the padding of Lemma 15.16; the unit flip of the
padded passage). -/
theorem wordPadding_unitL {w : Matrix Y Unit ℂ} (hw : (carrierData R P hV hp pP).PassesLiterally w)
    (ηD : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D) (ηX : 𝟙_ (Words read) ⟶ .letter x)
    (hD : ηD ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP))
    (hunit : (ρ_ (read m)).hom ≫ (λ_ (read m)).inv ≫ (ηD ▷ read m) ≫ χ = read m ◁ ηX.hom) (A : Words read) :
    Coord.mat ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.padMap
        ((λ_ A).inv ≫ (ηX ▷ A)) ≫
        ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.presL A).hom) =
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.leftCol
        (fun y => w y ()) := by
  set A' := SymPlGH.Decision.Spaces.Words.real read A
  have hZ : unitLeft z ((read m ⊗ A') ⊗ read h) = 𝟙 _ := by
    rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight, hM, id_whiskerRight, id_whiskerRight]
  have hpad := padLeftMap_unit BimCat.bimMonoidalDagger χ hχ.1 ηD ηX.hom hunit A' (read h)
  have hcut := presentCut_unit R hV hp P ((read m ⊗ A') ⊗ read h) pP ι hw ηD hD pF hZ
  change presentCut R hV hp P ((read m ⊗ A') ⊗ read h) pP ι *
      matBalL (padLeftMap BimCat.bimMonoidalDagger χ A' (read h)) *
      BimCat.mat ((read m ◁ ((λ_ A').inv ≫ (ηX.hom ▷ A'))) ▷ read h) = _
  rw [Matrix.mul_assoc]
  change presentCut R hV hp P ((read m ⊗ A') ⊗ read h) pP ι *
      matBalL (((read m ◁ ((λ_ A').inv ≫ (ηX.hom ▷ A'))) ▷ read h) ≫
        padLeftMap BimCat.bimMonoidalDagger χ A' (read h)) = _
  rw [hpad, hcut]
  rfl

/-- **The right padded presentation reads the unit of the probe** (the padding of Lemma 15.16; the unit flip of the
padded passage). -/
theorem wordPadding_unitR {w : Matrix Y Unit ℂ} (hw : (carrierData R P hV hp pP).PassesLiterally w)
    (ηD : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D) (ηX : 𝟙_ (Words read) ⟶ .letter x)
    (hD : ηD ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP))
    (hunit : (λ_ (read h)).hom ≫ (ρ_ (read h)).inv ≫ (read h ◁ ηD) ≫ χ' = ηX.hom ▷ read h) (A : Words read) :
    Coord.mat ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.padMap
        ((ρ_ A).inv ≫ (A ◁ ηX)) ≫
        ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.presR A).hom) =
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.rightCol
        (fun y => w y ()) := by
  set A' := SymPlGH.Decision.Spaces.Words.real read A
  have hZ : unitRight z ((read m ⊗ A') ⊗ read h) = 𝟙 _ := by
    rw [MoritaWire.unitRight_tensor, hH, MonoidalCategory.whiskerLeft_id]
  have hpad := padRightMap_unit BimCat.bimMonoidalDagger χ' hχ'.1 ηD ηX.hom hunit (read m) A'
  have hcut := presentCutRight_unit R hV hp P ((read m ⊗ A') ⊗ read h) pP ι hw ηD hD hZ
  change presentCutRight R hV hp P ((read m ⊗ A') ⊗ read h) pP ι *
      matBalR (padRightMap BimCat.bimMonoidalDagger χ' (read m) A') *
      BimCat.mat ((read m ◁ ((ρ_ A').inv ≫ (A' ◁ ηX.hom))) ▷ read h) = _
  rw [Matrix.mul_assoc]
  change presentCutRight R hV hp P ((read m ⊗ A') ⊗ read h) pP ι *
      matBalR (((read m ◁ ((ρ_ A').inv ≫ (A' ◁ ηX.hom))) ▷ read h) ≫
        padRightMap BimCat.bimMonoidalDagger χ' (read m) A') = _
  rw [hpad, hcut]
  rfl

/-- **The ordinary passage through the unit passes the padded unit** (the padding of Lemma 15.16: the padded passage
passes literally each transparent state `pK → Z_T`, evaluated at the unit of `pK`, through the unit flip of the old
passage), at `T = 1`: for a state `e₀` of the padded unit `M H` which `D` passes through `χ` and `χ'` as through the
unit (`hpass`), and a vector `v` of the unit in the range of the free presentation of the cut (`hrange`) on which the
two free presentations of the cut agree (`hswap`), the ordinary passage of the probe through the unit sends
`x ⊗ u₀` to `u₀ ⊗ x`, `u₀ = e₀ v`. -/
theorem wordPadding_flipUnit (e₀ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶
      (read m ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗ read h)
    (v : (𝟙_ (BimCat (cornerRefFrobenius hV))).bim.ι → ℂ)
    (hpass : (D ◁ e₀) ≫ BimCat.adj (padLeftMap BimCat.bimMonoidalDagger χ (𝟙_ _) (read h)) ≫
        ((read m ◁ ((ρ_ (read x)).hom ≫ (λ_ (read x)).inv)) ▷ read h) ≫
        padRightMap BimCat.bimMonoidalDagger χ' (read m) (𝟙_ _) = ((ρ_ D).hom ≫ (λ_ D).inv) ≫ (e₀ ▷ D))
    (hrange : ∀ xv : Y → ℂ,
      (presentCut R hV hp P (𝟙_ _) pP ι * (presentCut R hV hp P (𝟙_ _) pP ι)ᴴ) *ᵥ (fun p => xv p.1 * v p.2) =
        fun p => xv p.1 * v p.2)
    (hswap : ∀ xv : Y → ℂ,
      (presentCutRight R hV hp P (𝟙_ _) pP ι * matBB ((ρ_ D).hom ≫ (λ_ D).inv) *
        (presentCut R hV hp P (𝟙_ _) pP ι)ᴴ) *ᵥ (fun p => xv p.1 * v p.2) = fun p => v p.1 * xv p.2)
    (xv : Y → ℂ) :
    Coord.mat ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.ordinaryPassage
        (Passage.throughUnit _)).map *ᵥ (fun p => xv p.1 * (BimCat.mat e₀ *ᵥ v) p.2) =
      fun p => (BimCat.mat e₀ *ᵥ v) p.1 * xv p.2 := by
  have hZ₀ : unitLeft z ((read m ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗ read h) = 𝟙 _ := by
    rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight, hM, id_whiskerRight, id_whiskerRight]
  have core := padPresent_throughUnit R hV hp P pP ι χ χ' e₀
    (presentCut_unitary R hV hp P _ pP ι iso range pF hZ₀).2 hpass
  change (padPresentR R hV hp P pP ι χ' (read m) (𝟙_ _) *
      BimCat.mat ((read m ◁ ((ρ_ (read x)).hom ≫ (λ_ (read x)).inv)) ▷ read h) *
      (padPresentL R hV hp P pP ι χ (𝟙_ _) (read h))ᴴ) *ᵥ
      (fun (p : Y × ((read m ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗ read h).bim.ι) =>
        xv p.1 * (BimCat.mat e₀ *ᵥ v) p.2) =
    fun (p : ((read m ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV))) ⊗ read h).bim.ι × Y) =>
      (BimCat.mat e₀ *ᵥ v) p.1 * xv p.2
  rw [← PaddingData.one_kron_mulVec_tvec (BimCat.mat e₀) xv v, ← hrange xv,
    ← PaddingData.kron_one_mulVec_tvec (BimCat.mat e₀) v xv, ← hswap xv]
  simp only [Matrix.mulVec_mulVec]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [core]

/-- **The ordinary passage through the unit passes the padded state of the pads at the position** (the padding of
Lemma 15.16: the unit flip of the old passage): if `D` passes a state `u` of `M H` through `χ` and `χ'` as
through the
unit (`hu`), for an idempotent position `z` the ordinary passage of the probe through the unit sends `x ⊗ u₀` to
`u₀ ⊗ x`, `u₀` the padded state `u` at `z(1)`. -/
theorem wordPadding_flipUnit_of_pass (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ read m ⊗ read h)
    (hu : (ρ_ D).inv ≫ (D ◁ u) ≫ (α_ D (read m) (read h)).inv ≫ (χ ▷ read h) ≫
        (α_ (read m) (read x) (read h)).hom ≫ (read m ◁ BimCat.adj χ') =
      (λ_ D).inv ≫ (u ▷ D) ≫ (α_ (read m) (read h) D).hom)
    (hz : z ≫ z = z) (xv : Y → ℂ) :
    Coord.mat ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.ordinaryPassage
        (Passage.throughUnit _)).map *ᵥ
        (fun p => xv p.1 * (BimCat.mat (u ≫ ((ρ_ (read m)).inv ▷ read h)) *ᵥ
          (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1)) p.2) =
      fun p => (BimCat.mat (u ≫ ((ρ_ (read m)).inv ▷ read h)) *ᵥ
        (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1)) p.1 * xv p.2 :=
  wordPadding_flipUnit R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc (u ≫ ((ρ_ (read m)).inv ▷ read h))
    (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1) (padMaps_unitPass BimCat.bimMonoidalDagger χ χ' u hu)
    (fun xv => presentCut_unit_range R hV hp P pP ι range pF hz _ xv)
    (fun xv => presentCut_unit_swap R hV hp P pP ι range pF hz xv) xv

/-- **A nonzero state has nonzero padded range** (Lemma 15.16: the two pads are faithful, and the transparent state
has nonzero padded range): for a state `u` of `M H` with an evaluation `H M → 1` satisfying the snake of
`M`, the padding of a nonzero state `y` of a word is nonzero at the padded state `u` at `z(1)`. -/
theorem wordPadding_padMap_ne_zero (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ read m ⊗ read h)
    (ev : read h ⊗ read m ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))
    (hsn : (λ_ (read m)).inv ≫ (u ▷ read m) ≫ (α_ (read m) (read h) (read m)).hom ≫ (read m ◁ ev) ≫
      (ρ_ (read m)).hom = 𝟙 (read m))
    {A : Words read} (y : 𝟙_ (Words read) ⟶ A) (hy : y ≠ 0) :
    Coord.mat ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.padMap y) *ᵥ
        (BimCat.mat (u ≫ ((ρ_ (read m)).inv ▷ read h)) *ᵥ
          (BimCat.mat z *ᵥ (cornerRefFrobenius hV).coordV 1)) ≠ 0 := by
  have hZ : unitLeft z ((read m ⊗ SymPlGH.Decision.Spaces.Words.real read A) ⊗ read h) = 𝟙 _ := by
    rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight, hM, id_whiskerRight, id_whiskerRight]
  have ht : read m ◁ y.hom ≠ 0 := by
    intro h0
    apply hy
    apply lc
    rw [MonoidalPreadditive.whiskerLeft_zero]
    ext
    exact h0
  exact paddedState_ne_zero R hV u ev hsn hZ y.hom ht

/-- **The right presentations read a state of two probe letters as a cup** (the padding of Lemma 15.16, the closing
of the probe strand): if the inverse cable of `χ'` moves `H` across the state `c_X` of `X ⊗ X` to a state `c_D`
of the
cut letters beside `H` (`hc`), and the two-fold right presentation of the cut reads `c_D` beside every bimodule as
the vector of a matrix `W` (`hread`), then the padded opening by `c_X`, read by the right presentations, is the cup
with matrix `W`. -/
theorem wordPadding_cup (cX : 𝟙_ (Words read) ⟶ .letter x ⊗ .letter x)
    (cD : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D ⊗ D)
    (hc : (λ_ (read h)).inv ≫ (cX.hom ▷ read h) ≫ BimCat.adj (mateCable χ' χ') =
      (ρ_ (read h)).inv ≫ (read h ◁ cD))
    (W : Matrix Y Y ℂ)
    (hread : ∀ Z : BimCat (cornerRefFrobenius hV), unitRight z Z = 𝟙 Z → presentCutRight₂ R hV hp P Z pP ι *
        matBalR ((ρ_ Z).inv ≫ (Z ◁ cD) ≫ (α_ Z D D).inv) =
      Matrix.of fun (q : Z.bim.ι × (Y × Y)) (a : Z.bim.ι) => if q.1 = a then W q.2.1 q.2.2 else 0)
    (A : Words read) :
    Coord.mat ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.padMap
        (PaddingData.openBy (A := A) cX) ≫
        ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.presR (A ⊗ .letter x)).hom ≫
        (((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.presR A).hom ▷
          (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.Xo)) =
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.cupCol W := by
  set A' := SymPlGH.Decision.Spaces.Words.real read A
  have hZ : unitRight z ((read m ⊗ A') ⊗ read h) = 𝟙 _ := by
    rw [MoritaWire.unitRight_tensor, hH, MonoidalCategory.whiskerLeft_id]
  have hstate := padRightMap₂_state BimCat.bimMonoidalDagger χ' cX.hom cD hc (read m) A'
  have h2 := padPresentR_two R hV hp P pP ι χ' (read m) A'
  have hsplit : (read m ◁ ((ρ_ A').inv ≫ (A' ◁ cX.hom) ≫ (α_ A' (read x) (read x)).inv)) ▷ read h =
      ((read m ◁ ((ρ_ A').inv ≫ (A' ◁ cX.hom))) ▷ read h) ≫ ((read m ◁ (α_ A' (read x) (read x)).inv) ▷ read h) := by
    rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hperm : (Coord.permMatrix (Equiv.prodAssoc ((read m ⊗ A') ⊗ read h).bim.ι Y Y))ᴴ *
      Coord.permMatrix (Equiv.prodAssoc ((read m ⊗ A') ⊗ read h).bim.ι Y Y) = 1 := by
    rw [Coord.permMatrix_conjTranspose, Coord.permMatrix_symm_mul]
  change (padPresentR R hV hp P pP ι χ' (read m) A' ⊗ₖ (1 : Matrix Y Y ℂ)) *
      padPresentR R hV hp P pP ι χ' (read m) (A' ⊗ read x) *
      BimCat.mat ((read m ◁ ((ρ_ A').inv ≫ (A' ◁ cX.hom) ≫ (α_ A' (read x) (read x)).inv)) ▷ read h) =
    PaddingData.cupMat (Z := ((read m ⊗ A') ⊗ read h).bim.ι) (Y := Y) W
  rw [hsplit, BimCat.mat_comp]
  calc (padPresentR R hV hp P pP ι χ' (read m) A' ⊗ₖ (1 : Matrix Y Y ℂ)) *
        padPresentR R hV hp P pP ι χ' (read m) (A' ⊗ read x) *
        (BimCat.mat ((read m ◁ (α_ A' (read x) (read x)).inv) ▷ read h) *
          BimCat.mat ((read m ◁ ((ρ_ A').inv ≫ (A' ◁ cX.hom))) ▷ read h))
      = (Coord.permMatrix (Equiv.prodAssoc ((read m ⊗ A') ⊗ read h).bim.ι Y Y))ᴴ *
          (Coord.permMatrix (Equiv.prodAssoc ((read m ⊗ A') ⊗ read h).bim.ι Y Y) *
            (padPresentR R hV hp P pP ι χ' (read m) A' ⊗ₖ (1 : Matrix Y Y ℂ)) *
            padPresentR R hV hp P pP ι χ' (read m) (A' ⊗ read x) *
            BimCat.mat ((read m ◁ (α_ A' (read x) (read x)).inv) ▷ read h)) *
          BimCat.mat ((read m ◁ ((ρ_ A').inv ≫ (A' ◁ cX.hom))) ▷ read h) := by
        simp only [← Matrix.mul_assoc]
        rw [hperm, Matrix.one_mul]
    _ = _ := by rw [h2]
    _ = (Coord.permMatrix (Equiv.prodAssoc ((read m ⊗ A') ⊗ read h).bim.ι Y Y))ᴴ *
          (presentCutRight₂ R hV hp P ((read m ⊗ A') ⊗ read h) pP ι *
            matBalR (((read m ◁ ((ρ_ A').inv ≫ (A' ◁ cX.hom))) ▷ read h) ≫
              padRightMap₂ BimCat.bimMonoidalDagger χ' (read m) A')) := by
        simp only [Matrix.mul_assoc]
        rfl
    _ = (Coord.permMatrix (Equiv.prodAssoc ((read m ⊗ A') ⊗ read h).bim.ι Y Y))ᴴ *
          Matrix.of (fun (q : ((read m ⊗ A') ⊗ read h).bim.ι × (Y × Y)) (a : ((read m ⊗ A') ⊗ read h).bim.ι) =>
            if q.1 = a then W q.2.1 q.2.2 else 0) := by
        rw [hstate, hread _ hZ]
    _ = PaddingData.cupMat (Z := ((read m ⊗ A') ⊗ read h).bim.ι) (Y := Y) W := by
        rw [Coord.permMatrix_conjTranspose, Coord.permMatrix_mul]
        ext ⟨⟨a, y⟩, y'⟩ b
        rfl

/-- **(Lemma 15.16) for the full probe at the padded ordinary passage** (Lemma 13.3 at the padded ordinary passage),
in the coordinates of words: an
actual self-adjoint idempotent `J` of a word passes an actual passage `r` of the probe letter when `J` fixes a
nonzero transparent state `y`, given: a state `u` of the pads, passed by the cut as through the unit, with an
evaluation satisfying the snake of `M`, at an idempotent position; the unit of the cut read by the opened seed of a
nonzero vector `w`, carried by `χ` and `χ'` to the unit `η_X` of the probe, which `r` flips; and an actual state of
`X ⊗ X` read by the right presentations as a cup with a matrix `W` of orthogonal rows of one nonzero squared norm. -/
theorem wordPadding_projectionRule
    {act : ActualClass (dagger read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
    (hfin : ActualFiniteRays act) {A : Words read}
    (r : Passage (dagger read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) (.letter x) A)
    (hr : r.map ∈ act.actual) {J : A ⟶ A} (hJ : J ∈ act.actual) (idem : J ≫ J = J)
    (adj : (dagger read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint J = J)
    (y : 𝟙_ (Words read) ⟶ A) (transparent : r.Transparent y) (fix : y ≫ J = y) (hy : y ≠ 0)
    (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ read m ⊗ read h)
    (hu : (ρ_ D).inv ≫ (D ◁ u) ≫ (α_ D (read m) (read h)).inv ≫ (χ ▷ read h) ≫
        (α_ (read m) (read x) (read h)).hom ≫ (read m ◁ BimCat.adj χ') =
      (λ_ D).inv ≫ (u ▷ D) ≫ (α_ (read m) (read h) D).hom)
    (ev : read h ⊗ read m ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)))
    (hsn : (λ_ (read m)).inv ≫ (u ▷ read m) ≫ (α_ (read m) (read h) (read m)).hom ≫ (read m ◁ ev) ≫
      (ρ_ (read m)).hom = 𝟙 (read m))
    (hz : z ≫ z = z) {w : Matrix Y Unit ℂ} (hw : (carrierData R P hV hp pP).PassesLiterally w) (hw0 : w ≠ 0)
    (ηD : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D) (ηX : 𝟙_ (Words read) ⟶ .letter x)
    (hD : ηD ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP))
    (hunitL : (ρ_ (read m)).hom ≫ (λ_ (read m)).inv ≫ (ηD ▷ read m) ≫ χ = read m ◁ ηX.hom)
    (hunitR : (λ_ (read h)).hom ≫ (ρ_ (read h)).inv ≫ (read h ◁ ηD) ≫ χ' = ηX.hom ▷ read h)
    (unitFlip : (λ_ A).inv ≫ (ηX ▷ A) ≫ r.map = (ρ_ A).inv ≫ (A ◁ ηX))
    (coev : 𝟙_ (Words read) ⟶ .letter x ⊗ .letter x) (hcoev : coev ∈ act.actual) (W : Matrix Y Y ℂ) {s : ℂ}
    (hW : W * Wᴴ = s • 1) (hs : s ≠ 0)
    (cup : Coord.mat ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.padMap
        (PaddingData.openBy (A := A) coev) ≫
        ((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.presR (A ⊗ .letter x)).hom ≫
        (((wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.presR A).hom ▷
          (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.Xo)) =
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.cupCol W) :
    (.letter x ◁ J) ≫ r.map = r.map ≫ (J ▷ .letter x) :=
  (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc).toPaddingData.projectionRule_of_readings
    hfin r hr hJ idem adj y transparent fix _
    (wordPadding_padMap_ne_zero R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc u ev hsn y hy)
    (wordPadding_flipUnit_of_pass R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc u hu hz)
    ηX unitFlip (fun q => w q ())
    (by
      intro h0
      apply hw0
      ext q t
      have e := congrFun h0 q
      cases t
      exact e)
    (wordPadding_unitL R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc hw ηD ηX hD hunitL A)
    (wordPadding_unitR R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc hw ηD ηX hD hunitR A)
    coev hcoev W hW hs cup

end WordUnit

end SymPlGH.Evaluation.Odd.Fine
