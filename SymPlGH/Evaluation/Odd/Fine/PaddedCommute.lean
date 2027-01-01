module

public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation
public import SymPlGH.Evaluation.Odd.Chains.BimBlockTensor
public import SymPlGH.Evaluation.Odd.Detectors.PaddedHost

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left and the right padded presentations of a probe commute (Lemma 15.16)

Lemma 15.16 and its padding (on a tensor product the left changes are applied from left to right and the right
changes from right to left, so the presentations iterate on `Pⁿ`): the left presentation of the first
letter and the right presentation of the last letter of `X W X` act on different ends of `M (X W X) H`.

* `padLeftMap_padRightMap`: the left padding change of `W X` and the right padding change of `X W` commute across
  `M (X (W X)) H`, in any monoidal dagger category;
* `presentCut_eq`, `presentCutRight_eq`: the free presentations of the cut `D ↪ F(P)` are the compressions
  `(û_D ⊗ 1)* E` and `(1 ⊗ û_D)* E` of the balanced coordinates by the unit vectors `û_D = ιᴴ û` of the cut;
* `BimCat.assoc_inv_Q`: the inverse associator against the balanced coordinates of the two bracketings;
* `presentCut_presentCutRight`: **the left and the right free presentations of the cut commute** on `D (W D)`;
* `padPresent_comm`, `wordPadding_presCommute`: **the left and the right padded presentations of a probe commute**
  (`PresCommute`), the input of the powers of the padding (`vacuumReads_power_two_of_mulVec`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker

universe u v

section PadMaps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {D M H X : C}

/-- **The left padding change of `W X` and the right padding change of `X W` commute** across `M (X (W X)) H`: the
first acts on `M X`, the second on `X H`. -/
theorem padLeftMap_padRightMap (χ : D ⊗ M ⟶ M ⊗ X) (χ' : H ⊗ D ⟶ X ⊗ H) (W : C) :
    ((M ◁ (α_ X W X).inv) ▷ H) ≫ padRightMap d χ' M (X ⊗ W) ≫ (padLeftMap d χ W H ▷ D) =
      padLeftMap d χ (W ⊗ X) H ≫ (D ◁ padRightMap d χ' M W) ≫ (α_ D ((M ⊗ W) ⊗ H) D).inv := by
  unfold padLeftMap padRightMap
  calc _ = 𝟙 _ ⊗≫ (((M ⊗ X) ◁ (W ◁ d.adjoint χ')) ≫ (d.adjoint χ ▷ (W ⊗ (H ⊗ D)))) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((d.adjoint χ ▷ (W ⊗ (X ⊗ H))) ≫ ((D ⊗ M) ◁ (W ◁ d.adjoint χ'))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by monoidal

end PadMaps

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The inverse associator against the balanced coordinates of the two bracketings**:
`((E ⊗ 1) E) α⁻¹ = σ⁻¹ ((1 ⊗ E) E)`. -/
theorem assoc_inv_Q (X Y Z : BimCat F) :
    ((Eb X Y ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) * Eb (X ⊗ Y) Z) * mat (α_ X Y Z).inv =
      OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc X.bim.ι Y.bim.ι Z.bim.ι).symm *
        (((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Eb Y Z) * Eb X (Y ⊗ Z)) := by
  have h := congrArg conjTranspose (mat_assoc_Q X Y Z)
  rw [Q_left_tree, Q_right_tree] at h
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, OrderedCoordinateMatrix.ofEquiv_adj] at h
  exact h

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

section Raw

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)

/-- **The unit vectors of the cut**: `û_D = ιᴴ û`. -/
abbrev cutUnitTensor : Matrix D.bim.ι Y ℂ := (BimCat.mat ι)ᴴ * unitTensor R hV hp P pP

/-- The left free presentation of the cut, with the coordinates of the balanced product as its columns. -/
abbrev presentCutB (W : BimCat (cornerRefFrobenius hV)) : Matrix (Y × W.bim.ι) (D ⊗ W).bim.ι ℂ :=
  presentCut R hV hp P W pP ι

/-- The right free presentation of the cut, with the coordinates of the balanced product as its columns. -/
abbrev presentCutRightB (W : BimCat (cornerRefFrobenius hV)) : Matrix (W.bim.ι × Y) (W ⊗ D).bim.ι ℂ :=
  presentCutRight R hV hp P W pP ι

/-- **The left free presentation of the cut is the compression of the balanced coordinates** by the unit vectors of
the cut: `(û_D ⊗ 1)* E`. -/
theorem presentCut_eq (W : BimCat (cornerRefFrobenius hV)) :
    presentCutB R hV hp P pP ι W =
      (cutUnitTensor R hV hp P pP ι ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ * BimCat.Eb D W := by
  have hB : (FO R hV hp P pP).bim.balancing W.bim (cornerRefFrobenius hV).toSeparability *
      (BimCat.mat ι ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) =
      (BimCat.mat ι ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) *
        D.bim.balancing W.bim (cornerRefFrobenius hV).toSeparability :=
    RefBimodule.balancing_tensor_comm _ ι (𝟙 W)
  rw [show BimCat.Eb D W = (BimCat.bc D W).E from rfl]
  unfold presentCutB presentCut presentLeft presentMap BimCat.tmat
  calc _ = (unitTensor R hV hp P pP ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ *
        (((FO R hV hp P pP).bim.balancing W.bim (cornerRefFrobenius hV).toSeparability *
          ((BimCat.bc (FO R hV hp P pP) W).E * (BimCat.bc (FO R hV hp P pP) W).Eᴴ)) *
          (BimCat.mat ι ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))) * (BimCat.bc D W).E := by
        simp only [Matrix.mul_assoc]
    _ = (unitTensor R hV hp P pP ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ *
        (BimCat.mat ι ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) *
          (D.bim.balancing W.bim (cornerRefFrobenius hV).toSeparability * (BimCat.bc D W).E) := by
        rw [(BimCat.bc (FO R hV hp P pP) W).range, RefBimodule.balancing_idem, hB]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [(BimCat.bc D W).balancing_E, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
          ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        rfl

/-- **The right free presentation of the cut is the compression of the balanced coordinates** by the unit vectors of
the cut: `(1 ⊗ û_D)* E`. -/
theorem presentCutRight_eq (W : BimCat (cornerRefFrobenius hV)) :
    presentCutRightB R hV hp P pP ι W =
      ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ cutUnitTensor R hV hp P pP ι)ᴴ * BimCat.Eb W D := by
  have hB : W.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
      ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat ι) =
      ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat ι) *
        W.bim.balancing D.bim (cornerRefFrobenius hV).toSeparability :=
    RefBimodule.balancing_tensor_comm _ (𝟙 W) ι
  rw [show BimCat.Eb W D = (BimCat.bc W D).E from rfl]
  unfold presentCutRightB presentCutRight presentRight presentMapR BimCat.tmat
  calc _ = ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
        ((W.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
          ((BimCat.bc W (FO R hV hp P pP)).E * (BimCat.bc W (FO R hV hp P pP)).Eᴴ)) *
          ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat ι)) * (BimCat.bc W D).E := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
        ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ BimCat.mat ι) *
          (W.bim.balancing D.bim (cornerRefFrobenius hV).toSeparability * (BimCat.bc W D).E) := by
        rw [(BimCat.bc W (FO R hV hp P pP)).range, RefBimodule.balancing_idem, hB]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [(BimCat.bc W D).balancing_E, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
          ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        rfl

/-- **The left and the right free presentations of the cut commute** on `D (W D)`: presenting the left `D` and then
the right `D`, or the right `D` and then the left `D`, gives the same coordinates of `(Y × W) × Y`. -/
theorem presentCut_presentCutRight (W : BimCat (cornerRefFrobenius hV)) :
    (presentCutB R hV hp P pP ι W ⊗ₖ (1 : Matrix Y Y ℂ)) * presentCutRightB R hV hp P pP ι (D ⊗ W) *
        BimCat.mat (α_ D W D).inv =
      Coord.permMatrix (Equiv.prodAssoc Y W.bim.ι Y).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ presentCutRightB R hV hp P pP ι W) * presentCutB R hV hp P pP ι (W ⊗ D) := by
  rw [presentCut_eq, presentCut_eq, presentCutRight_eq, presentCutRight_eq]
  set c := cutUnitTensor R hV hp P pP ι
  have hL : (((c ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ))ᴴ * BimCat.Eb D W) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (((1 : Matrix (D ⊗ W).bim.ι (D ⊗ W).bim.ι ℂ) ⊗ₖ c)ᴴ * BimCat.Eb (D ⊗ W) D) =
      ((cᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) ⊗ₖ cᴴ) *
        ((BimCat.Eb D W ⊗ₖ (1 : Matrix D.bim.ι D.bim.ι ℂ)) * BimCat.Eb (D ⊗ W) D) := by
    have hk : ((cᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) * BimCat.Eb D W) ⊗ₖ cᴴ =
        ((cᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) ⊗ₖ cᴴ) * (BimCat.Eb D W ⊗ₖ (1 : Matrix D.bim.ι D.bim.ι ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one]
    calc _ = ((((cᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) * BimCat.Eb D W) *
          (1 : Matrix (D ⊗ W).bim.ι (D ⊗ W).bim.ι ℂ)) ⊗ₖ
          ((1 : Matrix Y Y ℂ) * cᴴ)) * BimCat.Eb (D ⊗ W) D := by
          rw [mul_kronecker_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.mul_one, Matrix.one_mul, hk, Matrix.mul_assoc]
  have hR : ((1 : Matrix Y Y ℂ) ⊗ₖ (((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ c)ᴴ * BimCat.Eb W D)) *
      ((c ⊗ₖ (1 : Matrix (W ⊗ D).bim.ι (W ⊗ D).bim.ι ℂ))ᴴ * BimCat.Eb D (W ⊗ D)) =
      (cᴴ ⊗ₖ ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ cᴴ)) *
        (((1 : Matrix D.bim.ι D.bim.ι ℂ) ⊗ₖ BimCat.Eb W D) * BimCat.Eb D (W ⊗ D)) := by
    have hk : cᴴ ⊗ₖ (((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ cᴴ) * BimCat.Eb W D) =
        (cᴴ ⊗ₖ ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ cᴴ)) * ((1 : Matrix D.bim.ι D.bim.ι ℂ) ⊗ₖ BimCat.Eb W D) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one]
    calc _ = (((1 : Matrix Y Y ℂ) * cᴴ) ⊗ₖ ((((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ cᴴ) * BimCat.Eb W D) *
          (1 : Matrix (W ⊗ D).bim.ι (W ⊗ D).bim.ι ℂ))) *
          BimCat.Eb D (W ⊗ D) := by
          rw [mul_kronecker_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.one_mul, Matrix.mul_one, hk, Matrix.mul_assoc]
  have hP : ((cᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) ⊗ₖ cᴴ) *
      OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc D.bim.ι W.bim.ι D.bim.ι).symm =
      Coord.permMatrix (Equiv.prodAssoc Y W.bim.ι Y).symm * (cᴴ ⊗ₖ ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ cᴴ)) := by
    rw [OrderedCoordinateMatrix.mul_ofEquiv, Coord.permMatrix_mul]
    ext ⟨⟨a, b⟩, e⟩ ⟨x, ⟨y, z⟩⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, id]
    ring
  have hQ := BimCat.assoc_inv_Q D W D
  calc _ = ((cᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) ⊗ₖ cᴴ) *
        (((BimCat.Eb D W ⊗ₖ (1 : Matrix D.bim.ι D.bim.ι ℂ)) * BimCat.Eb (D ⊗ W) D) *
          BimCat.mat (α_ D W D).inv) := by
        rw [hL, Matrix.mul_assoc]
    _ = ((cᴴ ⊗ₖ (1 : Matrix W.bim.ι W.bim.ι ℂ)) ⊗ₖ cᴴ) *
        (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc D.bim.ι W.bim.ι D.bim.ι).symm *
          (((1 : Matrix D.bim.ι D.bim.ι ℂ) ⊗ₖ BimCat.Eb W D) * BimCat.Eb D (W ⊗ D))) := by
        rw [hQ]
    _ = Coord.permMatrix (Equiv.prodAssoc Y W.bim.ι Y).symm *
        ((cᴴ ⊗ₖ ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ cᴴ)) *
          (((1 : Matrix D.bim.ι D.bim.ι ℂ) ⊗ₖ BimCat.Eb W D) * BimCat.Eb D (W ⊗ D))) := by
        rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc]
    _ = _ := by
        rw [← hR, Matrix.mul_assoc]

end Raw

section Chase

variable {α β γ δ ε ζ η θ κ μ ν ξ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ] [Fintype η] [Fintype θ] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype ξ] [DecidableEq γ] [DecidableEq δ] [DecidableEq ν] [DecidableEq ξ]

/-- **The diagram chase of the two padded presentations**: from the naturality of the two presentations of the cut,
the exchange of the two padding changes and the commutation of the two presentations of the cut. -/
theorem padPresent_chase {pcV : Matrix (α × β) γ ℂ} {mL : Matrix γ δ ℂ} {pcrV'' : Matrix (δ × α) ε ℂ}
    {mRX : Matrix ε ζ ℂ} {T : Matrix ζ η ℂ} {pcrDV : Matrix (γ × α) θ ℂ} {tL : Matrix θ ε ℂ} {A : Matrix θ κ ℂ}
    {tR : Matrix κ μ ℂ} {mLX : Matrix μ η ℂ} {perm : Matrix ((α × β) × α) (α × (β × α)) ℂ}
    {pcrV : Matrix (β × α) ν ℂ} {pcVD : Matrix (α × ν) κ ℂ} {mR : Matrix ν ξ ℂ} {pcV' : Matrix (α × ξ) μ ℂ}
    (n1 : pcrDV * tL = (mL ⊗ₖ (1 : Matrix α α ℂ)) * pcrV'') (e1 : tL * mRX * T = A * tR * mLX)
    (c2 : (pcV ⊗ₖ (1 : Matrix α α ℂ)) * pcrDV * A = perm * ((1 : Matrix α α ℂ) ⊗ₖ pcrV) * pcVD)
    (n2 : pcVD * tR = ((1 : Matrix α α ℂ) ⊗ₖ mR) * pcV') :
    ((pcV * mL) ⊗ₖ (1 : Matrix α α ℂ)) * (pcrV'' * mRX) * T =
      perm * ((1 : Matrix α α ℂ) ⊗ₖ (pcrV * mR)) * (pcV' * mLX) := by
  have k1 : (pcV * mL) ⊗ₖ (1 : Matrix α α ℂ) = (pcV ⊗ₖ (1 : Matrix α α ℂ)) * (mL ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have k2 : (1 : Matrix α α ℂ) ⊗ₖ (pcrV * mR) = ((1 : Matrix α α ℂ) ⊗ₖ pcrV) * ((1 : Matrix α α ℂ) ⊗ₖ mR) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  calc ((pcV * mL) ⊗ₖ (1 : Matrix α α ℂ)) * (pcrV'' * mRX) * T
      = (pcV ⊗ₖ (1 : Matrix α α ℂ)) * ((mL ⊗ₖ (1 : Matrix α α ℂ)) * pcrV'') * (mRX * T) := by
        rw [k1]; simp only [Matrix.mul_assoc]
    _ = (pcV ⊗ₖ (1 : Matrix α α ℂ)) * (pcrDV * tL) * (mRX * T) := by rw [n1]
    _ = (pcV ⊗ₖ (1 : Matrix α α ℂ)) * pcrDV * (tL * mRX * T) := by simp only [Matrix.mul_assoc]
    _ = (pcV ⊗ₖ (1 : Matrix α α ℂ)) * pcrDV * (A * tR * mLX) := by rw [e1]
    _ = (pcV ⊗ₖ (1 : Matrix α α ℂ)) * pcrDV * A * (tR * mLX) := by simp only [Matrix.mul_assoc]
    _ = perm * ((1 : Matrix α α ℂ) ⊗ₖ pcrV) * pcVD * (tR * mLX) := by rw [c2]
    _ = perm * ((1 : Matrix α α ℂ) ⊗ₖ pcrV) * (pcVD * tR) * mLX := by simp only [Matrix.mul_assoc]
    _ = perm * ((1 : Matrix α α ℂ) ⊗ₖ pcrV) * (((1 : Matrix α α ℂ) ⊗ₖ mR) * pcV') * mLX := by rw [n2]
    _ = perm * ((1 : Matrix α α ℂ) ⊗ₖ (pcrV * mR)) * (pcV' * mLX) := by
        rw [k2]; simp only [Matrix.mul_assoc]

end Chase

section Commute

variable {D M H X : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  (χ : D ⊗ M ⟶ M ⊗ X) (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : H ⊗ D ⟶ X ⊗ H)
  (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
  (pF : UnitCommutes z (FO R hV hp P pP)) (hM : unitLeft z M = 𝟙 M)

/-- **The padding changes of `X W` on the right and of `W` on the left against those of `W X` on the left and of
`W` on the right**, as matrices. -/
theorem padChange_comm (W : BimCat (cornerRefFrobenius hV)) :
    BimCat.mat (padLeftMap BimCat.bimMonoidalDagger χ W H ▷ D) *
        BimCat.mat (padRightMap BimCat.bimMonoidalDagger χ' M (X ⊗ W)) * BimCat.mat ((M ◁ (α_ X W X).inv) ▷ H) =
      BimCat.mat (α_ D ((M ⊗ W) ⊗ H) D).inv * BimCat.mat (D ◁ padRightMap BimCat.bimMonoidalDagger χ' M W) *
        BimCat.mat (padLeftMap BimCat.bimMonoidalDagger χ (W ⊗ X) H) := by
  have h := congrArg BimCat.mat (padLeftMap_padRightMap BimCat.bimMonoidalDagger χ χ' W)
  simp only [BimCat.mat_comp] at h
  exact h

include hχ iso range pF hM in
/-- **The left and the right padded presentations of a probe commute** on `M (X (W X)) H`: presenting the first `X`
on the left and then the last `X` on the right, or the other way, gives the same coordinates. -/
theorem padPresent_comm (W : BimCat (cornerRefFrobenius hV)) :
    padPresentR R hV hp P pP ι χ' M (X ⊗ W) * BimCat.mat ((M ◁ (α_ X W X).inv) ▷ H) *
        (padPresentL R hV hp P pP ι χ (W ⊗ X) H)ᴴ =
      ((padPresentL R hV hp P pP ι χ W H)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        Coord.permMatrix (Equiv.prodAssoc Y ((M ⊗ W) ⊗ H).bim.ι Y).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ padPresentR R hV hp P pP ι χ' M W) := by
  obtain ⟨u1, -⟩ := padPresentL_unitary R hV hp P pP ι χ hχ iso range pF hM (W ⊗ X) H
  obtain ⟨-, v2⟩ := padPresentL_unitary R hV hp P pP ι χ hχ iso range pF hM W H
  have key : (padPresentL R hV hp P pP ι χ W H ⊗ₖ (1 : Matrix Y Y ℂ)) * padPresentR R hV hp P pP ι χ' M (X ⊗ W) *
      BimCat.mat ((M ◁ (α_ X W X).inv) ▷ H) =
      Coord.permMatrix (Equiv.prodAssoc Y ((M ⊗ W) ⊗ H).bim.ι Y).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ padPresentR R hV hp P pP ι χ' M W) * padPresentL R hV hp P pP ι χ (W ⊗ X) H :=
    padPresent_chase
      (presentCutRight_natural R hV hp P ((M ⊗ (X ⊗ W)) ⊗ H) pP ι (padLeftMap BimCat.bimMonoidalDagger χ W H))
      (padChange_comm R hV χ χ' W) (presentCut_presentCutRight R hV hp P pP ι ((M ⊗ W) ⊗ H))
      (presentCut_natural R hV hp P ((M ⊗ (W ⊗ X)) ⊗ H) pP ι (padRightMap BimCat.bimMonoidalDagger χ' M W))
  have v3 : ((padPresentL R hV hp P pP ι χ W H)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (padPresentL R hV hp P pP ι χ W H ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
    rw [← mul_kronecker_mul, v2, Matrix.mul_one, one_kronecker_one]
  calc padPresentR R hV hp P pP ι χ' M (X ⊗ W) * BimCat.mat ((M ◁ (α_ X W X).inv) ▷ H) *
        (padPresentL R hV hp P pP ι χ (W ⊗ X) H)ᴴ
      = ((padPresentL R hV hp P pP ι χ W H)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((padPresentL R hV hp P pP ι χ W H ⊗ₖ (1 : Matrix Y Y ℂ)) *
            padPresentR R hV hp P pP ι χ' M (X ⊗ W) * BimCat.mat ((M ◁ (α_ X W X).inv) ▷ H)) *
          (padPresentL R hV hp P pP ι χ (W ⊗ X) H)ᴴ := by
        simp only [← Matrix.mul_assoc]
        rw [v3, Matrix.one_mul]
    _ = _ := by
        rw [key]
        simp only [Matrix.mul_assoc]
        rw [u1, Matrix.mul_one]

end Commute

section WordPadding

open ReadWords Detectors

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x : L}

/-- **The left and the right padded presentations of a probe letter commute** (`PresCommute`; the padding of
Lemma 15.16: the presentations iterate on `Pⁿ`). -/
theorem wordPadding_presCommute (χ : D ⊗ read m ⟶ read m ⊗ read x)
    (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : read h ⊗ D ⟶ read x ⊗ read h)
    (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
    (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
    (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g) :
    PaddingPresentations.PresCommute (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc) := fun Z => by
  ext1
  exact padPresent_comm R hV hp P pP ι χ hχ χ' iso range pF hM (SymPlGH.Decision.Spaces.Words.real read Z)

end WordPadding

end SymPlGH.Evaluation.Odd.Fine
