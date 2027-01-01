module

public import SymPlGH.Evaluation.Odd.Fine.OpenedLetter

/-!
# Endomorphisms of an opened letter at a component and the exposed sandwich (Section 15)

See Section 15. A matrix `Θ` on the opening
`K ⊗ Y` commuting with the left actions `T ⊗ 1` of the reference and with its right actions
`openedRight T` compresses to an endomorphism of the letter in the balanced word category over the
corner, with flat reading `Wᴴ Θ W` (`OpenedLetterData.compressEnd`). If moreover the opened product
satisfies `N (Θ ⊗ 1) N^* = c • I`, the algebra on the letter satisfies
`m^* ≫ (Θ' ▷ A) ≫ m = c • 𝟙` (`compressEnd_exposed`): the projection `p ⊗ 1` of the component
commutes with `Θ`, and `N (P ⊗ P) = P N`. The flat reading is linear (`bflat_smul`, `bflat_add`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

section Flat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F}

/-- The flat matrix is homogeneous. -/
theorem bflat_smul {X Y : BalObj A} (c : ℂ) (f : X ⟶ Y) : bflat (c • f) = c • bflat f := by
  change bQ Y * (c • mat (hom f)) * (bQ X)ᴴ = c • (bQ Y * mat (hom f) * (bQ X)ᴴ)
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The flat matrix is additive. -/
theorem bflat_add {X Y : BalObj A} (f g : X ⟶ Y) : bflat (f + g) = bflat f + bflat g := by
  change bQ Y * (mat (hom f) + mat (hom g)) * (bQ X)ᴴ = _
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

/-- The flat matrix of zero is zero. -/
theorem bflat_zero {X Y : BalObj A} : bflat (0 : X ⟶ Y) = 0 := by
  change bQ Y * 0 * (bQ X)ᴴ = 0
  rw [Matrix.mul_zero, Matrix.zero_mul]

/-- The flat reading as an additive map. -/
def bflatHom (X Y : BalObj A) : (X ⟶ Y) →+ Matrix (balIx A Y.word) (balIx A X.word) ℂ where
  toFun := bflat
  map_zero' := bflat_zero
  map_add' := bflat_add

/-- The flattening `bflat` is additive over finite sums of morphisms. -/
theorem bflat_sum {X Y : BalObj A} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    bflat (∑ i ∈ s, f i) = ∑ i ∈ s, bflat (f i) :=
  map_sum (bflatHom X Y) f s

end Flat

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  {L : Type} (Dl : L → OpenedLetterData laws std hV hp) (a : L)

/-- **A matrix on the opening commuting with both actions of the reference.** -/
structure OpenedLetterData.Commutes (Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ) : Prop where
  left : ∀ T ∈ regularAlg m laws, Θ * (T ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) =
    (T ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) * Θ
  right : ∀ T, Θ * openedRight m η (Dl a).c T = openedRight m η (Dl a).c T * Θ

variable {Dl a}

/-- If `Θ` commutes with the opened letter actions, its compression by `W` commutes with the left
    action of every element `T` of the regular algebra. -/
theorem OpenedLetterData.Commutes.flat_left {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    (Dl a).Wᴴ * Θ * (Dl a).W * ((Vᴴ * T * V) ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) =
      ((Vᴴ * T * V) ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) * ((Dl a).Wᴴ * Θ * (Dl a).W) := by
  rw [Matrix.mul_assoc, (Dl a).W_left hT, ← Matrix.mul_assoc, Matrix.mul_assoc _ Θ, h.left _ hT,
    ← Matrix.mul_assoc, ← (Dl a).left_Wadj hT]
  simp only [Matrix.mul_assoc]

/-- If `Θ` commutes with the opened letter actions, its compression by `W` commutes with the right
    action `rightW T`. -/
theorem OpenedLetterData.Commutes.flat_right {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) (T : Matrix X X ℂ) :
    (Dl a).Wᴴ * Θ * (Dl a).W * (Dl a).rightW T = (Dl a).rightW T * ((Dl a).Wᴴ * Θ * (Dl a).W) := by
  rw [Matrix.mul_assoc, (Dl a).W_right, ← Matrix.mul_assoc, Matrix.mul_assoc _ Θ, h.right,
    ← Matrix.mul_assoc, ← (Dl a).right_Wadj]
  simp only [Matrix.mul_assoc]

/-- A matrix commuting with the letter actions compresses to the flat matrix of an endomorphism of
    the letter. -/
theorem OpenedLetterData.Commutes.flat {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) :
    ∃ f : letterObj (openedLetters Dl) a ⟶ letterObj (openedLetters Dl) a,
      bflat f = (Dl a).Wᴴ * Θ * (Dl a).W := by
  refine (exists_bflat_iff (X := letterObj (openedLetters Dl) a)
    (Y := letterObj (openedLetters Dl) a) _).mpr ⟨?_, fun x => ?_, fun y => ?_⟩
  · simp only [letterObj, bP_letter, Matrix.mul_one]
    exact Matrix.one_mul _
  · change _ * (Dl a).letter.bim.left x = (Dl a).letter.bim.left x * _
    rw [OpenedLetterData.letter_left]
    exact h.flat_left (Supported.pre x).2
  · change _ * (Dl a).letter.bim.right y = (Dl a).letter.bim.right y * _
    rw [OpenedLetterData.letter_right]
    exact h.flat_right _

/-- **The compressed endomorphism of the letter.** -/
def OpenedLetterData.compressEnd {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) :
    letterObj (openedLetters Dl) a ⟶ letterObj (openedLetters Dl) a :=
  h.flat.choose

/-- The flat matrix of the compressed endomorphism is the compression of the matrix. -/
theorem OpenedLetterData.bflat_compressEnd {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) :
    bflat (OpenedLetterData.compressEnd h) = (Dl a).Wᴴ * Θ * (Dl a).W :=
  h.flat.choose_spec

/-- The projection of the component passes a matrix commuting with the left actions. -/
theorem OpenedLetterData.Commutes.proj {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) :
    Θ * ((Dl a).W * (Dl a).Wᴴ) = (Dl a).W * (Dl a).Wᴴ * Θ := by
  rw [OpenedLetterData.W_proj]
  exact h.left _ hp

/-- Compression by `W` preserves self-adjointness. -/
theorem compress_adj_flat {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ} (hadj : Θᴴ = Θ) :
    ((Dl a).Wᴴ * Θ * (Dl a).W)ᴴ = (Dl a).Wᴴ * Θ * (Dl a).W := by
  rw [conjTranspose_mul, conjTranspose_mul, hadj, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- A self-adjoint matrix compresses to a self-adjoint endomorphism. -/
theorem compressEnd_adjoint {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) (hadj : Θᴴ = Θ) :
    (BalObj.monoidalDagger (openedLetters Dl)).adjoint (OpenedLetterData.compressEnd h) =
      OpenedLetterData.compressEnd h := by
  apply bflat_injective
  rw [bflat_adjoint, OpenedLetterData.bflat_compressEnd]
  exact compress_adj_flat hadj

/-- When `Θ` commutes with the opened letter actions, compression by `W` is multiplicative on the
    product `Θ' * Θ`. -/
theorem compress_mul_flat {Θ Θ' : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) :
    (Dl a).Wᴴ * Θ' * (Dl a).W * ((Dl a).Wᴴ * Θ * (Dl a).W) = (Dl a).Wᴴ * (Θ' * Θ) * (Dl a).W := by
  have iso := (Dl a).W_iso
  calc (Dl a).Wᴴ * Θ' * (Dl a).W * ((Dl a).Wᴴ * Θ * (Dl a).W)
      = (Dl a).Wᴴ * Θ' * (Θ * ((Dl a).W * (Dl a).Wᴴ)) * (Dl a).W := by
        rw [h.proj]; simp only [Matrix.mul_assoc]
    _ = (Dl a).Wᴴ * (Θ' * Θ) * (Dl a).W := by
        rw [Matrix.mul_assoc _ (Θ * _), Matrix.mul_assoc Θ, Matrix.mul_assoc (Dl a).W, iso,
          Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- **Composition of compressed endomorphisms is the compression of the product.** -/
theorem compressEnd_comp {Θ Θ' Θ'' : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) (h' : OpenedLetterData.Commutes Dl a Θ')
    (h'' : OpenedLetterData.Commutes Dl a Θ'') (e : Θ' * Θ = Θ'') :
    OpenedLetterData.compressEnd h ≫ OpenedLetterData.compressEnd h' =
      OpenedLetterData.compressEnd h'' := by
  apply bflat_injective
  rw [bflat_comp, OpenedLetterData.bflat_compressEnd, OpenedLetterData.bflat_compressEnd,
    OpenedLetterData.bflat_compressEnd, ← e]
  exact compress_mul_flat h

/-- Compressed endomorphisms of matrices with zero product compose to zero. -/
theorem compressEnd_comp_zero {Θ Θ' : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) (h' : OpenedLetterData.Commutes Dl a Θ')
    (e : Θ' * Θ = 0) :
    OpenedLetterData.compressEnd h ≫ OpenedLetterData.compressEnd h' = 0 := by
  apply bflat_injective
  rw [bflat_comp, OpenedLetterData.bflat_compressEnd, OpenedLetterData.bflat_compressEnd,
    bflat_zero]
  have z := compress_mul_flat (Θ' := Θ') h
  rw [e, Matrix.mul_zero, Matrix.zero_mul] at z
  exact z

/-- Compression by `W` sends a family of matrices summing to the identity to a family summing to
    the identity. -/
theorem compress_sum_flat {ι : Type} [Fintype ι] (Θ : ι → Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)
    (hsum : ∑ i, Θ i = 1) :
    ∑ i, (Dl a).Wᴴ * Θ i * (Dl a).W = 1 := by
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one, (Dl a).W_iso]

/-- **Compressed endomorphisms of matrices summing to the identity sum to the identity.** -/
theorem compressEnd_sum {ι : Type} [Fintype ι] (Θ : ι → Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)
    (h : ∀ i, OpenedLetterData.Commutes Dl a (Θ i)) (hsum : ∑ i, Θ i = 1) :
    ∑ i, OpenedLetterData.compressEnd (h i) = 𝟙 (letterObj (openedLetters Dl) a) := by
  apply bflat_injective
  rw [bflat_sum, bflat_id]
  simp only [OpenedLetterData.bflat_compressEnd]
  exact compress_sum_flat Θ hsum

/-- If `mF K mFᴴ = c I` and `P` fixes `mFᴴ`, then `mF (K P) mFᴴ = c I`. -/
theorem exposed_step {A B : Type} [Fintype A] [Fintype B] (mF : Matrix A B ℂ) (K P : Matrix B B ℂ)
    (I₁ : Matrix A A ℂ) (c : ℂ) (hb : P * mFᴴ = mFᴴ) (hpl : mF * K * mFᴴ = c • I₁) :
    mF * (K * P) * mFᴴ = c • I₁ := by
  rw [Matrix.mul_assoc mF, Matrix.mul_assoc K, hb, ← Matrix.mul_assoc, hpl]

/-- The exposed sandwich on the component, in matrices. -/
theorem compressEnd_exposed_flat {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) (c : ℂ)
    (hN : (Dl a).N * (Θ ⊗ₖ (1 : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)) * (Dl a).Nᴴ = c • 1) :
    (Dl a).mF * (((Dl a).Wᴴ * Θ * (Dl a).W) ⊗ₖ (1 : Matrix (Fin r × (Dl a).Y) (Fin r × (Dl a).Y) ℂ))
      * ((Dl a).mF)ᴴ = c • (1 : Matrix (Fin r × (Dl a).Y) (Fin r × (Dl a).Y) ℂ) := by
  have iso := (Dl a).W_iso
  have pp := mul_proj_kron_proj iso (Dl a).proj_left (Dl a).proj_right
  have ppa : (((Dl a).W * (Dl a).Wᴴ) ⊗ₖ ((Dl a).W * (Dl a).Wᴴ)) * (Dl a).Nᴴ =
      (Dl a).Nᴴ * ((Dl a).W * (Dl a).Wᴴ) := by
    have e := congrArg conjTranspose pp
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
      Matrix.mul_assoc] using e
  have mid : ((Dl a).W ⊗ₖ (Dl a).W) *
      ((((Dl a).Wᴴ * Θ * (Dl a).W) ⊗ₖ (1 : Matrix (Fin r × (Dl a).Y) (Fin r × (Dl a).Y) ℂ)) *
        ((Dl a).W ⊗ₖ (Dl a).W)ᴴ) =
      (Θ ⊗ₖ (1 : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)) *
        (((Dl a).W * (Dl a).Wᴴ) ⊗ₖ ((Dl a).W * (Dl a).Wᴴ)) := by
    have r1 : (Θ ⊗ₖ (1 : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)) *
        (((Dl a).W * (Dl a).Wᴴ) ⊗ₖ ((Dl a).W * (Dl a).Wᴴ)) =
        (Θ * ((Dl a).W * (Dl a).Wᴴ)) ⊗ₖ ((Dl a).W * (Dl a).Wᴴ) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    have r2 : (Dl a).W * ((Dl a).Wᴴ * Θ * (Dl a).W * (Dl a).Wᴴ) = Θ * ((Dl a).W * (Dl a).Wᴴ) := by
      calc (Dl a).W * ((Dl a).Wᴴ * Θ * (Dl a).W * (Dl a).Wᴴ)
          = (Dl a).W * (Dl a).Wᴴ * (Θ * ((Dl a).W * (Dl a).Wᴴ)) := by simp only [Matrix.mul_assoc]
        _ = Θ * ((Dl a).W * (Dl a).Wᴴ) := by
          rw [h.proj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul_W iso]
    rw [r1, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, r2]
  have ppaW : (((Dl a).W * (Dl a).Wᴴ) ⊗ₖ ((Dl a).W * (Dl a).Wᴴ)) * ((Dl a).Nᴴ * (Dl a).W) =
      (Dl a).Nᴴ * ((Dl a).W * (Dl a).Wᴴ * (Dl a).W) := by
    rw [← Matrix.mul_assoc, ppa, Matrix.mul_assoc]
  calc (Dl a).mF * (((Dl a).Wᴴ * Θ * (Dl a).W) ⊗ₖ (1 : Matrix (Fin r × (Dl a).Y) (Fin r × (Dl a).Y) ℂ))
        * ((Dl a).mF)ᴴ
      = (Dl a).Wᴴ * ((Dl a).N * ((((Dl a).W ⊗ₖ (Dl a).W) *
          ((((Dl a).Wᴴ * Θ * (Dl a).W) ⊗ₖ (1 : Matrix (Fin r × (Dl a).Y) (Fin r × (Dl a).Y) ℂ)) *
            ((Dl a).W ⊗ₖ (Dl a).W)ᴴ)) * ((Dl a).Nᴴ * (Dl a).W))) := by
        simp only [OpenedLetterData.mF, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.mul_assoc]
    _ = (Dl a).Wᴴ * ((Dl a).N * ((Θ ⊗ₖ (1 : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)) *
          ((((Dl a).W * (Dl a).Wᴴ) ⊗ₖ ((Dl a).W * (Dl a).Wᴴ)) * ((Dl a).Nᴴ * (Dl a).W)))) := by
        rw [mid]; simp only [Matrix.mul_assoc]
    _ = (Dl a).Wᴴ * ((Dl a).N * (Θ ⊗ₖ (1 : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)) * (Dl a).Nᴴ) *
          (Dl a).W := by
        rw [ppaW, proj_mul_W iso]; simp only [Matrix.mul_assoc]
    _ = c • (1 : Matrix (Fin r × (Dl a).Y) (Fin r × (Dl a).Y) ℂ) := by
        rw [hN, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, iso]

/-- **The exposed sandwich on the component**: `N (Θ ⊗ 1) N^* = c • I` gives
`m^* ≫ (Θ' ▷ A) ≫ m = c • 𝟙` on the letter. -/
theorem compressEnd_exposed {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) (c : ℂ)
    (hN : (Dl a).N * (Θ ⊗ₖ (1 : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ)) * (Dl a).Nᴴ = c • 1) :
    (BalObj.monoidalDagger (openedLetters Dl)).adjoint (openedFlatData Dl a).mulHom ≫
        (OpenedLetterData.compressEnd h ▷ letterObj (openedLetters Dl) a) ≫
        (openedFlatData Dl a).mulHom = c • 𝟙 _ := by
  apply bflat_injective
  rw [bflat_comp, bflat_comp, bflat_adjoint, bflat_whiskerRight_letter,
    OpenedLetterData.bflat_compressEnd, FlatFrobeniusData.bflat_mulHom, bflat_smul, bflat_id]
  exact exposed_step _ _ _ _ c (openedFlatData Dl a).bP_mF_adj (compressEnd_exposed_flat h c hN)

end SymPlGH.Evaluation.Odd.Fine
