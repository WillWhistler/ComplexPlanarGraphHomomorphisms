module

public import SymPlGH.Evaluation.Odd.Fine.OpenedLetter
public import SymPlGH.Evaluation.Odd.Fine.LetterEnds
public import SymPlGH.Evaluation.Odd.Chains.BalBim
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# Fullness of a position in an opened algebra, as a bimodule identity (Lemma 15.17; the proof of Lemma 15.16)

Lemma 15.17, (d) (fullness of the `z_c`), and
Lemma 15.16.

The one-leg identity of an opened algebra `N` on its full coordinates,
`N (r(z) ⊗ 1) N^* = h^{-1} 1` (`Structure.opened_oneLeg`), passes to the corner product
`m_F = Wᴴ N (W ⊗ W)` of the component (`OpenedLetterData.mF_oneLeg`), and from the flat reading
of the balanced word category to the bimodule identity
`h • (m^* ≫ (unitRight p N ▷ N) ≫ m) = 𝟙 N` of the special dagger Frobenius algebra `N` of
bimodules (`FlatFrobeniusData.full_of_oneLeg`, `OpenedLetterData.full_of_oneLeg`): the field `full`
of the one-shore data, with the constant `h' = h`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair.BalObj
open SymPlGH.CopyPartition
open scoped Kronecker

section Flat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {a : L}

/-- **The one-leg identity of a flat algebra is the fullness of the position** in the algebra of
bimodules: if `m_F (r(z) ⊗ 1) m_F^* = h^{-1} 1`, then `h • (m^* ≫ (unitRight z ▷ N) ≫ m) = 𝟙`. -/
theorem FlatFrobeniusData.full_of_oneLeg (D : FlatFrobeniusData A a) (z : K) (hz : ∀ b, z * b = b * z)
    {h : ℂ} (hh : h ≠ 0)
    (one : D.mF * ((A a).bim.right (op z) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) * D.mFᴴ =
      h⁻¹ • 1) :
    h • (adj (BalObj.toBimFrobenius D.frobeniusAlgebra).mul ≫
        (unitRight (centralUnit (F := F) z hz) (BalObj.toBimFrobenius D.frobeniusAlgebra).obj ▷
          (BalObj.toBimFrobenius D.frobeniusAlgebra).obj) ≫
        (BalObj.toBimFrobenius D.frobeniusAlgebra).mul) =
      𝟙 (BalObj.toBimFrobenius D.frobeniusAlgebra).obj := by
  let R : D.frobeniusAlgebra.obj ⟶ D.frobeniusAlgebra.obj := unitRight (centralUnit (F := F) z hz) (A a)
  have hR : bflat R = (A a).bim.right (op z) := by
    change (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) * mat (unitRight (centralUnit (F := F) z hz) (A a)) *
      (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)ᴴ = _
    rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, mat_unitRight]
  have e : D.mF * (((A a).bim.right (op z) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
      bP A ((Word.letter a).tensor (Word.letter a))) * D.mFᴴ = h⁻¹ • 1 := by
    have hb := D.bP_mF_adj
    calc _ = D.mF * (((A a).bim.right (op z) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
          (bP A ((Word.letter a).tensor (Word.letter a)) * D.mFᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb, ← Matrix.mul_assoc]; exact one
  have key : bflat (h • ((BalObj.monoidalDagger A).adjoint D.frobeniusAlgebra.mul ≫
      (R ▷ D.frobeniusAlgebra.obj) ≫ D.frobeniusAlgebra.mul)) = bflat (𝟙 D.frobeniusAlgebra.obj) := by
    rw [bflat_smul, bflat_comp, bflat_comp, bflat_adjoint, bflat_frobeniusAlgebra_mul]
    erw [bflat_whiskerRight_letter, hR, bflat_id, bP_letter]
    change h • (D.mF * (((A a).bim.right (op z) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
      bP A ((Word.letter a).tensor (Word.letter a))) * D.mFᴴ) = (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)
    erw [e, smul_smul, mul_inv_cancel₀ hh, one_smul]
  exact bflat_injective key

end Flat

section Letter

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

/-- The range projection `W * Wᴴ` is self-adjoint. -/
theorem W_proj_herm : (D.W * D.Wᴴ)ᴴ = D.W * D.Wᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- **The one-leg identity passes to the corner product**: if
`N (r(T) ⊗ 1) N^* = h^{-1} 1` on the full opening, then `m_F (r_W(T) ⊗ 1) m_F^* = h^{-1} 1`. -/
theorem mF_oneLeg (T : Matrix X X ℂ) {h : ℂ}
    (one : D.N * (openedRight m η D.c T ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) * D.Nᴴ = h⁻¹ • 1) :
    D.mF * (D.rightW T ⊗ₖ (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) * D.mFᴴ = h⁻¹ • 1 := by
  set P := D.W * D.Wᴴ with hP
  set O := openedRight m η D.c T
  have l : (P ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) * D.Nᴴ = D.Nᴴ * P := by
    have e := congrArg conjTranspose D.proj_left
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      W_proj_herm] at e
    exact e
  have rr : ((1 : Matrix (X × D.Y) (X × D.Y) ℂ) ⊗ₖ P) * D.Nᴴ = D.Nᴴ * P := by
    have e := congrArg conjTranspose D.proj_right
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      W_proj_herm] at e
    exact e
  have mid : (D.W ⊗ₖ D.W) * (D.rightW T ⊗ₖ (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) *
      (D.W ⊗ₖ D.W)ᴴ = (O ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) *
        ((P ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) * ((1 : Matrix (X × D.Y) (X × D.Y) ℂ) ⊗ₖ P)) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.W_right, Matrix.mul_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_assoc]
  have PP : P * P = P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc D.Wᴴ, D.W_iso, Matrix.one_mul]
  calc D.mF * (D.rightW T ⊗ₖ (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) * D.mFᴴ
      = D.Wᴴ * (D.N * ((D.W ⊗ₖ D.W) * (D.rightW T ⊗ₖ (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) *
          (D.W ⊗ₖ D.W)ᴴ) * D.Nᴴ) * D.W := by
        simp only [mF, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = D.Wᴴ * (D.N * (O ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) * D.Nᴴ * (P * P)) * D.W := by
        rw [mid]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix (X × D.Y) (X × D.Y) ℂ) ⊗ₖ P) D.Nᴴ, rr, Matrix.mul_assoc D.Nᴴ,
          ← Matrix.mul_assoc (P ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) D.Nᴴ, l]
        simp only [Matrix.mul_assoc]
    _ = h⁻¹ • 1 := by
        rw [one, PP, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hP]
        simp only [← Matrix.mul_assoc, D.W_iso, Matrix.one_mul]

/-- **The corner right action depends only on the corner image**: `r_W(T) = r_W(V (Vᴴ T V) Vᴴ)`. -/
theorem rightW_corner {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    D.rightW T = D.rightW (V * (Vᴴ * T * V) * Vᴴ) := by
  have hpT : V * (Vᴴ * T * V) * Vᴴ = V * Vᴴ * (T * (V * Vᴴ)) := by simp only [Matrix.mul_assoc]
  have e : openedRight m η D.c (V * Vᴴ * (T * (V * Vᴴ))) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) * openedRight m η D.c T * ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
    rw [openedRight_mul laws D.cu' hp, openedRight_mul laws D.cu' hT, D.pass, Matrix.mul_assoc]
  rw [hpT]
  unfold rightW
  rw [e, ← D.W_proj]
  calc D.Wᴴ * openedRight m η D.c T * D.W =
        (D.Wᴴ * D.W) * D.Wᴴ * openedRight m η D.c T * D.W * (D.Wᴴ * D.W) := by
        rw [D.W_iso, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `r_W(T) = r_W(T')` when `T` and `T'` have the same corner image. -/
theorem rightW_congr {T T' : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) (hT' : T' ∈ regularAlg m laws)
    (h : Vᴴ * T * V = Vᴴ * T' * V) : D.rightW T = D.rightW T' := by
  rw [D.rightW_corner hT, D.rightW_corner hT', h]

end OpenedLetterData

variable {L : Type} (D : L → OpenedLetterData laws std hV hp)

/-- **`p` full in `N`**, for the corner image `z` of any `T` of the reference with the one-leg
identity `N (r(T) ⊗ 1) N^* = h^{-1} 1`. -/
theorem openedFrobeniusAlgebra_full_of (a : L) (z : cornerAlg hV) (hz : ∀ b, z * b = b * z) {h : ℂ}
    (hh : h ≠ 0) {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws)
    (hzT : (z : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * T * V)
    (one : (D a).N * (openedRight m η (D a).c T ⊗ₖ (1 : Matrix (X × (D a).Y) (X × (D a).Y) ℂ)) *
      (D a).Nᴴ = h⁻¹ • 1) :
    h • (adj (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).mul ≫
        (unitRight (centralUnit (F := cornerRefFrobenius hV) z hz)
          (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).obj ▷
          (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).obj) ≫
        (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).mul) =
      𝟙 (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).obj :=
  FlatFrobeniusData.full_of_oneLeg (openedFlatData D a) z hz hh (by
    have e := (D a).mF_oneLeg _ one
    have hpre : Vᴴ * (Supported.pre z : Matrix X X ℂ) * V = Vᴴ * T * V := by
      rw [← cornerHom_apply hV, Supported.pre_spec, hzT]
    rw [(D a).rightW_congr hT (Supported.pre z).2 hpre.symm,
      show (D a).rightW (Supported.pre z : Matrix X X ℂ) = (D a).letter.bim.right (op z) by
        rw [OpenedLetterData.letter_right, unop_op]] at e
    exact e)

end Letter

end SymPlGH.Evaluation.Odd.Fine
