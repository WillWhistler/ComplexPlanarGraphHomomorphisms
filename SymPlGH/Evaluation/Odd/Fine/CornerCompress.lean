module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor
public import SymPlGH.Evaluation.Odd.Fine.CarrierBim

/-!
# Compressing a left-right identity of an opened carrier to the corner (Lemma 15.17)

Lemma 15.17 and its proof (`F(P_0)` is the sum over `r` of `L(z^R_r) R(z^R_r)`, and
cutting by the central `z^L_l` gives `z_c N z_c = 𝒜_c`).

* `OpenedCarrierData.rightW_corner`, `rightW_congr`: the corner right action of an opened carrier
  depends only on the corner image;
* `OpenedCarrierData.left_mul_eq_right_mul`: an identity `(T ⊗ 1)(1 ⊗ G) = r(T)(T ⊗ 1)` on the full
  opening, for `T` of the reference commuting with the component `V Vᴴ`, compresses to
  `l(x)(1 ⊗ G) = r(x) l(x)` on the corner, `x = Vᴴ T V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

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

/-- **Compression of a left-right identity to the corner**: if `T` of the reference commutes with
`V Vᴴ` and `(T ⊗ 1)(1 ⊗ G) = r(T)(T ⊗ 1)` on the full opening, then `l(x)(1 ⊗ G) = r(x) l(x)` on
the opened carrier at the corner image `x = Vᴴ T V`. -/
theorem left_mul_eq_right_mul {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws)
    (hc : T * (V * Vᴴ) = V * Vᴴ * T) (G : Matrix D.Y D.Y ℂ)
    (h : (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ G) =
      openedRight m η D.c T * (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ))) :
    D.letter.bim.left (⟨cornerHom hV ⟨T, hT⟩, _, rfl⟩ : cornerAlg hV) *
        (show Matrix D.letter.bim.ι D.letter.bim.ι ℂ from (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ G) =
      D.letter.bim.right (op (⟨cornerHom hV ⟨T, hT⟩, _, rfl⟩ : cornerAlg hV)) *
        D.letter.bim.left (⟨cornerHom hV ⟨T, hT⟩, _, rfl⟩ : cornerAlg hV) := by
  set x : cornerAlg hV := ⟨cornerHom hV ⟨T, hT⟩, _, rfl⟩
  have hpre : Vᴴ * (Supported.pre x : Matrix X X ℂ) * V = Vᴴ * T * V := by
    have e := Supported.pre_spec x
    rw [cornerHom_apply] at e
    exact e
  rw [letter_left, letter_right, unop_op, hpre, D.rightW_congr (Supported.pre x).2 hT hpre]
  unfold rightW
  rw [W_adj]
  simp only [W]
  have h_vv : V * Vᴴ * V = V := by rw [Matrix.mul_assoc, hV.iso, Matrix.mul_one]
  have hG : (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ G) =
      ((1 : Matrix X X ℂ) ⊗ₖ G) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hVT : V * (Vᴴ * T * V) = T * V := by
    calc V * (Vᴴ * T * V) = V * Vᴴ * T * V := by simp only [Matrix.mul_assoc]
      _ = T * (V * Vᴴ * V) := by rw [← hc]; simp only [Matrix.mul_assoc]
      _ = T * V := by rw [h_vv]
  have hk : (Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) =
      (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hT1 : (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
      (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hVT]
  calc ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ G)
      = (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
          ((1 : Matrix X X ℂ) ⊗ₖ G)) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
        rw [hk, Matrix.mul_assoc _ (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)), hG]
        simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c T * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
          ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
        have hT1' : (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((Vᴴ * (T * V)) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
            (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
          rw [← Matrix.mul_assoc Vᴴ]; exact hT1
        rw [h]
        simp only [Matrix.mul_assoc]
        rw [hT1']
