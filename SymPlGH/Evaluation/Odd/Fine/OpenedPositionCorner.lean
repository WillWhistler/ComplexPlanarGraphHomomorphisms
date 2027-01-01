module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Fine.CornerCompress

/-!
# The corner cut by a position on an opened carrier (Lemma 15.16)

Lemma 15.16.

Coordinates: a special dagger Frobenius reference `m` with unit `η` on `X`, a unitary passage
`c : K ⊗ Y → Y ⊗ K` natural for the product. Let `z` be a central element of the reference passing
the carrier through blocks, `c (z ⊗ e) = ∑_b B_b e ⊗ z_b`, and `Z` a projection on `Y` commuting with
the passage, with `∑_b B_b Z ⊗ L_(z_b) = Z ⊗ L_z` and `∑_b B_b ⊗ L_(z_b) L_z = Z ⊗ L_z`.

* `openedRight_position_mask`: the right action of `z` on the opening agrees on `K ⊗ ran Z` with the
  left one: `r(L_z) (1 ⊗ Z) = L_z ⊗ Z`;
* `leftAction_openedRight_position`: `(L_z ⊗ 1) r(L_z) = L_z ⊗ Z`, the cut of the opening by `z` on
  both sides is `zK ⊗ ran Z`;
* `OpenedCarrierData.left_right_position`: the same in the coordinates of a component, on the
  opened carrier as a bimodule: `l(p) r(p) = (V^* L_z V) ⊗ Z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
  {ι : Type} [Fintype ι]

section Matrix

variable (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
  (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
  {z : Matrix X Unit ℂ} {B : ι → Matrix Y Y ℂ} {zb : ι → Matrix X Unit ℂ}
  (hz : ∀ e : Matrix Y Unit ℂ, c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)
  (Z : Matrix Y Y ℂ) (hcZ : c * ((1 : Matrix X X ℂ) ⊗ₖ Z) = (Z ⊗ₖ (1 : Matrix X X ℂ)) * c)
  (hR : frobRight m (frobeniusLeftAction m z * η) = frobeniusLeftAction m z)

include cu passMul hz in
/-- The left multiplication by `z`, conjugated by the passage. -/
theorem leftAction_conj_pass :
    frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ) =
      cᴴ * (∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * c := by
  rw [Matrix.mul_assoc, ← pass_leftAction passMul hz, ← Matrix.mul_assoc, cu, Matrix.one_mul]

include cu passMul hz hcZ hR in
/-- **The right action of a passing central element agrees with the left one on `K ⊗ ran Z`.** -/
theorem openedRight_position_mask
    (hBZ : ∑ b, (B b * Z) ⊗ₖ frobeniusLeftAction m (zb b) = Z ⊗ₖ frobeniusLeftAction m z) :
    openedRight m η c (frobeniusLeftAction m z) * ((1 : Matrix X X ℂ) ⊗ₖ Z) =
      frobeniusLeftAction m z ⊗ₖ Z := by
  have hL := leftAction_conj_pass cu passMul hz
  have e1 : frobeniusLeftAction m z ⊗ₖ Z =
      (frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ Z) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have lhs : openedRight m η c (frobeniusLeftAction m z) * ((1 : Matrix X X ℂ) ⊗ₖ Z) =
      cᴴ * (Z ⊗ₖ frobeniusLeftAction m z) * c := by
    unfold openedRight
    rw [hR, Matrix.mul_assoc, hcZ, ← Matrix.mul_assoc, Matrix.mul_assoc cᴴ, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hS : (∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * (Z ⊗ₖ (1 : Matrix X X ℂ)) =
      Z ⊗ₖ frobeniusLeftAction m z := by
    rw [Matrix.sum_mul]
    simp only [← mul_kronecker_mul, Matrix.mul_one]
    exact hBZ
  calc openedRight m η c (frobeniusLeftAction m z) * ((1 : Matrix X X ℂ) ⊗ₖ Z)
      = cᴴ * (Z ⊗ₖ frobeniusLeftAction m z) * c := lhs
    _ = cᴴ * ((∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * (Z ⊗ₖ (1 : Matrix X X ℂ))) * c := by
        rw [hS]
    _ = cᴴ * (∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * c * ((1 : Matrix X X ℂ) ⊗ₖ Z) := by
        rw [Matrix.mul_assoc (cᴴ * _) c, hcZ]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hL, ← e1]

include cu cu' passMul hz hcZ hR in
/-- **The cut of the opening by a passing central element on both sides** is `zK ⊗ ran Z`:
`(L_z ⊗ 1) r(L_z) = L_z ⊗ Z`. -/
theorem leftAction_openedRight_position
    (hBZ : ∑ b, (B b * Z) ⊗ₖ frobeniusLeftAction m (zb b) = Z ⊗ₖ frobeniusLeftAction m z)
    (hprod : ∑ b, B b ⊗ₖ (frobeniusLeftAction m (zb b) * frobeniusLeftAction m z) =
      Z ⊗ₖ frobeniusLeftAction m z) :
    (frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (frobeniusLeftAction m z) =
      frobeniusLeftAction m z ⊗ₖ Z := by
  rw [← openedRight_position_mask cu passMul hz Z hcZ hR hBZ]
  have hL := leftAction_conj_pass cu passMul hz
  unfold openedRight
  rw [hR, hL]
  have l : cᴴ * (∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * c *
      (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobeniusLeftAction m z) * c) =
      cᴴ * (Z ⊗ₖ frobeniusLeftAction m z) * c := by
    calc cᴴ * (∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * c *
          (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobeniusLeftAction m z) * c)
        = cᴴ * ((∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * (c * cᴴ) *
            ((1 : Matrix Y Y ℂ) ⊗ₖ frobeniusLeftAction m z)) * c := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [cu', Matrix.mul_one, Matrix.sum_mul]
          simp only [← mul_kronecker_mul, Matrix.mul_one]
          rw [hprod]
  have r : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobeniusLeftAction m z) * c * ((1 : Matrix X X ℂ) ⊗ₖ Z) =
      cᴴ * (Z ⊗ₖ frobeniusLeftAction m z) * c := by
    rw [Matrix.mul_assoc, hcZ, ← Matrix.mul_assoc, Matrix.mul_assoc cᴴ, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [l, r]

end Matrix

section Corner

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- **The cut of the opened carrier by a passing central position on both sides** (Lemma 15.16):
for the corner image `x = V^* L_z V` of a central point `z` passing the carrier through blocks `B_b`,
and a projection `Z` commuting with the passage with `∑_b B_b Z ⊗ L_(z_b) = Z ⊗ L_z` and
`∑_b B_b ⊗ L_(z_b) L_z = Z ⊗ L_z`: `l(x) r(x) = x ⊗ Z`. -/
theorem left_right_position {z : Matrix X Unit ℂ} {B : ι → Matrix D.Y D.Y ℂ} {zb : ι → Matrix X Unit ℂ}
    (hz : ∀ e : Matrix D.Y Unit ℂ, D.c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)
    (Z : Matrix D.Y D.Y ℂ) (hcZ : D.c * ((1 : Matrix X X ℂ) ⊗ₖ Z) = (Z ⊗ₖ (1 : Matrix X X ℂ)) * D.c)
    (hR : frobRight m (frobeniusLeftAction m z * η) = frobeniusLeftAction m z)
    (hBZ : ∑ b, (B b * Z) ⊗ₖ frobeniusLeftAction m (zb b) = Z ⊗ₖ frobeniusLeftAction m z)
    (hprod : ∑ b, B b ⊗ₖ (frobeniusLeftAction m (zb b) * frobeniusLeftAction m z) =
      Z ⊗ₖ frobeniusLeftAction m z)
    (hzA : frobeniusLeftAction m z ∈ regularAlg m laws)
    (x : cornerAlg hV) (hx : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * frobeniusLeftAction m z * V) :
    D.letter.bim.left x * D.letter.bim.right (op x) = (x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Z := by
  have hk : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * (Supported.pre x : Matrix X X ℂ) * V := by
    rw [← cornerHom_apply hV, Supported.pre_spec]
  rw [letter_left_val, letter_right, unop_op,
    D.rightW_congr (Supported.pre x).2 hzA (hk.symm.trans hx), rightW, W_adj, hx]
  have pos := leftAction_openedRight_position D.cu D.cu' D.passMul hz Z hcZ hR hBZ hprod
  have e : Vᴴ * frobeniusLeftAction m z * V * Vᴴ = Vᴴ * frobeniusLeftAction m z := by
    rw [Matrix.mul_assoc (Vᴴ * frobeniusLeftAction m z) V Vᴴ, Matrix.mul_assoc Vᴴ,
      ← hV.central _ hzA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV.iso, Matrix.one_mul]
  calc ((Vᴴ * frobeniusLeftAction m z * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c (frobeniusLeftAction m z) *
          (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)))
      = (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((frobeniusLeftAction m z ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
          openedRight m η D.c (frobeniusLeftAction m z)) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, e, Matrix.one_mul,
          ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        rw [pos, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end OpenedCarrierData

end Corner

end SymPlGH.Evaluation.Odd.Fine
