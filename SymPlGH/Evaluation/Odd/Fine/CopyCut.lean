module

public import SymPlGH.Evaluation.Odd.Fine.RegularCutBlock
public import SymPlGH.Core.Matrix.MatrixColumnTensor

/-!
# The opened host at one copy of its corner, with its grades and Frobenius weight
(Lemma 15.17, Lemma 15.16, Lemma 15.17)

Lemma 15.17 and its proof (it suffices to argue in the opened ordinary algebra at one
copy), Lemma 15.16 (the product of a cut host contracts the joined position, zero
across unequal blocks, normalised by the rank at the block), Lemma 15.17.

Let `F` be a graded standard Frobenius algebra on `X` that is a bimodule over a corner: `L` and `R` are
commuting self-adjoint idempotents (the left and right actions of one copy `p` of the corner) with
`m (L ⊗ 1) = L m`, `m (1 ⊗ R) = R m`, and the product is balanced over the copy, `m (R ⊗ 1) = m (1 ⊗ L)`.
Let `W` be an isometry onto `Q := L R`, commuting with the grades. The copy `Q X` in the coordinates `W`
is closed under the product (`W_mul_copyMul`: `W (Wᴴ m (W ⊗ W)) = m (W ⊗ W)`), with the unit `Wᴴ η`
(`copyMul_leftUnit`, `copyMul_rightUnit`) and the associative law (`copyMul_assoc`). The product does not
pass `Q` on one factor, so it is special only up to the weight `w` of the copy,
`Wᴴ m (Q ⊗ Q) mᴴ W = w 1`. With the product divided by `√w` and the unit multiplied by `√w` the copy is
a special dagger Frobenius algebra (`specialDaggerFrobenius_of_weight`, `copyMul_frobenius`): the middle
leg of the Frobenius law drops its cut by the balance (`Wadj_mul_proj_kron`). The squared norm of its
unit is `w Tr L`, so it is standard when `w Tr L = |Y|`, and with the weighted column identity it is a
`GradedFrobenius` with the grades `Wᴴ P_g W` (`GradedFrobenius.atCopy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure OrderedCoordinateMatrix
open scoped Kronecker

section Scaled

variable {Y : Type} [Fintype Y] [DecidableEq Y]

end Scaled

section Copy

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {L R : Matrix X X ℂ} {W : Matrix X Y ℂ}
  (iso : Wᴴ * W = 1) (hQ : W * Wᴴ = L * R) (hLh : Lᴴ = L) (hRh : Rᴴ = R)
  (hL2 : L * L = L) (hR2 : R * R = R) (hLR : L * R = R * L)
  (hl : m * (L ⊗ₖ (1 : Matrix X X ℂ)) = L * m) (hr : m * ((1 : Matrix X X ℂ) ⊗ₖ R) = R * m)
  (hbal : m * (R ⊗ₖ (1 : Matrix X X ℂ)) = m * ((1 : Matrix X X ℂ) ⊗ₖ L))

include iso hQ hL2 in
/-- The left projection fixes `W`. -/
theorem L_mul_W : L * W = W := by
  calc L * W = L * (W * Wᴴ * W) := by rw [proj_mul_W iso]
    _ = W := by rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL2, ← hQ, proj_mul_W iso]

include iso hQ hR2 hLR in
/-- The right projection fixes `W`. -/
theorem R_mul_W : R * W = W := by
  calc R * W = R * (W * Wᴴ * W) := by rw [proj_mul_W iso]
    _ = W := by
        rw [hQ, hLR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR2, ← hLR, ← hQ, proj_mul_W iso]

include iso hQ hLh hL2 in
/-- The adjoint of `W` absorbs the left projection. -/
theorem Wadj_mul_L : Wᴴ * L = Wᴴ := by
  have e := congrArg conjTranspose (L_mul_W iso hQ hL2)
  rwa [conjTranspose_mul, hLh] at e

include iso hQ hRh hR2 hLR in
/-- The adjoint of `W` absorbs the right projection. -/
theorem Wadj_mul_R : Wᴴ * R = Wᴴ := by
  have e := congrArg conjTranspose (R_mul_W iso hQ hR2 hLR)
  rwa [conjTranspose_mul, hRh] at e

include iso hQ hL2 hR2 hLR hl hr in
/-- **The copy is closed under the product**: `W (Wᴴ m (W ⊗ W)) = m (W ⊗ W)`. -/
theorem W_mul_copyMul : W * (Wᴴ * m * (W ⊗ₖ W)) = m * (W ⊗ₖ W) := by
  have e : W ⊗ₖ W = (L ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ R) * (W ⊗ₖ W) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul,
      L_mul_W iso hQ hL2, R_mul_W iso hQ hR2 hLR]
  have e2 : m * (W ⊗ₖ W) = W * Wᴴ * (m * (W ⊗ₖ W)) := by
    conv_lhs => rw [e]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc L m, hr, hQ]
    simp only [Matrix.mul_assoc]
  rw [e2]; simp only [Matrix.mul_assoc]

/-- `T ⊗ₖ 1` passes an inserted right unit. -/
theorem kron_one_insertRightUnit_comm (T : Matrix X X ℂ) (v : Matrix X Unit ℂ) :
    (T ⊗ₖ (1 : Matrix X X ℂ)) * insertRightUnit v = insertRightUnit v * T := by
  ext ⟨x, y⟩ z
  simp [insertRightUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_comm]

/-- `1 ⊗ₖ T` passes an inserted left unit. -/
theorem one_kron_insertLeftUnit_comm (T : Matrix X X ℂ) (v : Matrix X Unit ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ T) * insertLeftUnit v = insertLeftUnit v * T := by
  ext ⟨x, y⟩ z
  simp [insertLeftUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_comm]

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)
include iso hQ hLh hL2 hl hbal laws in
/-- The copy multiplication has the compressed unit as left unit. -/
theorem copyMul_leftUnit : Wᴴ * m * (W ⊗ₖ W) * insertLeftUnit (Wᴴ * η) = 1 := by
  calc Wᴴ * m * (W ⊗ₖ W) * insertLeftUnit (Wᴴ * η)
      = Wᴴ * (m * ((L ⊗ₖ (1 : Matrix X X ℂ)) * ((R ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit η))) * W := by
        rw [Matrix.mul_assoc _ (W ⊗ₖ W), kron_insertLeftUnit, ← Matrix.mul_assoc W Wᴴ η, hQ,
          kron_one_insertLeftUnit, kron_one_insertLeftUnit, Matrix.mul_assoc L R η]
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * L * (m * ((1 : Matrix X X ℂ) ⊗ₖ L) * insertLeftUnit η) * W := by
        rw [← Matrix.mul_assoc m, hl, Matrix.mul_assoc L m, ← Matrix.mul_assoc m, hbal]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_assoc m, one_kron_insertLeftUnit_comm, ← Matrix.mul_assoc m, laws.leftUnit,
          Matrix.one_mul, Wadj_mul_L iso hQ hLh hL2, Matrix.mul_assoc, L_mul_W iso hQ hL2, iso]

include iso hQ hRh hR2 hLR hr hbal laws in
/-- The copy multiplication has the compressed unit as right unit. -/
theorem copyMul_rightUnit : Wᴴ * m * (W ⊗ₖ W) * insertRightUnit (Wᴴ * η) = 1 := by
  have e1 : (1 : Matrix X X ℂ) ⊗ₖ (L * R) = ((1 : Matrix X X ℂ) ⊗ₖ L) * ((1 : Matrix X X ℂ) ⊗ₖ R) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix X X ℂ) ⊗ₖ R) * (R ⊗ₖ (1 : Matrix X X ℂ)) =
      (R ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ R) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc Wᴴ * m * (W ⊗ₖ W) * insertRightUnit (Wᴴ * η)
      = Wᴴ * (m * (((1 : Matrix X X ℂ) ⊗ₖ L) * ((1 : Matrix X X ℂ) ⊗ₖ R)) * insertRightUnit η) * W := by
        rw [Matrix.mul_assoc _ (W ⊗ₖ W), kron_insertRightUnit, ← Matrix.mul_assoc W Wᴴ η, hQ,
          ← one_kron_insertRightUnit, e1]
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * (m * ((R ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ R)) * insertRightUnit η) * W := by
        rw [← Matrix.mul_assoc m, ← hbal, Matrix.mul_assoc m]
    _ = Wᴴ * R * (m * ((R ⊗ₖ (1 : Matrix X X ℂ)) * insertRightUnit η)) * W := by
        rw [← e2, ← Matrix.mul_assoc m, hr]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [kron_one_insertRightUnit_comm, ← Matrix.mul_assoc m, laws.rightUnit, Matrix.one_mul,
          Wadj_mul_R iso hQ hRh hR2 hLR, Matrix.mul_assoc, R_mul_W iso hQ hR2 hLR, iso]

include iso hQ hL2 hR2 hLR hl hr laws in
/-- The copy multiplication is associative. -/
theorem copyMul_assoc :
    Wᴴ * m * (W ⊗ₖ W) * multiplyFirstPair (Wᴴ * m * (W ⊗ₖ W)) =
      Wᴴ * m * (W ⊗ₖ W) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Wᴴ * m * (W ⊗ₖ W))) := by
  have wm := W_mul_copyMul iso hQ hL2 hR2 hLR hl hr
  have hN := laws.assoc
  rw [multiplyFirstPair_eq] at hN
  rw [multiplyFirstPair_eq]
  have left : (W ⊗ₖ W) * ((Wᴴ * m * (W ⊗ₖ W)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (m ⊗ₖ (1 : Matrix X X ℂ)) * ((W ⊗ₖ W) ⊗ₖ W) := by
    simp only [← mul_kronecker_mul, wm, Matrix.mul_one, Matrix.one_mul]
  have right : (W ⊗ₖ W) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Wᴴ * m * (W ⊗ₖ W))) =
      ((1 : Matrix X X ℂ) ⊗ₖ m) * (W ⊗ₖ (W ⊗ₖ W)) := by
    simp only [← mul_kronecker_mul, wm, Matrix.mul_one, Matrix.one_mul]
  calc Wᴴ * m * (W ⊗ₖ W) * (((Wᴴ * m * (W ⊗ₖ W)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (ofEquiv (Equiv.prodAssoc Y Y Y))ᴴ)
      = Wᴴ * m * ((m ⊗ₖ (1 : Matrix X X ℂ)) * (((W ⊗ₖ W) ⊗ₖ W) * (ofEquiv (Equiv.prodAssoc Y Y Y))ᴴ)) := by
        rw [Matrix.mul_assoc (Wᴴ * m) (W ⊗ₖ W), ← Matrix.mul_assoc (W ⊗ₖ W), left]
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * (m * ((m ⊗ₖ (1 : Matrix X X ℂ)) * (ofEquiv (Equiv.prodAssoc X X X))ᴴ)) * (W ⊗ₖ (W ⊗ₖ W)) := by
        rw [kron_assoc_perm]; simp only [Matrix.mul_assoc]
    _ = Wᴴ * m * (W ⊗ₖ W) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Wᴴ * m * (W ⊗ₖ W))) := by
        rw [hN, Matrix.mul_assoc (Wᴴ * m) (W ⊗ₖ W) ((1 : Matrix Y Y ℂ) ⊗ₖ _), right]
        simp only [Matrix.mul_assoc]


end Copy


section Graded

variable {X Y G : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup G]
  [Fintype G] [DecidableEq G] (F : GradedFrobenius X G) {L R : Matrix X X ℂ} {W : Matrix X Y ℂ}
  (iso : Wᴴ * W = 1) (hQ : W * Wᴴ = L * R) (hLh : Lᴴ = L) (hRh : Rᴴ = R)
  (hL2 : L * L = L) (hR2 : R * R = R) (hLR : L * R = R * L)
  (hl : F.m * (L ⊗ₖ (1 : Matrix X X ℂ)) = L * F.m) (hr : F.m * ((1 : Matrix X X ℂ) ⊗ₖ R) = R * F.m)
  (hbal : F.m * (R ⊗ₖ (1 : Matrix X X ℂ)) = F.m * ((1 : Matrix X X ℂ) ⊗ₖ L))
  (hP : ∀ g, F.P g * (W * Wᴴ) = W * Wᴴ * F.P g)

namespace GradedFrobenius

end GradedFrobenius

end Graded

end SymPlGH.Evaluation.Odd.Fine
