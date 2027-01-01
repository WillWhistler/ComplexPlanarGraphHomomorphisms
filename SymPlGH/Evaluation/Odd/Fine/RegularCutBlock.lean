module

public import SymPlGH.Evaluation.Odd.Fine.RegularCutAlgebra
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress

/-!
# A central block of a graded standard Frobenius algebra (Lemmas 15.16 and 15.17)

Lemma 15.16 (the grades of `C` on every common unit component),
Lemma 15.17.

Let `F` be a graded standard special dagger Frobenius matrix algebra on `X` (`GradedFrobenius`) and `W`
an isometry whose range projection `Q = W Wᴴ` passes the product on both factors,
`m (Q ⊗ 1) = Q m = m (1 ⊗ Q)`, and commutes with the grades. Then `Q` is the left multiplication by
`Q η` (`leftAction_proj_unit`), a central idempotent of grade `0`, and the block `Q X` in the coordinates
`W` is again a graded standard Frobenius algebra (`GradedFrobenius.compress`), with the same column
scalar:

* the product `Wᴴ m (W ⊗ W)` with the unit `Wᴴ η` is special dagger Frobenius
  (`compress_specialDaggerFrobenius`);
* its unit has squared norm `ηᴴ Q η = Tr L_{Q η} = Tr Q = |Y|` by the standard form of `F`
  (`compress_unitNorm`);
* its grades are `Wᴴ P_g W`, and its column identity is that of `F` compressed by `W`
  (`compress_column`).

With the trivial vacuum centre of the block as input (`factor`), the block is a `GradedFrobeniusCut`
(`GradedFrobenius.compressCut`), hence a matching-cut algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace GradedFrobenius

variable {X G Y : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Y] [DecidableEq Y] (F : GradedFrobenius X G) {W : Matrix X Y ℂ}
  (iso : Wᴴ * W = 1)
  (hl : F.m * ((W * Wᴴ) ⊗ₖ (1 : Matrix X X ℂ)) = W * Wᴴ * F.m)
  (hr : F.m * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) = W * Wᴴ * F.m)
  (hP : ∀ g, F.P g * (W * Wᴴ) = W * Wᴴ * F.P g)

include hl in
/-- **The block projection is the left multiplication by its value at the unit.** -/
theorem leftAction_proj_unit : frobeniusLeftAction F.m (W * Wᴴ * F.η) = W * Wᴴ := by
  have e : F.m * insertLeftUnit (W * Wᴴ * F.η) = W * Wᴴ * (F.m * insertLeftUnit F.η) := by
    rw [← kron_one_insertLeftUnit, ← Matrix.mul_assoc, hl]
    simp only [Matrix.mul_assoc]
  change F.m * insertLeftUnit (W * Wᴴ * F.η) = W * Wᴴ
  rw [e]
  change W * Wᴴ * frobeniusLeftAction F.m F.η = W * Wᴴ
  rw [leftAction_unit_one F.laws, Matrix.mul_one]

include iso hl in
/-- **The unit of the block has squared norm the dimension of the block.** -/
theorem compress_unitNorm : ((Wᴴ * F.η)ᴴ * (Wᴴ * F.η)) () () = Fintype.card Y := by
  have e : (Wᴴ * F.η)ᴴ * (Wᴴ * F.η) = F.ηᴴ * (W * Wᴴ * F.η) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e, F.std, F.leftAction_proj_unit hl, trace_mul_comm, iso, trace_one]

include iso hP in
/-- `W` times the compression of a grade projection equals the grade projection times `W`. -/
theorem W_mul_compress_P (g : G) : W * (Wᴴ * F.P g * W) = F.P g * W := by
  calc W * (Wᴴ * F.P g * W) = W * Wᴴ * F.P g * W := by simp only [Matrix.mul_assoc]
    _ = F.P g * (W * Wᴴ * W) := by rw [← hP g]; simp only [Matrix.mul_assoc]
    _ = F.P g * W := by rw [proj_mul_W iso]

include iso hP in
/-- `W ⊗ₖ W` intertwines the compressed grade projections with the grade projections. -/
theorem compress_P_kron (g h : G) :
    (W ⊗ₖ W) * ((Wᴴ * F.P g * W) ⊗ₖ (Wᴴ * F.P h * W)) = (F.P g ⊗ₖ F.P h) * (W ⊗ₖ W) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, F.W_mul_compress_P iso hP, F.W_mul_compress_P iso hP]

include iso hP in
/-- `W ⊗ₖ W` intertwines `1 ⊗ₖ` a compressed grade projection with `1 ⊗ₖ` the grade projection. -/
theorem compress_one_kron_P (g : G) :
    (W ⊗ₖ W) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Wᴴ * F.P g * W)) =
      ((1 : Matrix X X ℂ) ⊗ₖ F.P g) * (W ⊗ₖ W) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, F.W_mul_compress_P iso hP, Matrix.mul_one,
    Matrix.one_mul]

include iso hP in
/-- The compressed grade projection absorbs the range projection of `W`. -/
theorem Wadj_P_proj (g : G) : Wᴴ * F.P g * (W * Wᴴ) = Wᴴ * F.P g := by
  rw [Matrix.mul_assoc, hP g, ← Matrix.mul_assoc, Wadj_mul_proj iso]

include iso hl hr hP in
/-- **The column identity of the block.** -/
theorem compress_column (g : G) :
    Wᴴ * F.m * (W ⊗ₖ W) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Wᴴ * F.P g * W)) * (Wᴴ * F.m * (W ⊗ₖ W))ᴴ =
      (F.σ : ℂ) • (1 : Matrix Y Y ℂ) := by
  have hQQ : (W ⊗ₖ W) * (W ⊗ₖ W)ᴴ = (W * Wᴴ) ⊗ₖ (W * Wᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have hPQ : ((1 : Matrix X X ℂ) ⊗ₖ F.P g) * ((W * Wᴴ) ⊗ₖ (W * Wᴴ)) =
      ((W * Wᴴ) ⊗ₖ (W * Wᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ F.P g) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hP g, Matrix.one_mul, Matrix.mul_one]
  calc Wᴴ * F.m * (W ⊗ₖ W) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Wᴴ * F.P g * W)) * (Wᴴ * F.m * (W ⊗ₖ W))ᴴ
      = Wᴴ * F.m * ((W ⊗ₖ W) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Wᴴ * F.P g * W))) *
          ((W ⊗ₖ W)ᴴ * F.mᴴ * W) := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * (F.m * (((1 : Matrix X X ℂ) ⊗ₖ F.P g) * ((W ⊗ₖ W) * (W ⊗ₖ W)ᴴ))) * F.mᴴ * W := by
        rw [F.compress_one_kron_P iso hP]
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * (F.m * ((W * Wᴴ) ⊗ₖ (W * Wᴴ))) * ((1 : Matrix X X ℂ) ⊗ₖ F.P g) * F.mᴴ * W := by
        rw [hQQ, hPQ]
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * (W * Wᴴ) * (F.m * ((1 : Matrix X X ℂ) ⊗ₖ F.P g) * F.mᴴ) * W := by
        rw [mul_proj_kron_proj iso hl hr]
        simp only [Matrix.mul_assoc]
    _ = (F.σ : ℂ) • (1 : Matrix Y Y ℂ) := by
        rw [Wadj_mul_proj iso, F.column, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, iso]

/-- **A central block of a graded standard Frobenius algebra** (Lemmas 15.16 and 15.17): the block
`W Wᴴ X` cut by an isometry whose range projection passes the product on both factors and commutes with
the grades, in the coordinates `W`, with the same column scalar. -/
def compress : GradedFrobenius Y G where
  m := Wᴴ * F.m * (W ⊗ₖ W)
  η := Wᴴ * F.η
  laws := compress_specialDaggerFrobenius F.laws iso hl hr
  unitNorm := F.compress_unitNorm iso hl
  P g := Wᴴ * F.P g * W
  P_herm g := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, F.P_herm, Matrix.mul_assoc]
  P_mul g h := by
    have e : Wᴴ * F.P g * W * (Wᴴ * F.P h * W) = Wᴴ * (F.P g * F.P h) * W := by
      calc Wᴴ * F.P g * W * (Wᴴ * F.P h * W) = Wᴴ * F.P g * (W * Wᴴ) * F.P h * W := by
            simp only [Matrix.mul_assoc]
        _ = Wᴴ * (F.P g * F.P h) * W := by
            rw [F.Wadj_P_proj iso hP]
            simp only [Matrix.mul_assoc]
    rw [e, F.P_mul]
    split_ifs
    · rfl
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  P_sum := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, F.P_sum, Matrix.mul_one, iso]
  fusion g h := by
    have hk := F.compress_P_kron iso hP g h
    calc Wᴴ * F.P (g + h) * W * (Wᴴ * F.m * (W ⊗ₖ W)) * ((Wᴴ * F.P g * W) ⊗ₖ (Wᴴ * F.P h * W))
        = Wᴴ * F.P (g + h) * (W * Wᴴ) * F.m *
            ((W ⊗ₖ W) * ((Wᴴ * F.P g * W) ⊗ₖ (Wᴴ * F.P h * W))) := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (F.P (g + h) * F.m * (F.P g ⊗ₖ F.P h)) * (W ⊗ₖ W) := by
          rw [F.Wadj_P_proj iso hP, hk]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * F.m * ((F.P g ⊗ₖ F.P h) * (W ⊗ₖ W)) := by
          rw [F.fusion]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * F.m * (W ⊗ₖ W) * ((Wᴴ * F.P g * W) ⊗ₖ (Wᴴ * F.P h * W)) := by
          rw [← hk, Matrix.mul_assoc (Wᴴ * F.m)]
  unit_zero := by
    calc Wᴴ * F.P 0 * W * (Wᴴ * F.η) = Wᴴ * F.P 0 * (W * Wᴴ) * F.η := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * F.η := by rw [F.Wadj_P_proj iso hP, Matrix.mul_assoc, F.unit_zero]
  σ := F.σ
  σ_pos := F.σ_pos
  column g := F.compress_column iso hl hr hP g

/-- The grade projections of the compressed block are the compressed grade projections. -/
theorem compress_P (g : G) : (F.compress iso hl hr hP).P g = Wᴴ * F.P g * W := rfl

end GradedFrobenius

end SymPlGH.Evaluation.Odd.Fine
