module

public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Adjoint coefficients for a word passing a wire

The crossing first puts the tail and letter passages in reverse order.
Their individual adjoint identities then give the adjoint of the full block.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix

/-- Compatibility with taking adjoints extends from a letter and the rest
of the word to the coefficient matrix formed using their crossing. -/
theorem chartWord_star_pass {H W Y : Type} [Fintype H] [Fintype W] [Fintype Y]
    (P : Matrix (Y × H) (H × Y) ℂ) (Q : Matrix (Y × W) (W × Y) ℂ)
    (R : Matrix (Y × (H × W)) ((H × W) × Y) ℂ) (X : Matrix (H × W) (W × H) ℂ)
    (A : Matrix H H ℂ) (S : Matrix W W ℂ) (AS : Matrix (H × W) (H × W) ℂ)
    (hp : ∀ y k, ∑ j, A j k • passageBlock P y j = ∑ x, A y x • (passageBlock P x k)ᴴ)
    (hq : ∀ y k, ∑ j, S j k • passageBlock Q y j = ∑ x, S y x • (passageBlock Q x k)ᴴ)
    (hcross : ∀ j t b a, ∑ i, ∑ k, X (j,t) (i,k) • (passageBlock Q i b * passageBlock P k a) =
      ∑ s, ∑ l, X (l,s) (b,a) • (passageBlock P j l * passageBlock Q t s))
    (hR : ∀ l t m s, passageBlock R (l,t) (m,s) = passageBlock P l m * passageBlock Q t s)
    (hAS : ∀ j p, AS j p = ∑ t, ∑ m, S t p.2 * A m p.1 * X (j.1,j.2) (t,m))
    (y k : H × W) :
    ∑ j, AS j k • passageBlock R y j = ∑ x, AS y x • (passageBlock R x k)ᴴ := by
  have hX (p : W × H) : ∑ z, X z p • passageBlock R y z =
      ∑ v : W × H, X y v • (passageBlock Q v.1 p.1 * passageBlock P v.2 p.2) := by
    rcases y with ⟨j,t⟩
    rcases p with ⟨b,a⟩
    simp only [Fintype.sum_prod_type, hR]
    rw [Finset.sum_comm]
    exact (hcross j t b a).symm
  have hstar (v : W × H) :
      ∑ p : W × H, (S p.1 k.2 * A p.2 k.1) • (passageBlock Q v.1 p.1 * passageBlock P v.2 p.2) =
      ∑ x : H × W, (S v.1 x.2 * A v.2 x.1) • (passageBlock R x k)ᴴ := by
    rcases k with ⟨m,s⟩
    have hz := congrArg₂ (fun L T => L * T) (hq v.1 s) (hp v.2 m)
    rw [Matrix.sum_mul, Matrix.sum_mul] at hz
    simp only [Matrix.mul_sum, Matrix.smul_mul] at hz
    simp only [Matrix.mul_smul, smul_smul] at hz
    simp only [Fintype.sum_prod_type, hR, Matrix.conjTranspose_mul]
    rw [hz, Finset.sum_comm]
  have hcoeff (j p : H × W) :
      AS j p = ∑ t : W × H, (S t.1 p.2 * A t.2 p.1) * X j t := by
    rw [hAS, Fintype.sum_prod_type]
  calc
    _ = ∑ t : W × H, (S t.1 k.2 * A t.2 k.1) • ∑ j, X j t • passageBlock R y j := by
      simp only [hcoeff, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    _ = ∑ v : W × H, X y v • ∑ t : W × H, (S t.1 k.2 * A t.2 k.1) •
        (passageBlock Q v.1 t.1 * passageBlock P v.2 t.2) := by
      simp only [hX, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    _ = _ := by
      simp only [hstar, hcoeff, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm (X y t)]

end SymPlGH.Paper.Section15Steps
