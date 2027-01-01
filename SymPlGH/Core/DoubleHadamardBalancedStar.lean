module

public import SymPlGH.Core.DoubleHadamardChargedPassage

/-!
# The balanced star at a distinguished column class

The normalized four-arm correlation is the signed star
with two positive and two conjugate edges. In the
double-Hadamard chart, summing over the row inside a class
gives the Hadamard overlap column for the charged passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {D L : Type*} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]

/-- The normalized value of a four-arm balanced star with
positive endpoints `i,k` and negative endpoints `j,a`. -/
def balancedStarCorrelation (H : Matrix (D × L) (D × L) ℂ) (i k j a : D × L) : ℂ :=
  (Fintype.card (D × L) : ℂ)⁻¹ * ∑ x, H x i * H x k * star (H x j) * star (H x a)

/-- Fix the two code ends, and let the middle terminal range
over the distinguished column class. -/
def balancedStarClassMatrix (H : Matrix (D × L) (D × L) ℂ)
    (o : D) (i j : D × L) : Matrix (D × L) L ℂ :=
  Matrix.of fun a k => balancedStarCorrelation H i (o, k) j a

/-- The sample-dependent phase of one fine-class term. -/
def balancedStarClassPhase (A : D → Matrix L L ℂ) (i j : D × L) (l : L) : ℂ :=
  A i.1 l i.2 * star (A j.1 l j.2)

/-- The overlap contracted with the outer factors at the fixed ports. -/
def balancedStarClassFeature (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (i j : D × L) : Matrix (D × L) L ℂ :=
  Matrix.of fun a l => hadamardCodeOverlap (K l) i.1 j.1 a.1 () *
    balancedStarClassPhase A i j l * star (A a.1 l a.2)

omit [DecidableEq D] [DecidableEq L] in
/-- Sum the star first within each row class, then multiply
by the distinguished column-class Hadamard factor. -/
theorem balancedStarClassMatrix_doubleHadamard
    (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (o : D) (dephase : ∀ l x, K l x o = 1) (i j : D × L) :
    balancedStarClassMatrix (doubleHadamardTable K A) o i j =
      (Fintype.card L : ℂ)⁻¹ • (balancedStarClassFeature K A i j * A o) := by
  ext a k
  let s := (Fintype.card D : ℂ)
  let t := (Fintype.card L : ℂ)
  let H := doubleHadamardTable K A
  let V := balancedStarClassFeature K A i j
  have nonzero : s ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨o⟩).ne'
  have term (l : L) :
      (∑ x : D, H (x, l) i * H (x, l) (o, k) * star (H (x, l) j) * star (H (x, l) a)) =
        s * (V a l * A o l k) := by
    let p := balancedStarClassPhase A i j l * star (A a.1 l a.2) * A o l k
    let b (x : D) := star (K l x a.1) * (K l x i.1 * star (K l x j.1))
    have factor (x : D) :
        H (x, l) i * H (x, l) (o, k) * star (H (x, l) j) * star (H (x, l) a) = b x * p := by
      simp only [H, doubleHadamardTable, Matrix.of_apply, dephase, one_mul, star_mul, b, p,
        balancedStarClassPhase]
      ring
    have read : V a l * A o l k = (s⁻¹ * ∑ x, b x) * p := by
      simp only [V, balancedStarClassFeature, Matrix.of_apply, hadamardCodeOverlap, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, hadamardCodeRatio, s, b, p]
      ring
    simp_rw [factor]
    rw [← Finset.sum_mul, read]
    change (∑ x, b x) * p = s * ((s⁻¹ * ∑ x, b x) * p)
    calc
      _ = (s * s⁻¹) * (∑ x, b x) * p := by rw [mul_inv_cancel₀ nonzero, one_mul]
      _ = _ := by ring
  change (Fintype.card (D × L) : ℂ)⁻¹ *
      (∑ x : D × L, H x i * H x (o, k) * star (H x j) * star (H x a)) =
    t⁻¹ * ∑ l, V a l * A o l k
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type_right]
  simp only [term, ← Finset.mul_sum]
  change (s * t)⁻¹ * (s * ∑ l, V a l * A o l k) = _
  rw [mul_inv]
  calc
    _ = (s⁻¹ * s) * t⁻¹ * (∑ l, V a l * A o l k) := by ring
    _ = _ := by rw [inv_mul_cancel₀ nonzero, one_mul]

end SymPlGH.CopyPartition
