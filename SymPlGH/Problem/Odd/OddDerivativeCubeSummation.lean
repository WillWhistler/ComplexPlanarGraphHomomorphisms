module

public import SymPlGH.Problem.Odd.OddDerivativeCubeAffine
public import SymPlGH.Problem.Odd.OddDerivativeCubePhaseRead

/-!
# Summing the affine corner assignments

A specified colour at each terminal selects the affine solutions of
the six face laws. The support of the six private-corner marks then
restricts both free directions to the support subgroup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Corner)
open scoped BigOperators ComplexConjugate Classical

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Finite summation over the actual affine solutions. -/
theorem sum_constrainedCorners {K : Type*} [AddCommMonoid K] (x y : A)
    (term : (Corner → A) → K) :
    (∑ v : Corner → A, if v 0 = x ∧ v 4 = y ∧ FaceLaw v then term v else 0) =
      ∑ a : A, ∑ b : A, term (affineCornerColours x a b (y-x)) := by
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ,
    ← (affineCornerEquiv x y).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Two unmarked terminals and the six signed private marks. -/
def signedCornerField (f : A → ℂ) (v : Corner → A) : ℂ :=
  conj (f (v 1)) * conj (f (v 2)) * f (v 3) * f (v 5) * f (v 6) * conj (f (v 7))

omit [Fintype A] in
private theorem affineField_vanishes_of_privateCorner {f : A → ℂ} {x a b c : A}
    (i : Corner) (not0 : i ≠ 0) (not4 : i ≠ 4)
    (zero : f (affineCornerColours x a b c i) = 0) :
    signedCornerField f (affineCornerColours x a b c) = 0 := by
  fin_cases i
  · exact (not0 rfl).elim
  · change f (affineCornerColours x a b c 1) = 0 at zero
    rw [signedCornerField,zero]
    simp
  · change f (affineCornerColours x a b c 2) = 0 at zero
    rw [signedCornerField,zero]
    simp
  · change f (affineCornerColours x a b c 3) = 0 at zero
    rw [signedCornerField,zero]
    simp
  · exact (not4 rfl).elim
  · change f (affineCornerColours x a b c 5) = 0 at zero
    rw [signedCornerField,zero]
    simp
  · change f (affineCornerColours x a b c 6) = 0 at zero
    rw [signedCornerField,zero]
    simp
  · change f (affineCornerColours x a b c 7) = 0 at zero
    rw [signedCornerField,zero]
    simp

omit [Fintype A] in
private theorem affineField_vanishes {f : A → ℂ} (L : AddSubgroup A) (shift x a b c : A)
    (off : ∀ v, v - shift ∉ L → f v = 0)
    (miss : ¬(x-shift ∈ L ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L)) :
    signedCornerField f (affineCornerColours x a b c) = 0 := by
  have notAll := (privateCorners_mem_coset_iff L shift x a b c).not.mpr miss
  push Not at notAll
  obtain ⟨i,not0,not4,zero⟩ := notAll
  exact affineField_vanishes_of_privateCorner i not0 not4 (off _ zero)

/-- For both terminals inside the support, the two free directions
are independently summed over the same subgroup. -/
theorem sum_signedCornerField_eq_cosetSum (f : A → ℂ) (L : AddSubgroup A)
    (shift x y : A) (off : ∀ v, v - shift ∉ L → f v = 0) :
    (∑ v : Corner → A, if v 0 = x ∧ v 4 = y ∧ FaceLaw v then signedCornerField f v else 0) =
      ∑ a : L, ∑ b : L, signedCornerField f (affineCornerColours x a.val b.val (y-x)) := by
  let term (a b : A) := signedCornerField f (affineCornerColours x a b (y-x))
  rw [sum_constrainedCorners]
  change (∑ a : A, ∑ b : A, term a b) = ∑ a : L, ∑ b : L, term a.val b.val
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ L)]
  have vanishLeft (a : A) (ha : a ∉ L) (b : A) : term a b = 0 :=
    affineField_vanishes L shift x a b (y-x) off (fun h => ha h.2.1)
  have vanishRight (a b : A) (hb : b ∉ L) : term a b = 0 :=
    affineField_vanishes L shift x a b (y-x) off (fun h => hb h.2.2.1)
  have left := Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {x : A // x ∉ L} => ∑ b, term a.val b)
    (fun a _ => Finset.sum_eq_zero (fun b _ => vanishLeft a.val a.property b))
  rw [left,add_zero]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ L)]
  rw [Finset.sum_eq_zero (f := fun b : {x : A // x ∉ L} => term a.val b.val)
    (fun b _ => vanishRight a.val b.val b.property),add_zero]

/-- The affine sum for a scalar unit phase on a coset is the exact
third-difference sum, including the scalar and terminal phases. -/
theorem sum_signedCornerField_eq_derivativeCube
    (f : A → ℂ) (L : AddSubgroup A) (shift : A) (scalar : ℂ) (w : L → Circle)
    (off : ∀ v, v - shift ∉ L → f v = 0)
    (onCoset : ∀ h : L, f (shift+h.val) = scalar * (w h : ℂ)) (x y : L) :
    (∑ v : Corner → A, if v 0 = shift+x.val ∧ v 4 = shift+y.val ∧ FaceLaw v then
      signedCornerField f v else 0) =
      (scalar * conj scalar)^3 * ((conj (w x : ℂ) * (w y : ℂ)) * conj (derivativeCubeSum w (y-x) x)) := by
  rw [sum_signedCornerField_eq_cosetSum f L shift _ _ off]
  let forward (a b : L) : ℂ :=
    conj (w (x+a) : ℂ) * conj (w (x+b) : ℂ) * (w (x+a+b) : ℂ) *
      (w (x+a+(y-x)) : ℂ) * (w (x+b+(y-x)) : ℂ) * conj (w (x+a+b+(y-x)) : ℂ)
  let t (a b : L) := affineCornerColours (shift+x.val) a.val b.val (shift+y.val-(shift+x.val))
  have term (a b : L) : signedCornerField f (t a b) = (scalar * conj scalar)^3 * forward a b := by
    have read1 : t a b 1 = shift + (x+a).val := by
      change shift+x.val+a.val = shift+(x.val+a.val)
      abel_nf
    have read2 : t a b 2 = shift + (x+b).val := by
      change shift+x.val+b.val = shift+(x.val+b.val)
      abel_nf
    have read3 : t a b 3 = shift + (x+a+b).val := by
      change shift+x.val+a.val+b.val = shift+(x.val+a.val+b.val)
      abel_nf
    have read5 : t a b 5 = shift + (x+a+(y-x)).val := by
      change shift+x.val+a.val+(shift+y.val-(shift+x.val)) = shift+(x.val+a.val+(y.val-x.val))
      abel_nf
    have read6 : t a b 6 = shift + (x+b+(y-x)).val := by
      change shift+x.val+b.val+(shift+y.val-(shift+x.val)) = shift+(x.val+b.val+(y.val-x.val))
      abel_nf
    have read7 : t a b 7 = shift + (x+a+b+(y-x)).val := by
      change shift+x.val+a.val+b.val+(shift+y.val-(shift+x.val)) = shift+(x.val+a.val+b.val+(y.val-x.val))
      abel_nf
    rw [signedCornerField,read1,read2,read3,read5,read6,read7]
    simp only [onCoset,map_mul,forward]
    ring
  change (∑ a : L, ∑ b : L, signedCornerField f (t a b)) = _
  simp only [term,← Finset.mul_sum]
  congr 1
  simpa only [forward,show x + (y-x) = y by abel_nf] using sum_privateCornerPhases w (y-x) x

end SymPlGH.TwoSorted.DerivativeCube
