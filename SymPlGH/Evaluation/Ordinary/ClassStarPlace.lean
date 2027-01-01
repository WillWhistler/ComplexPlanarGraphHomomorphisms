module

public import SymPlGH.Evaluation.Ordinary.ClassStar
public import SymPlGH.Evaluation.Ordinary.OddStrand
public import SymPlGH.Evaluation.Ordinary.StructuralFiniteType

/-!
# The split tilde is placed in the class library

See Section 17. With the field vector
`φ = c⁻¹ U conj W(r)` of an odd weight (`liftPhi`), the tilde of the split on the odd strand, read on
its flat ports, is a nonzero multiple of the split star on its contour (`splitTilde_rect`), so it is
a placed rectangle of the class library (`splitTildePlace`). The left action on the dual is the
conjugate star read backwards and rotated (`leftStar_mem`, `leftActDualTildePlace`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The field vector `φ = c⁻¹ U conj W(r)` of the odd weight of residue `r`. -/
def liftPhi (r : ℕ) (c : ℂ) : Fin L.order → ℂ :=
  fun b => c⁻¹ * ∑ x, ((Real.sqrt L.order : ℂ))⁻¹ * L.core b x * star (liftMoment L x r)

/-- The square of the square root of the library order is the order. -/
theorem sqrt_order_mul : ((Real.sqrt L.order : ℂ)) * (Real.sqrt L.order : ℂ) = L.order := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

/-- **The split star at a contour** is a nonzero multiple of the split tilde. -/
theorem splitStarFn_apply (hdiag : ∀ a, L.core a a = 1) (r : ℕ) {c : ℂ} (hc : c ≠ 0)
    (p : Fin 5 → Fin L.order) :
    splitStarFn L r p = (c * star c * (L.order : ℂ)) *
      splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c) ((p 2, p 3), p 4) (p 1, p 0) := by
  rw [splitTilde_apply]
  simp only [splitStarFn]
  split_ifs with h
  · have hs := sqrt_order_mul L
    have hs0 : ((Real.sqrt L.order : ℂ)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hs
      exact (Nat.cast_ne_zero.mpr L.order_pos.ne') hs.symm
    have hsr : star ((Real.sqrt L.order : ℂ)) = (Real.sqrt L.order : ℂ) := Complex.conj_ofReal _
    have hc' : star c ≠ 0 := star_ne_zero.mpr hc
    simp only [liftPhi, triangleDataOfLift, star_mul', star_sum, star_inv₀, star_star, hsr,
      mul_assoc, ← Finset.mul_sum, one_mul]
    rw [← hs]
    field_simp
  · simp

/-- **The split tilde on its flat ports** is a nonzero multiple of the split star on its contour. -/
theorem splitTilde_rect (hdiag : ∀ a, L.core a a = 1) (r : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ordinaryRectangularTable (a := 2) (b := 3) (splitStarFn L r) =
      (c * star c * (L.order : ℂ)) • rectOf L.order (X := .tensor (.letter ()) (.letter ()))
        (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ()))
        (splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c)) := by
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = x 1 := contour_left x y 0
  have e1 : TwoSorted.operatorContour x y 1 = x 0 := contour_left x y 1
  have e2 : TwoSorted.operatorContour x y 2 = y 0 := contour_right x y 0
  have e3 : TwoSorted.operatorContour x y 3 = y 1 := contour_right x y 1
  have e4 : TwoSorted.operatorContour x y 4 = y 2 := contour_right x y 2
  change splitStarFn L r (TwoSorted.operatorContour x y) =
    (c * star c * (L.order : ℂ)) * splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c)
      ((y 0, y 1), y 2) (x 0, x 1)
  rw [splitStarFn_apply L hdiag r hc, e0, e1, e2, e3, e4]

/-- The scale `c * star c * order` of the split tilde is nonzero for `c ≠ 0`. -/
theorem splitScale_ne_zero {c : ℂ} (hc : c ≠ 0) : c * star c * (L.order : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero hc (star_ne_zero.mpr hc)) (by exact_mod_cast L.order_pos.ne')

/-- **The split tilde is a placed rectangle of the class library.** -/
def splitTildePlace (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r) (hrh : r < L.period)
    {c : ℂ} (hc : c ≠ 0) :
    PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .tensor (.letter ()) (.letter ()))
        (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ()))
        (splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c))) :=
  unscale (splitScale_ne_zero L hc)
    ((boundaryPlace (a := 2) (b := 3) (splitStarFn L r) (splitStar_mem L hdiag hr hrh)).congr
      (splitTilde_rect L hdiag r hc))

/-- The left action on `Xᵛ` on its contour `[a, b, D, b', a']`: the conjugate split star read with
`[b, a, a', b', D]`. -/
def leftStarFn (r : ℕ) (q : Fin 5 → Fin L.order) : ℂ :=
  star (splitStarFn L r ![q 1, q 0, q 4, q 3, q 2])

/-- For an odd degree `r` below the period, the left star function lies in the five-point values of
    the class library. -/
theorem leftStar_mem (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) {r : ℕ} (hr : Odd r)
    (hrh : r < L.period) : leftStarFn L r ∈ (classLibrary L).values 5 := by
  have h1 := (classLibrary L).reflect (splitStar_mem L hdiag hr hrh)
  have h2 := (classLibrary L).rotateBlocks (a := 3) (b := 2) h1
  have h3 := classLibrary_star L scale h2
  convert h3 using 1
  funext q
  simp only [leftStarFn]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- **The left action on `Xᵛ` on its flat ports** is a nonzero multiple of the conjugate split
star on its contour. -/
theorem leftActDualTilde_rect (hdiag : ∀ a, L.core a a = 1) (r : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ordinaryRectangularTable (a := 3) (b := 2) (leftStarFn L r) =
      star (c * star c * (L.order : ℂ)) • rectOf L.order
        (X := .tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
        (Y := .tensor (.letter ()) (.letter ()))
        (leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c)) := by
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = x 2 := contour_left x y 0
  have e1 : TwoSorted.operatorContour x y 1 = x 1 := contour_left x y 1
  have e2 : TwoSorted.operatorContour x y 2 = x 0 := contour_left x y 2
  have e3 : TwoSorted.operatorContour x y 3 = y 0 := contour_right x y 0
  have e4 : TwoSorted.operatorContour x y 4 = y 1 := contour_right x y 1
  change leftStarFn L r (TwoSorted.operatorContour x y) =
    star (c * star c * (L.order : ℂ)) * leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c)
      (y 0, y 1) (x 0, (x 1, x 2))
  rw [leftActDualTilde_mirror, leftStarFn, splitStarFn_apply L hdiag r hc, star_mul']
  simp only [e0, e1, e2, e3, e4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
  rfl

/-- **The left action on `Xᵛ` is a placed rectangle of the class library.** -/
def leftActDualTildePlace (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) {r : ℕ}
    (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0) :
    PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
        (Y := .tensor (.letter ()) (.letter ()))
        (leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c))) :=
  unscale (star_ne_zero.mpr (splitScale_ne_zero L hc))
    ((boundaryPlace (a := 3) (b := 2) (leftStarFn L r) (leftStar_mem L hdiag scale hr hrh)).congr
      (leftActDualTilde_rect L hdiag r hc))

end SymPlGH.Evaluation.Ordinary
