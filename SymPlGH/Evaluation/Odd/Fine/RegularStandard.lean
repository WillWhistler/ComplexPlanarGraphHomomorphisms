module

public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius
public import SymPlGH.Core.FrobeniusUnitRegularTrace
public import SymPlGH.Core.FrobeniusPointAdjoint
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# The reference has the standard Frobenius form; right multiplications respect the adjoint

Section 13 (the regular part `K = OA`, a special dagger Frobenius algebra), Lemma 13.19
(the right action `r_Y = (m ⊗ I)(I ⊗ c_Y^{-1})` of the opening), Section 43 (the special
normalization of the reference).

* Generic (`SpecialDaggerFrobeniusMatrix m η 1`): the right multiplications `R_b = m (I ⊗ b)`
  commute with the left multiplications (`leftAction_mul_frobRight`); a matrix commuting with every
  left multiplication is the right multiplication by its value at the unit
  (`eq_frobRight_of_comm`); so `R_bᴴ` is a right multiplication, and when the unit functional is
  the trace of the left regular representation (the standard form) it is the right multiplication
  by the point adjoint, `R_bᴴ = R_(b♯)` (`frobRight_conjTranspose`).
* For a slot resolution `R` of a code-family frame: the compressed unit has squared norm `k`
  (`SlotResolution.unitCol_norm`): the fused unit is the vector of ones, whose norm is the number of
  tuples, and the regular sector projection `E` is the left multiplication by `E` applied to it, so
  `‖ιᴴ E 1‖² = Tr E = k`. Hence the reference has the standard form
  (`SlotResolution.unitValue_eq_leftTrace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Generic

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- Right multiplication by `b`: `x ↦ x · b`. -/
def frobRight (m : Matrix X (X × X) ℂ) (b : Matrix X Unit ℂ) : Matrix X X ℂ :=
  Matrix.of fun i j => ∑ k, m i (j, k) * b k ()

/-- `L_x y = R_y x`. -/
theorem leftAction_mul_eq_frobRight_mul (x y : Matrix X Unit ℂ) :
    frobeniusLeftAction m x * y = frobRight m y * x := by
  ext i u
  simp only [Matrix.mul_apply, frobeniusLeftAction_apply, frobRight, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)

include laws in
/-- The left action of `x` applied to the unit is `x`. -/
theorem leftAction_unit (x : Matrix X Unit ℂ) : frobeniusLeftAction m x * η = x := by
  rw [frobeniusLeftAction_at_unit m x η 1 laws.rightUnit, Matrix.one_mul]

include laws in
/-- The left multiplication by a product: `L_(L_a x) = L_a L_x`. -/
theorem leftAction_leftAction (a x : Matrix X Unit ℂ) :
    frobeniusLeftAction m (frobeniusLeftAction m a * x) =
      frobeniusLeftAction m a * frobeniusLeftAction m x := by
  have ia := frobeniusLeftAction_intertwines m a laws.assoc
  have ix := frobeniusLeftAction_intertwines m x laws.assoc
  have i2 : IntertwinesRightProduct m (frobeniusLeftAction m a * frobeniusLeftAction m x) := by
    change frobeniusLeftAction m a * frobeniusLeftAction m x * m =
      m * ((frobeniusLeftAction m a * frobeniusLeftAction m x) ⊗ₖ (1 : Matrix X X ℂ))
    change frobeniusLeftAction m a * m = m * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix X X ℂ)) at ia
    change frobeniusLeftAction m x * m = m * (frobeniusLeftAction m x ⊗ₖ (1 : Matrix X X ℂ)) at ix
    rw [Matrix.mul_assoc, ix, ← Matrix.mul_assoc, ia, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  have e := i2.eq_leftAction laws.leftUnit (Matrix.mul_one _)
  rw [Matrix.mul_assoc, leftAction_unit laws] at e
  exact e.symm

include laws in
/-- **Left and right multiplications commute** (associativity). -/
theorem leftAction_mul_frobRight (a b : Matrix X Unit ℂ) :
    frobeniusLeftAction m a * frobRight m b = frobRight m b * frobeniusLeftAction m a := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  set x : Matrix X Unit ℂ := Matrix.of fun i _ => (Pi.single j (1 : ℂ) : X → ℂ) i
  have hx (M : Matrix X X ℂ) : M *ᵥ Pi.single j 1 = fun i => (M * x) i () := by
    ext i
    simp [x, mulVec, dotProduct, Matrix.mul_apply]
  rw [hx, hx]
  rw [Matrix.mul_assoc, ← leftAction_mul_eq_frobRight_mul, ← Matrix.mul_assoc,
    ← leftAction_leftAction laws, leftAction_mul_eq_frobRight_mul, Matrix.mul_assoc]

include laws in
/-- **The commutant of the left multiplications**: a matrix commuting with every left
multiplication is the right multiplication by its value at the unit. -/
theorem eq_frobRight_of_comm (T : Matrix X X ℂ)
    (comm : ∀ a, T * frobeniusLeftAction m a = frobeniusLeftAction m a * T) :
    T = frobRight m (T * η) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  set x : Matrix X Unit ℂ := Matrix.of fun i _ => (Pi.single j (1 : ℂ) : X → ℂ) i
  have hx (M : Matrix X X ℂ) : M *ᵥ Pi.single j 1 = fun i => (M * x) i () := by
    ext i
    simp [x, mulVec, dotProduct, Matrix.mul_apply]
  rw [hx, hx]
  refine congrArg (fun M : Matrix X Unit ℂ => fun i => M i ()) ?_
  calc T * x = T * (frobeniusLeftAction m x * η) := by rw [leftAction_unit laws]
    _ = frobeniusLeftAction m x * (T * η) := by
        rw [← Matrix.mul_assoc, comm, Matrix.mul_assoc]
    _ = frobRight m (T * η) * x := leftAction_mul_eq_frobRight_mul _ _

include laws in
/-- The adjoint of a left multiplication is the left multiplication by the point adjoint. -/
theorem leftAction_conjTranspose (a : Matrix X Unit ℂ) :
    (frobeniusLeftAction m a)ᴴ = frobeniusLeftAction m (frobeniusPointAdjoint m η a) :=
  (frobeniusLeftAction_adjoint_point a laws conjTranspose_one (Matrix.one_mul m)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])).symm

include laws in
/-- The point adjoint is an involution. -/
theorem pointAdjoint_double (a : Matrix X Unit ℂ) :
    frobeniusPointAdjoint m η (frobeniusPointAdjoint m η a) = a := by
  rw [frobeniusPointAdjoint_double a laws conjTranspose_one (Matrix.one_mul m)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one]),
    Matrix.one_mul]

include laws in
/-- **The adjoint of a right multiplication is a right multiplication**, at its value at the
unit. -/
theorem frobRight_conjTranspose_eq (b : Matrix X Unit ℂ) :
    (frobRight m b)ᴴ = frobRight m ((frobRight m b)ᴴ * η) := by
  refine eq_frobRight_of_comm laws _ fun a => ?_
  have h := leftAction_mul_frobRight laws (frobeniusPointAdjoint m η a) b
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, leftAction_conjTranspose laws,
    pointAdjoint_double laws] at h'
  exact h'

include laws in
/-- **The standard form makes the unit functional tracial.** -/
theorem unitValue_comm (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    (x b : Matrix X Unit ℂ) :
    (ηᴴ * (frobeniusLeftAction m x * b)) () () = (ηᴴ * (frobeniusLeftAction m b * x)) () () := by
  rw [std, std, leftAction_leftAction laws, leftAction_leftAction laws, trace_mul_comm]

include laws in
/-- **Right multiplications respect the adjoint** under the standard form: `R_bᴴ = R_(b♯)`. -/
theorem frobRight_conjTranspose (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    (b : Matrix X Unit ℂ) :
    (frobRight m b)ᴴ = frobRight m (frobeniusPointAdjoint m η b) := by
  rw [frobRight_conjTranspose_eq laws b]
  congr 1
  -- both sides are determined by their inner products with every column
  have key : ∀ x : Matrix X Unit ℂ,
      (xᴴ * ((frobRight m b)ᴴ * η)) () () = (xᴴ * frobeniusPointAdjoint m η b) () () := by
    intro x
    have flip (A : Matrix X Unit ℂ) : (Aᴴ * η) () () = star ((ηᴴ * A) () ()) := by
      rw [show Aᴴ * η = (ηᴴ * A)ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose],
        conjTranspose_apply]
    calc (xᴴ * ((frobRight m b)ᴴ * η)) () ()
        = ((frobeniusLeftAction m x * b)ᴴ * η) () () := by
          rw [← Matrix.mul_assoc, ← conjTranspose_mul, ← leftAction_mul_eq_frobRight_mul]
      _ = star ((ηᴴ * (frobeniusLeftAction m x * b)) () ()) := flip _
      _ = star ((ηᴴ * (frobeniusLeftAction m b * x)) () ()) := by rw [unitValue_comm laws std]
      _ = ((frobeniusLeftAction m b * x)ᴴ * η) () () := (flip _).symm
      _ = (xᴴ * frobeniusPointAdjoint m η b) () () := by
          unfold frobeniusPointAdjoint
          rw [conjTranspose_mul, Matrix.mul_assoc]
  ext i u
  have := key (Matrix.of fun k _ => (Pi.single i (1 : ℂ) : X → ℂ) k)
  simpa [Matrix.mul_apply, conjTranspose_apply, Pi.single_apply] using this

end Generic

section Slots

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- Inserting the left unit `P a` is `(P ⊗ₖ 1)` after inserting `a`. -/
theorem insertLeftUnit_mul' {Y : Type} [Fintype Y] [DecidableEq Y] (P : Matrix Y Y ℂ)
    (a : Matrix Y Unit ℂ) :
    insertLeftUnit (P * a) = (P ⊗ₖ (1 : Matrix Y Y ℂ)) * insertLeftUnit a := by
  ext ⟨x, y⟩ z
  simp [insertLeftUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **The compressed unit has squared norm `k`**: the fused unit is the vector of ones (norm the
number of tuples), the fused frame has the standard form, and the regular sector projection `E` is
the left multiplication by `E 1`, so `‖ιᴴ E 1‖² = Tr E = k`. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.unitCol_norm : (R.unitColᴴ * R.unitCol) () () = ((1 : Matrix (Fin k) (Fin k) ℂ)).trace := by
  set E := F.sortProjection sort * F.fQ n with hE
  set J := F.sectorMat sort
  set ιV := J * R.ι with hιV
  set u := physicalCableUnit (C := F.Pt) (n + 2)
  have fr : ιV * ιVᴴ = E := R.fused_range
  have fi : ιVᴴ * ιV = 1 := R.fused_iso
  have hΛQ : F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n :=
    F.fusedRegular_sortProjection n sort
  have Eadj : Eᴴ = E := by
    rw [hE, conjTranspose_mul, show (F.fQ n)ᴴ = F.fQ n from F.fused.regularProjection_adjoint () n,
      F.sortProjection_adjoint, hΛQ]
  have Eidem : E * E = E := by
    rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc (F.fQ n), hΛQ, Matrix.mul_assoc,
      show F.fQ n * F.fQ n = F.fQ n from F.fused.regularProjection_idem () n, ← Matrix.mul_assoc,
      F.sortProjection_idem]
  have left := F.fusedMul_regular_central sort
  rw [F.fusedMul_eq_fD n] at left
  have base0 := physicalCableProduct_specialDaggerFrobenius (n := n) F.fR F.fR_square F.fR_braid
    F.fR_adjoint F.fR_fix F.fR_natural F.fR_flip
  -- the unit column is `ιVᴴ u`
  have hcol : R.unitCol = ιVᴴ * u := by
    ext i z
    rw [show R.unitCol i z = (R.ιᴴ *ᵥ F.frameUnit sort) i from rfl, ← F.sectorMat_unit sort,
      mulVec_mulVec, hιV, conjTranspose_mul]
    simp [mulVec, dotProduct, Matrix.mul_apply, u, physicalCableUnit]
    rfl
  have norm : (R.unitColᴴ * R.unitCol) = uᴴ * (E * u) := by
    rw [hcol, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc ιV, fr]
  -- the standard form of the fused frame
  have unitNorm : (uᴴ * u) () () = (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ).trace := by
    simp [u, physicalCableUnit, Matrix.mul_apply, trace]
  have std := frobeniusUnitValue_eq_leftTrace base0 conjTranspose_one (Matrix.one_mul _)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul u) unitNorm (E * u) (Matrix.one_mul _)
  have LE : frobeniusLeftAction (F.fD n)ᴴ (E * u) = E := by
    unfold frobeniusLeftAction
    rw [insertLeftUnit_mul', ← Matrix.mul_assoc, left, Matrix.mul_assoc, base0.leftUnit,
      Matrix.mul_one]
  rw [norm, std, LE, ← fr, trace_mul_comm, fi]

/-- **The reference has the standard Frobenius form**: its unit functional is the trace of the left
regular representation. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.unitValue_eq_leftTrace (a : Matrix (Fin k) Unit ℂ) :
    (R.unitColᴴ * a) () () = (frobeniusLeftAction (F.compMulOf sort R.ι) a).trace :=
  frobeniusUnitValue_eq_leftTrace R.specialDaggerFrobenius conjTranspose_one (Matrix.one_mul _)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul _) R.unitCol_norm a (Matrix.one_mul a)

/-- **Right multiplications of the reference respect the adjoint.** -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.frobRight_conjTranspose (b : Matrix (Fin k) Unit ℂ) :
    (frobRight (F.compMulOf sort R.ι) b)ᴴ =
      frobRight (F.compMulOf sort R.ι) (frobeniusPointAdjoint (F.compMulOf sort R.ι) R.unitCol b) :=
  Fine.frobRight_conjTranspose R.specialDaggerFrobenius R.unitValue_eq_leftTrace b

end Slots

end SymPlGH.Evaluation.Odd.Fine
