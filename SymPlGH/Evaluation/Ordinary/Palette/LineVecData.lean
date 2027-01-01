module

public import SymPlGH.Evaluation.Ordinary.Palette.LineExtras
public import SymPlGH.Evaluation.Ordinary.LiftVecShift

/-!
# The data of the vector of an extra from a represented vector

Lemmas 17.7 and 17.16 (the coupons are diagrams of the class library up
to known scalars, and every word of total grade zero passes `T^* vec(Q_g)` literally). A nonzero
represented matrix has placed nonzero multiples (`placed_smul_of_rep`), and a nonzero vector has a
normalising scalar (`normScalar`). Hence an extra `m` has the data of its vector (`LiftVecData`)
as soon as its vector `(m ⊗ 1) Ω` is represented in the class library and a generated map `n` pairs
with it, `tr(n* m) ≠ 0` (`liftVecData_of_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Symmetric
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Placement

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- A nonzero multiple of a placed matrix is placed. -/
def placedSmul {a b : ℕ} {A : Matrix (Fin b → Fin n) (Fin a → Fin n) ℂ}
    (F : PlacedRectangular Lib (RingHom.id ℂ) A) {k : ℂ} (hk : k ≠ 0) :
    PlacedRectangular Lib (RingHom.id ℂ) (k • A) where
  table := F.table
  actual := F.actual
  scale := F.scale * k⁻¹
  nonzero := mul_ne_zero F.nonzero (inv_ne_zero hk)
  read := by rw [F.read, smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]

/-- **A nonzero represented matrix has placed nonzero multiples.** -/
theorem placed_smul_of_rep (ok : Palette.LibOK Lib) {X Y : Word Unit}
    {N : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    (h : LibRep Lib N) (hN : N ≠ 0) {k : ℂ} (hk : k ≠ 0) :
    Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (k • N))) := by
  obtain ⟨d, c, rfl⟩ := h
  have hc : c ≠ 0 := fun h0 => hN (by rw [h0, zero_smul])
  obtain ⟨F⟩ := exists_placed_libRead ok.pos ok.conj ok.unit ok.wire d
  have e : rectOf n (k • c • libRead Lib d) = (k * c) • rectOf n ((libAlphabet Lib).read' d) := by
    rw [smul_smul]
    rfl
  rw [e]
  exact ⟨placedSmul F (mul_ne_zero hk hc)⟩

end Placement

section Scalars

variable {ι : Type} [Fintype ι]

/-- The normalising scalar of a nonzero vector. -/
def normScalar (v : ι → ℂ) : ℂ := (((Real.sqrt (∑ x, Complex.normSq (v x)))⁻¹ : ℝ) : ℂ)

/-- The normalizing scalar of a nonzero vector is nonzero. -/
theorem normScalar_ne_zero (v : ι → ℂ) {x : ι} (hx : v x ≠ 0) : normScalar v ≠ 0 := by
  have hν : 0 < ∑ x, Complex.normSq (v x) :=
    lt_of_lt_of_le (Complex.normSq_pos.2 hx)
      (Finset.single_le_sum (f := fun x => Complex.normSq (v x)) (fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ x))
  simp only [normScalar, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact (Real.sqrt_pos.2 hν).ne'

/-- A nonzero vector multiplied by its normalizing scalar is a unit vector. -/
theorem normScalar_norm (v : ι → ℂ) {x : ι} (hx : v x ≠ 0) :
    ∑ y, star (normScalar v * v y) * (normScalar v * v y) = 1 := by
  have hν : 0 < ∑ x, Complex.normSq (v x) :=
    lt_of_lt_of_le (Complex.normSq_pos.2 hx)
      (Finset.single_le_sum (f := fun x => Complex.normSq (v x)) (fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ x))
  have e : ∀ y, star (normScalar v * v y) * (normScalar v * v y) =
      (((Real.sqrt (∑ x, Complex.normSq (v x)))⁻¹ ^ 2 * Complex.normSq (v y) : ℝ) : ℂ) := by
    intro y
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    simp only [normScalar, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [e]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hν.le, inv_mul_cancel₀ hν.ne',
    Complex.ofReal_one]

end Scalars

section Data

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

local notation "F₁" => codeAlphabet (triangleDataOfLift L P.hdiag) (codePK (codeAtomsOf (liftCodeModel L P.frt)))

end Data

end SymPlGH.Evaluation.Ordinary.Palette
