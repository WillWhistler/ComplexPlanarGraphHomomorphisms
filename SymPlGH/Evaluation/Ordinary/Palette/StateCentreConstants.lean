module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints
public import SymPlGH.Evaluation.Ordinary.Record.PhysAlgebraic

/-!
# The constants of the normalized block points

Lemmas 17.19 and 17.27 (the reciprocal factor is kept if a different normalization is used). The
read unit against a normalized block point is a multiple of the identity
(`unitReadA_centrePt`); the pinned grade reader at an opened point is the inverse of a nonzero scale times the scaled
pin (`pinned_eq_smul_pin`); and the constants of the records assembly built from square roots of natural numbers are
algebraic (`sqrtNat_mem_algNum`, `centreConst_mem_algNum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening
open SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-! ## Algebraic constants -/

/-- The square root of a natural number is algebraic. -/
theorem sqrtNat_mem_algNum (n : ℕ) : ((Real.sqrt n : ℝ) : ℂ) ∈ algNum :=
  SymPlGH.Evaluation.Ordinary.TypedRecord.sqrt_mem_algNum (Nat.cast_nonneg n)
    (by exact_mod_cast SymPlGH.Evaluation.Ordinary.TypedRecord.natCast_mem_algNum n)

/-- **The constant of the read unit against the normalized block points is algebraic**: `star (s̄ (D^(-1/2) D))` for
square roots `s` of natural numbers. -/
theorem centreConst_mem_algNum (m Dk : ℕ) :
    star (star ((Real.sqrt m : ℝ) : ℂ) * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) ∈ algNum := by
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, map_natCast]
  exact mul_mem (sqrtNat_mem_algNum m) (mul_mem (inv_mem (sqrtNat_mem_algNum Dk))
    (SymPlGH.Evaluation.Ordinary.TypedRecord.natCast_mem_algNum Dk))

section CentreOps

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {k : ℕ}
  {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {Dk : ℕ}
  (hk : ∀ l, Zb.k l = Dk)

include hunit hk in
/-- **The read unit against a normalized block point** is `star (s̄ D^(1/2))` times the identity. -/
theorem unitReadA_centrePt (hsN : sN ≠ 0) (i : Fin Zb.r) :
    unitReadA P words R ≫ d.adjoint (centrePt u (Zb.z i) Dk) =
      star (star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) • 𝟙 _ := by
  have h := centrePt_counit (R := R) (hunit := hunit) (laws := laws) (hn := hn) (Zb := Zb) (hk := hk) hsN i
  have hU : d.adjoint (unitReadA P words R) = d.adjoint (R.G (stateUnitA P words)) ≫ R.e₀.hom := by
    rw [unitReadA, d.adjoint_comp, ← R.e₀_unitary, d.adjoint_adjoint]
  rw [← d.adjoint_adjoint (unitReadA P words R), ← d.adjoint_comp, hU, ← Category.assoc, h, Linear.smul_comp,
    Iso.inv_hom_id, adjoint_smul_eq, d.adjoint_id, starRingEnd_apply]

end CentreOps

section Pinned

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {D : ℕ}
  (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D)

/-- **The pinned grade reader is the inverse scale times the scaled pin**, for a nonzero scale. -/
theorem pinned_eq_smul_pin {c : ℂ} (hc : c ≠ 0) (t : Fin D) :
    R.pinned O (stateReadA P words) t = c⁻¹ • (c • statePinA P words R O t) := by
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact (Category.assoc _ _ _).symm

end Pinned

end SymPlGH.Evaluation.Ordinary.Palette
