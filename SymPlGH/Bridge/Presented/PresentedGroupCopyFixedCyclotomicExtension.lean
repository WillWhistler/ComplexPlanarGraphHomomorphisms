module

public import SymPlGH.Statement.FiniteComplexFamilyExtension
public import SymPlGH.Core.Finite.FiniteRationalPhaseNormalization
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.Challenge.ChallengeFramedEvaluator
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# One fixed exact field containing a prescribed root of unity

The group-copy evaluator's modulus is fixed by its palette. Its
primitive root can therefore be adjoined once to the exact field
presentation, preserving the old palette and denotation. This
resolves the algebraic existence of the root; a consumer still has
to transport its costed source packet to the extended presentation.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge

/-- Any positive fixed modulus has a primitive root in one exact
extension of the presented coefficient field. The old palette and
its complex denotation are preserved through the embedding. -/
theorem Presentation.exists_extension_for_primitive_root
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (hmodulus : 0 < modulus) :
    ∃ (R : Presentation d)
      (old : P.K →ₐ[ℚ] R.K)
      (root : R.K),
      IsPrimitiveRoot root modulus ∧
      IsPrimitiveRoot
        (qbarComplexEmbedding (R.intoQbar root))
        modulus ∧
      (∀ x, R.intoQbar (old x) = P.intoQbar x) ∧
      R.palette = P.palette.map old.toRingHom ∧
      R.denotation = P.denotation := by
  let ζ : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I / modulus)
  have hζ : IsPrimitiveRoot ζ modulus := by
    simpa [ζ] using
      Complex.isPrimitiveRoot_exp modulus hmodulus.ne'
  have hζfinite : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨modulus, hmodulus, hζ.pow_eq_one⟩
  have hζalgebraic : IsAlgebraic ℚ ζ :=
    isAlgebraic_of_finiteOrderComplex ζ hζfinite
  obtain ⟨R, old, lifted,
      hold, hvalues, hpalette, hdenotation⟩ :=
    P.exists_extension_for_finite_complex_family
      (A := Fin 1) (fun _ => ζ)
      (by intro _; exact hζalgebraic)
  let root : R.K := lifted 0
  let complexEmbedding : R.K →+* ℂ :=
    qbarComplexEmbedding.comp R.intoQbar
  have hrootImage : complexEmbedding root = ζ := by
    exact hvalues 0
  have hrootPrimitiveImage :
      IsPrimitiveRoot (complexEmbedding root)
        modulus := by
    simpa only [hrootImage] using hζ
  have hrootPrimitive :
      IsPrimitiveRoot root modulus :=
    hrootPrimitiveImage.of_map_of_injective
      complexEmbedding.injective
  exact ⟨R, old, root, hrootPrimitive,
    hrootPrimitiveImage, hold,
    hpalette, hdenotation⟩

end SymPlGH.Statement

namespace SymPlGH.Bridge

open SymPlGH.Statement

end SymPlGH.Bridge
