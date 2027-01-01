module

public import SymPlGH.Problem.ClassDecoderEnvelope
public import SymPlGH.Problem.Cyclic.CyclicUnitaryNormalization

/-!
# Exact coefficients of the neutralized field decoder

The square-class inclusion contributes the inverse square phase.
The charged field-class inclusion contributes its current phase.
Coordinate multiplication places their product on the physical shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Matrix Classical

variable {C J A K : Type*} [DecidableEq J] [DecidableEq A] [Field K]

/-- The neutralized decoder after coordinate multiplication. The
square-class inclusion's width has cancelled against the prefactor. -/
def neutralizedFieldDecoder (squareClass : C → J) (fieldClass : C → A)
    (inverseSquarePhase fieldPhase : C → K) (fieldRoot : K) : Matrix C (J × A) K :=
  classDecoder (fun y => (squareClass y,fieldClass y))
    (fun y => fieldRoot⁻¹ * (inverseSquarePhase y * fieldPhase y))

/-- Mapping the neutralized field decoder by `e` gives the decoder built from the images under `e`
    of its phases and root. -/
theorem neutralizedFieldDecoder_embed
    (e : K →+* ℂ) (squareClass : C → J) (fieldClass : C → A)
    (inverseSquarePhase fieldPhase : C → K) (fieldRoot : K) :
    (neutralizedFieldDecoder squareClass fieldClass inverseSquarePhase fieldPhase fieldRoot).map e =
      neutralizedFieldDecoder squareClass fieldClass (e ∘ inverseSquarePhase) (e ∘ fieldPhase) (e fieldRoot) := by
  ext y a
  simp only [Matrix.map_apply, neutralizedFieldDecoder, classDecoder]
  split_ifs <;> simp only [map_mul,map_inv₀,map_zero,Function.comp_apply]

variable [Fintype J] [Fintype A]

/-- The algebraic-coefficient decoder has one square-class and one
field-class test in its physical Gram, at common diagonal width
reciprocal. The phase factor is the outer product of unit coefficients. -/
theorem neutralizedFieldDecoder_gram
    (e : K →+* ℂ) (squareClass : C → J) (fieldClass : C → A)
    (inverseSquarePhase fieldPhase : C → K) (fieldRoot : K) (width : ℕ)
    (positive : 0 < width) (rootRead : e fieldRoot = (Real.sqrt (width : ℝ) : ℂ))
    (squareUnit : ∀ y, e (inverseSquarePhase y) * star (e (inverseSquarePhase y)) = 1)
    (fieldUnit : ∀ y, e (fieldPhase y) * star (e (fieldPhase y)) = 1) :
    let D := (neutralizedFieldDecoder squareClass fieldClass inverseSquarePhase fieldPhase fieldRoot).map e
    ∃ phase : C → C → ℂ,
      (∀ y z, ‖phase y z‖ = 1) ∧ (∀ y, phase y y = 1) ∧
      ∀ y z, (D * Dᴴ) y z =
        if squareClass y = squareClass z ∧ fieldClass y = fieldClass z then
          (width : ℂ)⁻¹ * phase y z else 0 := by
  let u (y : C) := e (inverseSquarePhase y) * e (fieldPhase y)
  have unit (y : C) : u y * star (u y) = 1 := by
    unfold u
    rw [star_mul]
    calc
      _ = (e (inverseSquarePhase y) * star (e (inverseSquarePhase y))) *
          (e (fieldPhase y) * star (e (fieldPhase y))) := by ring
      _ = _ := by rw [squareUnit,fieldUnit,one_mul]
  have norm (y : C) : ‖u y‖ = 1 := by
    have read := congrArg norm (unit y)
    rw [norm_mul, norm_star, norm_one] at read
    nlinarith [norm_nonneg (u y)]
  have rootNorm : star (e fieldRoot) = e fieldRoot := by
    rw [rootRead]
    exact Complex.conj_ofReal _
  have rootSq : e fieldRoot ^ 2 = (width : ℂ) := by
    rw [rootRead, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_pos.mpr positive).le, Complex.ofReal_natCast]
  refine ⟨fun y z => u y * star (u z), ?_, unit, ?_⟩
  · intro y z
    rw [norm_mul,norm_star,norm,norm,one_mul]
  · intro y z
    rw [neutralizedFieldDecoder_embed, neutralizedFieldDecoder, classDecoder_gram_apply]
    simp only [Prod.mk.injEq]
    split_ifs
    · change ((e fieldRoot)⁻¹ * u y) * star ((e fieldRoot)⁻¹ * u z) =
        (width : ℂ)⁻¹ * (u y * star (u z))
      rw [star_mul, star_inv₀, rootNorm, ← rootSq, ← inv_pow, pow_two]
      ring
    · rfl

end SymPlGH.Envelope
