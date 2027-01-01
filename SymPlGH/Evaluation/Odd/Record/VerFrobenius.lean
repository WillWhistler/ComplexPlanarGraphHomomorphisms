module

public import SymPlGH.Evaluation.Odd.Record.VerLetterCharts
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard
public import SymPlGH.Algebra.SuperStar.Rescale

/-!
# The letter algebra as a finite star superalgebra in the fibre

Lemma 15.16 (the positive bends are standard; `H_Y = End(S_Y)` with
`dim S_Y = d_B`), Lemma 15.17 (the reading of a special Frobenius algebra, the
standardness lemma), Lemma 15.17 (the chart of the algebra of a piece).

The product and the unit of the letter algebra `H_a` on the range `X [a]` of the letter are
`m₀ = cT ≫ lift (mul a)` and `η₀ = lift (unit a)` (`VWord.letterMul`, `VWord.letterUnit`). Under the
Frobenius laws of the letter algebra with loop `d` (`VWord.LetterFrobenius`: associativity, the unit laws,
the Frobenius law, `μ ∘ μ^† = d` and `η^† η = d`) and the dimension `n(X[a]) = d²`, the rescaled pair
`(d^{-1/2} m₀, d^{1/2} η₀)` is special and its unit has squared norm the dimension, so it has a finite
star superalgebra reading (`ofFrobenius`, with the trace property from `trace_of_unitNorm`); its
standardisation is the unscaled reading (`VWord.letterAlgebra_m`, `VWord.letterAlgebra_u`). A unitary
chart of that standard algebra, of the form of `PieceFibre.chart`, is a chart of the letter algebra
(`VWord.letterChart_of_algebraChart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Algebra.SuperStar (vecTensor FinSuperStarAlgebra ofFrobenius)
open SymPlGH.Evaluation.Odd.Selection (opVec)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} (H : CrossingLaws D)

/-- The product of a letter algebra on the range of its letter. -/
def letterMul (a : Fin D.G.pieces) : X H [a] ⊗ X H [a] ⟶ X H [a] :=
  cT H [a] [a] ≫ lift H (ofDiag (.mul a : VDiag D.G [a, a] [a]) : (⟨[a] ++ [a]⟩ : VWord laws D) ⟶ ⟨[a]⟩)

/-- The unit of a letter algebra on the range of its letter. -/
def letterUnit (a : Fin D.G.pieces) : 𝟙_ (Ranges H) ⟶ X H [a] :=
  lift H (ofDiag (.unit a : VDiag D.G [] [a]))

/-- **The Frobenius laws of a letter algebra with loop `d`** (Lemmas 15.17 and 15.16): associativity,
the unit laws and the Frobenius law of the product and unit on the range of the letter, and the loops
`μ ∘ μ^† = d · 1`, `η^† ∘ η = d`. -/
structure LetterFrobenius (a : Fin D.G.pieces) (d : ℝ) : Prop where
  pos : 0 < d
  assoc : (letterMul H a ▷ X H [a]) ≫ letterMul H a =
    (α_ (X H [a]) (X H [a]) (X H [a])).hom ≫ (X H [a] ◁ letterMul H a) ≫ letterMul H a
  unitL : (λ_ (X H [a])).inv ≫ (letterUnit H a ▷ X H [a]) ≫ letterMul H a = 𝟙 _
  unitR : (ρ_ (X H [a])).inv ≫ (X H [a] ◁ letterUnit H a) ≫ letterMul H a = 𝟙 _
  frob : (X H [a] ◁ (rangesDagger H).adjoint (letterMul H a)) ≫ (α_ (X H [a]) (X H [a]) (X H [a])).inv ≫
    (letterMul H a ▷ X H [a]) = letterMul H a ≫ (rangesDagger H).adjoint (letterMul H a)
  loop : (rangesDagger H).adjoint (letterMul H a) ≫ letterMul H a = (d : ℂ) • 𝟙 _
  unitNorm : letterUnit H a ≫ (rangesDagger H).adjoint (letterUnit H a) = (d : ℂ) • 𝟙 _

section Reading

variable {H} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H)) {a : Fin D.G.pieces} {d : ℝ}

/-- The read product of a piece is the coordinates of its product times the concatenation
coordinates. -/
theorem mRead_eq (a : Fin D.G.pieces) : mRead ω a = ω.map (letterMul H a) * ω.J (X H [a]) (X H [a]) := by
  rw [mRead, letterMul, ω.map_comp, Kmat, Matrix.mul_assoc]
  rfl

/-- The read unit of a piece is the unit vector of its unit. -/
theorem uRead_eq (a : Fin D.G.pieces) : uRead ω a = ω.unitVec (letterUnit H a) := rfl

/-- The rescaling factor `d^{-1/2}`. -/
abbrev sc (d : ℝ) : ℝ := (Real.sqrt d)⁻¹

/-- The scale satisfies `sc² d = 1`. -/
theorem sc_sq (hd : 0 < d) : (sc d : ℂ) * (sc d : ℂ) * (d : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sc, ← sq, inv_pow, Real.sq_sqrt hd.le,
    inv_mul_cancel₀ hd.ne']
  simp

/-- The scale times `√d` is one. -/
theorem sc_mul_sqrt (hd : 0 < d) : (sc d : ℂ) * (Real.sqrt d : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, sc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hd).ne']
  simp


/-- The special product `d^{-1/2} m₀`. -/
abbrev mS (a : Fin D.G.pieces) (d : ℝ) : X H [a] ⊗ X H [a] ⟶ X H [a] := (sc d : ℂ) • letterMul H a
/-- The unit `d^{1/2} η₀` of the special product. -/
abbrev uS (a : Fin D.G.pieces) (d : ℝ) : 𝟙_ (Ranges H) ⟶ X H [a] := (Real.sqrt d : ℂ) • letterUnit H a

/-- The adjoint of a real multiple is the real multiple of the adjoint. -/
theorem adjoint_real_smul {A B : Ranges H} (r : ℝ) (f : A ⟶ B) :
    (rangesDagger H).adjoint ((r : ℂ) • f) = (r : ℂ) • (rangesDagger H).adjoint f := by
  rw [map_smulₛₗ, Complex.conj_ofReal]

variable (F : LetterFrobenius H a d)
include F

/-- The scaled product is associative. -/
theorem mS_assoc : (mS (H := H) a d ▷ X H [a]) ≫ mS (H := H) a d =
    (α_ (X H [a]) (X H [a]) (X H [a])).hom ≫ (X H [a] ◁ mS (H := H) a d) ≫ mS (H := H) a d := by
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, F.assoc]

/-- The scaled unit is a left unit for the scaled product. -/
theorem mS_unitL : (λ_ (X H [a])).inv ≫ (uS (H := H) a d ▷ X H [a]) ≫ mS (H := H) a d = 𝟙 _ := by
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, F.unitL, smul_smul]
  rw [sc_mul_sqrt F.pos, one_smul]

/-- The scaled unit is a right unit for the scaled product. -/
theorem mS_unitR : (ρ_ (X H [a])).inv ≫ (X H [a] ◁ uS (H := H) a d) ≫ mS (H := H) a d = 𝟙 _ := by
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, F.unitR, smul_smul]
  rw [sc_mul_sqrt F.pos, one_smul]

/-- The scaled product is special. -/
theorem mS_special : (rangesDagger H).adjoint (mS (H := H) a d) ≫ mS (H := H) a d = 𝟙 _ := by
  rw [adjoint_real_smul, Linear.smul_comp, Linear.comp_smul, F.loop, smul_smul, smul_smul, sc_sq F.pos,
    one_smul]

/-- The scaled product satisfies the Frobenius law. -/
theorem mS_frob : (X H [a] ◁ (rangesDagger H).adjoint (mS (H := H) a d)) ≫
    (α_ (X H [a]) (X H [a]) (X H [a])).inv ≫ (mS (H := H) a d ▷ X H [a]) =
      mS (H := H) a d ≫ (rangesDagger H).adjoint (mS (H := H) a d) := by
  rw [adjoint_real_smul]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, F.frob]

/-- The squared norm of the scaled unit is the dimension. -/
theorem uS_norm (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    uS (H := H) a d ≫ (rangesDagger H).adjoint (uS (H := H) a d) = (ω.n (X H [a]) : ℂ) • 𝟙 _ := by
  rw [adjoint_real_smul, Linear.smul_comp, Linear.comp_smul, F.unitNorm, smul_smul, smul_smul, hdim,
    ← Complex.ofReal_mul, Real.mul_self_sqrt F.pos.le, sq, mul_comm]

/-- **The finite star superalgebra reading of the special letter algebra.** -/
def specialAlgebra (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) : FinSuperStarAlgebra :=
  ofFrobenius (ω.map (mS (H := H) a d) * ω.J (X H [a]) (X H [a])) (ω.unitVec (uS (H := H) a d)) (ω.γ (X H [a]))
    (ω.specialDaggerFrobenius_reading _ _ (mS_assoc F) (mS_unitL F) (mS_unitR F) (mS_special F) (mS_frob F))
    (ω.involution _) (ω.selfAdjoint _) (ω.reading_even _) (ω.reading_unit_even _)
    (ω.trace_of_unitNorm (mS_assoc F) (mS_unitL F) (mS_unitR F) (mS_special F) (mS_frob F) (uS_norm ω F hdim))

/-- **The letter algebra in the fibre, standard** (Lemma 15.17: the positive bends are standard). -/
def letterAlgebra (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) : FinSuperStarAlgebra :=
  (specialAlgebra ω F hdim).standardize

/-- The dimension of the letter algebra is the number of states of the piece. -/
theorem letterAlgebra_N (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    (letterAlgebra ω F hdim).N = nn ω [a] := rfl

/-- The product of the special algebra is the scaled read product. -/
theorem specialAlgebra_m (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    (specialAlgebra ω F hdim).m = (sc d : ℂ) • mRead ω a := by
  change ω.map (mS (H := H) a d) * ω.J (X H [a]) (X H [a]) = _
  rw [map_smul, Matrix.smul_mul, mRead_eq]

/-- The unit of the special algebra is the scaled read unit. -/
theorem specialAlgebra_u (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    (specialAlgebra ω F hdim).u = (Real.sqrt d : ℂ) • uRead ω a := by
  change ω.unitVec (uS (H := H) a d) = _
  funext k
  simp [UnitarySuperFibre.unitVec, uRead_eq]

/-- The standard scale of the special algebra is `sc d`. -/
theorem specialAlgebra_scale (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    (specialAlgebra ω F hdim).standardScale = sc d := by
  have hd := F.pos
  have hN : ((specialAlgebra ω F hdim).N : ℝ) = d ^ 2 := by
    change ((ω.n (X H [a]) : ℕ) : ℝ) = d ^ 2
    exact_mod_cast hdim
  have hsum : (∑ i, ‖(specialAlgebra ω F hdim).u i‖ ^ 2 : ℝ) = d ^ 2 := by
    have h1 := (specialAlgebra ω F hdim).τ_u_eq
    have h2 : (specialAlgebra ω F hdim).τ (specialAlgebra ω F hdim).u = (ω.n (X H [a]) : ℂ) :=
      ω.unitNorm_reading _ (uS_norm ω F hdim)
    rw [h2, hdim] at h1
    exact_mod_cast h1.symm
  have hN0 : (specialAlgebra ω F hdim).N ≠ 0 := by
    intro h0
    rw [h0] at hN
    have : (0 : ℝ) < d ^ 2 := by positivity
    simp at hN
    linarith
  unfold FinSuperStarAlgebra.standardScale
  simp only [hN0, ↓reduceIte]
  rw [hN, hsum, Real.sqrt_sq hd.le, sc, ← Real.sqrt_inv]
  congr 1
  field_simp

/-- The product of the letter algebra is the read product. -/
theorem letterAlgebra_m (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    (letterAlgebra ω F hdim).m = mRead ω a := by
  change ((((specialAlgebra ω F hdim).standardScale : ℝ) : ℂ)⁻¹) • (specialAlgebra ω F hdim).m = _
  have hne : ((sc d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr F.pos).ne')
  rw [specialAlgebra_scale, specialAlgebra_m]
  exact inv_smul_smul₀ hne _

/-- The unit of the letter algebra is the read unit. -/
theorem letterAlgebra_u (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    (letterAlgebra ω F hdim).u = uRead ω a := by
  change (((specialAlgebra ω F hdim).standardScale : ℝ) : ℂ) • (specialAlgebra ω F hdim).u = _
  rw [specialAlgebra_scale, specialAlgebra_u]
  exact (smul_smul _ _ _).trans ((congrArg (· • uRead ω a) (sc_mul_sqrt F.pos)).trans (one_smul _ _))

/-- The involution of the letter algebra is the involution of the piece. -/
theorem letterAlgebra_γ (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2) :
    (letterAlgebra ω F hdim).γ = ω.γ (X H [a]) := rfl

end Reading

end VWord

end SymPlGH.Evaluation.Odd.Record
