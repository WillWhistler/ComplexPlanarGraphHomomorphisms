module

public import SymPlGH.Problem.CrossCharacterFiniteQuery
public import SymPlGH.Problem.TypedIncidenceFiniteQuery
public import SymPlGH.Problem.PrimeIsingTypedSideTables
public import SymPlGH.Problem.PrimeAmplitudeAdjunction

/-!
# Ising core normalization at arbitrary Laurent parameters

An inverse amplitude on each declared shore removes the level
weights of the Laurent interaction. Each removed factor is
implemented by an existing typed mark at its edge incidence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH
open SymPlGH.Reduction.Exact

variable {K J : Type} [Field K] [Fintype J]
variable {l r k₁ k₂ d : ℕ}

/-- The normalized interaction retains only the bit factors. -/
def crossIsingKernel (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (β : Fin d → J → Multiplicative ℤ) (z : J → Kˣ) : Fin l → Fin r → K :=
  fun x y => ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else laurentValue z (β i)

/-- A field gauge given by independent values on the two shores. -/
abbrev shoreGauge (a : Fin l → K) (b : Fin r → K) : Fin (l + r) → K :=
  Fin.addCases a b

/-- The inverse of each amplitude, evaluated on its original shore. -/
def inverseLaurentShoreGauge (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (z : J → Kˣ) : Fin (l + r) → K :=
  shoreGauge
    (fun x => (laurentValue z (α (eL x).1))⁻¹)
    (fun y => (laurentValue z (δ (eR y).1))⁻¹)

/-- The laurent value is nonzero. -/
theorem laurentValue_ne_zero (z : J → Kˣ) (v : J → Multiplicative ℤ) :
    laurentValue z v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (z j).ne_zero)

/-- The Laurent value at the pointwise inverse of `z` is the inverse of the Laurent value at `z`. -/
theorem laurentValue_inv (z : J → Kˣ) (v : J → Multiplicative ℤ) :
    laurentValue (fun j => (z j)⁻¹) v = (laurentValue z v)⁻¹ :=
  laurentAmplitude_inverse v z

variable (P : Presentation l r) (hzero : ∀ x y, P.block x y ≠ 0)
variable (data : CrossGeneratorData P J)
variable (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
variable (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
variable (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
variable (β : Fin d → J → Multiplicative ℤ)
variable (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
  α (eL x).1 * δ (eR y).1 *
  ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else β i)

include chart in
/-- The same exponent chart gives the same factorization at every
fixed nonzero generator tuple. -/
theorem crossLaurent_eq_amplitude_mul_kernel (z : J → P.field.Kˣ)
    (x : Fin l) (y : Fin r) :
    laurentValue z (data.exponent (crossEntryGroup P hzero x y)) =
      laurentValue z (α (eL x).1) * laurentValue z (δ (eR y).1) *
        crossIsingKernel eL eR β z x y := by
  let χ := (Units.coeHom P.field.K).comp (phaseExponentReplacementHom
    (1 : (J → Multiplicative ℤ) →* P.field.Kˣ) (MonoidHom.id _) z)
  have hχ (v : J → Multiplicative ℤ) : χ v = laurentValue z v := by
    simp [χ, phaseExponentReplacementHom_val, laurentValue]
  simp only [crossIsingKernel, ← hχ, chart, map_mul, map_prod, apply_ite, map_one]

include chart in
/-- Inverse gauges on the two shores recover the normalized
interaction on the full symmetric block alphabet. -/
theorem inverseLaurentGauge_eq_crossIsingKernel (z : J → P.field.Kˣ) :
    PlanarHom.EndpointUnaryDecoration.decorated
      (crossLaurentInteraction P hzero data z) (inverseLaurentShoreGauge eL eR α δ z) =
      symmetricBlock (crossIsingKernel eL eR β z) := by
  have hCross (x : Fin l) (y : Fin r) :
      (laurentValue z (α (eL x).1))⁻¹ *
        laurentValue z (data.exponent (crossEntryGroup P hzero x y)) *
        (laurentValue z (δ (eR y).1))⁻¹ = crossIsingKernel eL eR β z x y := by
    rw [crossLaurent_eq_amplitude_mul_kernel P hzero data eL eR α δ β chart z x y]
    let a := laurentValue z (α (eL x).1)
    let b := laurentValue z (δ (eR y).1)
    let k := crossIsingKernel eL eR β z x y
    calc
      _ = (a⁻¹ * a) * (b * b⁻¹) * k := by dsimp only [a, b, k]; ac_rfl
      _ = k := by
        rw [inv_mul_cancel₀ (laurentValue_ne_zero z _),
          mul_inv_cancel₀ (laurentValue_ne_zero z _), one_mul, one_mul]
  funext a b
  refine Fin.addCases ?_ ?_ a <;> clear a
  · intro x
    refine Fin.addCases ?_ ?_ b
    · intro y
      simp [PlanarHom.EndpointUnaryDecoration.decorated, crossLaurentInteraction]
    · intro y
      simpa only [PlanarHom.EndpointUnaryDecoration.decorated, crossLaurentInteraction,
        inverseLaurentShoreGauge, shoreGauge, Fin.addCases_left, Fin.addCases_right,
        symmetricBlock_left_right] using hCross x y
  · intro x
    refine Fin.addCases ?_ ?_ b
    · intro y
      simp only [PlanarHom.EndpointUnaryDecoration.decorated, crossLaurentInteraction,
        inverseLaurentShoreGauge, shoreGauge, Fin.addCases_left, Fin.addCases_right,
        symmetricBlock_right_left]
      convert hCross y x using 1
      ac_rfl
    · intro y
      simp [PlanarHom.EndpointUnaryDecoration.decorated, crossLaurentInteraction]

include chart in
/-- Normalize one Laurent binary label by its already supplied
inverse amplitude marks. The query keeps the original graph and
every companion label, and the placement condition is checked
separately at both endpoints. -/
def crossIsingKernelAppendStructuredFiniteQuery
    {b u : ℕ} (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K)
    (U : Fin u → Fin (l + r) → P.field.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (old : Fin b) (select : Fin 2 → Fin u) (z : J → P.field.Kˣ)
    (hOld : M old = crossLaurentInteraction P hzero data z)
    (hT : ∀ tag, T (select tag) tag)
    (hU : ∀ tag c, c ∈ crossDomains l r tag →
      U (select tag) c = inverseLaurentShoreGauge eL eR α δ z c) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (symmetricBlock (crossIsingKernel eL eR β z)))
          (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val) := by
  have q := SymPlGH.TypedIncidence.appendStructuredFiniteQuery P.field.planarHomBasis
    M U (crossDomains l r) (fun _ => 1) (inverseLaurentShoreGauge eL eR α δ z)
    B T old select hT hU
  have normalized :
      PlanarHom.EndpointUnaryDecoration.decorated (M old) (inverseLaurentShoreGauge eL eR α δ z) =
        symmetricBlock (crossIsingKernel eL eR β z) := by
    rw [hOld]
    exact inverseLaurentGauge_eq_crossIsingKernel P hzero data eL eR α δ β chart z
  rw [normalized] at q
  exact q

end SymPlGH.TwoSorted
