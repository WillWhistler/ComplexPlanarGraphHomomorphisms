module

public import SymPlGH.Problem.ComplexMomentInterpolation
public import PlanarHom.Boolean

/-!
# Moment amplitude equations from squared modulus rigidity

Independent real and imaginary inputs recover all ordered products of
amplitude coefficients. The zero-displacement fibre gives the signed
moment itself. Its nonzero common squared norm then gives the scalar
translation equation at each other amplitude.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube xor)
open scoped BigOperators Classical

variable {d : ℕ} {K : Type} [Field K]

/-- Constancy of the sampled squared modulus gives one proportionality
equation per amplitude. The resulting scalar is taken in the original
exact field of the moment coefficients. -/
theorem cubeMoment_amplitudeEquations_of_complexGrid
    {B : Type} [Fintype B] (amplitude : Cube d → B)
    (power : B → ℕ) (separate : Function.Injective power)
    (phase E : Cube d → K) (m : ℕ) (embed : K →+* ℂ)
    (zeroFibre : ∀ v, amplitude v = amplitude (fun _ => false) ↔ v = (fun _ => false))
    (phaseZero : phase (fun _ => false) = 1)
    (ref : Cube d) (refLive : E ref ≠ 0)
    (re im : Set ℝ) (hre : re.Infinite) (him : im.Infinite)
    (grid : ∀ x ∈ re, ∀ y ∈ im, ∀ s : Cube d,
      let z := (x : ℂ) + Complex.I * (y : ℂ)
      Complex.normSq (∑ v : Cube d, embed (phase v ^ m * E (xor s v)) * z ^ power (amplitude v)) =
        Complex.normSq (∑ v : Cube d, embed (phase v ^ m * E (xor ref v)) * z ^ power (amplitude v))) :
    (∀ s : Cube d, Complex.normSq (embed (E s)) = Complex.normSq (embed (E ref))) ∧
      ∀ b : B, ∃ c : K, ∀ s : Cube d,
        (∑ v ∈ Finset.univ.filter (fun v => amplitude v = b), phase v ^ m * E (xor s v)) =
          c * E s := by
  let coeff (s : Cube d) (b : B) :=
    ∑ v ∈ Finset.univ.filter (fun v => amplitude v = b), phase v ^ m * E (xor s v)
  have group (s : Cube d) (z : ℂ) :
      (∑ v : Cube d, embed (phase v ^ m * E (xor s v)) * z ^ power (amplitude v)) =
        ∑ b : B, embed (coeff s b) * z ^ power b := by
    let term (v : Cube d) := embed (phase v ^ m * E (xor s v)) * z ^ power (amplitude v)
    have h := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := amplitude)
      (fun v _ => Finset.mem_univ (amplitude v)) term
    rw [← h]
    apply Finset.sum_congr rfl
    intro b _
    unfold coeff
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have hb := (Finset.mem_filter.mp hv).2
    simp only [term, hb]
  let zero : Cube d := fun _ => false
  let b₀ := amplitude zero
  have base (s : Cube d) : coeff s b₀ = E s := by
    have single : Finset.univ.filter (fun v => amplitude v = b₀) = {zero} := by
      ext v
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using zeroFibre v
    have self : xor s zero = s := by
      funext i
      simp [PlanarHom.Boolean.xor, zero]
    unfold coeff
    rw [single, Finset.sum_singleton, phaseZero, one_pow, one_mul, self]
  have products (s : Cube d) (b c : B) :
      embed (coeff s b) * star (embed (coeff s c)) =
        embed (coeff ref b) * star (embed (coeff ref c)) := by
    apply normProduct_coefficients_eq_of_complexGrid power separate
      (embed ∘ coeff s) (embed ∘ coeff ref) re im hre him
    intro x hx y hy
    have hs := grid x hx y hy s
    dsimp only at hs ⊢
    simp only [Function.comp_apply, Complex.star_def, Complex.mul_conj]
    rw [group, group] at hs
    exact congrArg Complex.ofReal hs
  have norm (s : Cube d) : Complex.normSq (embed (E s)) = Complex.normSq (embed (E ref)) := by
    apply Complex.ofReal_injective
    simpa only [base, Complex.star_def, Complex.mul_conj] using products s b₀ b₀
  refine ⟨norm, fun b => ⟨coeff ref b / E ref, fun s => ?_⟩⟩
  have nonzero (s : Cube d) : embed (E s) ≠ 0 := by
    intro hs
    have h := norm s
    rw [hs, map_zero] at h
    exact refLive (embed.injective ((Complex.normSq_eq_zero.mp h.symm).trans (map_zero _).symm))
  have first : embed (coeff s b) * star (embed (E s)) =
      embed (coeff ref b) * star (embed (E ref)) := by
    simpa only [base] using products s b b₀
  have second : embed (E ref) * star (embed (E ref)) =
      embed (E s) * star (embed (E s)) := by
    simpa only [base] using (products s b₀ b₀).symm
  have cross : coeff s b * E ref = coeff ref b * E s := by
    apply embed.injective
    simp only [map_mul]
    apply mul_right_cancel₀ (star_ne_zero.mpr (nonzero s))
    calc
      _ = (embed (coeff s b) * star (embed (E s))) * embed (E ref) := by ring
      _ = embed (coeff ref b) * (embed (E ref) * star (embed (E ref))) := by rw [first]; ring
      _ = _ := by rw [second]; ring
  exact ((eq_div_iff_mul_eq refLive).mpr cross).trans (by ring)

end SymPlGH.TwoSorted
