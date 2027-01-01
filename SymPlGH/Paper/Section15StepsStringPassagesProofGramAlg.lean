module

public import SymPlGH.Paper.Section15StepsStringPassagesProofCutRows

/-!
# Section 15.11, Lemma 15.38 (7f): the input Gram of the gluing map, the algebra (35c)

For `Θ = d R F G C` with commuting Hermitian `R, F, G` (the cut of the string and the cuts at the two
junctions; `F`, `G` idempotent), `d^* d = E₁ E₂` (the raw tests at the two junctions), `F E₁ F = λ K₁ F` and
`G E₂ G = λ K₂ G` (the cuts compress a raw test to `λ` times the fine test), the commutations of the
tests with the cuts, `C P = R F G C`, `C^* C = B₁₂ B₂₃` and the slide `K₁ K₂ C = C K₁' K₂'` of the fine
tests through the concatenations, the Gram matrix is `Θ^* Θ = λ² P B₁₂ B₂₃ K₁' K₂' P`.

* `gluing_gram_of`: this identity of matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {O T U : Type} [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

theorem swap_mul_mul {V : Type} {A B : Matrix T T ℂ} (h : A * B = B * A) (X : Matrix T V ℂ) :
    A * (B * X) = B * (A * X) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- **(35c), the algebra**: `Θ^* Θ = λ² P B₁₂ B₂₃ K₁' K₂' P`. -/
theorem gluing_gram_of (lam : ℂ) (Th : Matrix O U ℂ) (d : Matrix O T ℂ) (R F G E1 E2 K1 K2 : Matrix T T ℂ)
    (C : Matrix T U ℂ) (Pc B12 B23 K1s K2s : Matrix U U ℂ)
    (hTh : Th = d * R * F * G * C) (hdd : dᴴ * d = E1 * E2)
    (hRh : Rᴴ = R) (hFh : Fᴴ = F) (hGh : Gᴴ = G) (hPh : Pcᴴ = Pc)
    (hFF : F * F = F) (hGG : G * G = G)
    (hRF : R * F = F * R) (hRG : R * G = G * R) (hFG : F * G = G * F)
    (hFK1 : F * K1 = K1 * F) (hFK2 : F * K2 = K2 * F) (hGK1 : G * K1 = K1 * G) (hGK2 : G * K2 = K2 * G)
    (hFE2 : F * E2 = E2 * F)
    (hFEF : F * E1 * F = lam • (K1 * F)) (hGEG : G * E2 * G = lam • (K2 * G))
    (hCP : C * Pc = R * F * G * C) (hCC : Cᴴ * C = B12 * B23) (hslide : K1 * K2 * C = C * K1s * K2s) :
    Thᴴ * Th = lam ^ 2 • (Pc * B12 * B23 * K1s * K2s * Pc) := by
  have hFEF' : ∀ {V : Type} (X : Matrix T V ℂ), F * (E1 * (F * X)) = lam • (K1 * (F * X)) := by
    intro V X
    have := congrArg (· * X) hFEF
    simpa only [Matrix.smul_mul, Matrix.mul_assoc] using this
  have hGEG' : ∀ {V : Type} (X : Matrix T V ℂ), G * (E2 * (G * X)) = lam • (K2 * (G * X)) := by
    intro V X
    have := congrArg (· * X) hGEG
    simpa only [Matrix.smul_mul, Matrix.mul_assoc] using this
  -- the middle
  have hRFG' : R * (F * G) = F * (G * R) := by
    rw [← Matrix.mul_assoc, hRF, Matrix.mul_assoc, hRG]
  have hL : G * (F * (R * (E1 * (E2 * (R * (F * G)))))) = lam ^ 2 • (R * (K1 * (K2 * (R * (F * G))))) := by
    rw [swap_mul_mul hRF.symm, swap_mul_mul hRG.symm, hRFG', swap_mul_mul hFE2.symm, hFEF', Matrix.mul_smul,
      Matrix.mul_smul, swap_mul_mul hGK1, swap_mul_mul hFG.symm, hGEG', Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, ← pow_two, swap_mul_mul hFK2, ← hRFG']
  have hRside : R * (F * (G * (K1 * (K2 * (R * (F * G)))))) = R * (K1 * (K2 * (R * (F * G)))) := by
    rw [swap_mul_mul hGK1, swap_mul_mul hFK1, swap_mul_mul hGK2, swap_mul_mul hFK2,
      swap_mul_mul hRG.symm, swap_mul_mul hRF.symm, swap_mul_mul hFG.symm, ← Matrix.mul_assoc F F, hFF, hGG]
  have hmid : G * F * R * (E1 * E2) * R * F * G = lam ^ 2 • (R * F * G * (K1 * K2) * (R * F * G)) := by
    have e1 : G * F * R * (E1 * E2) * R * F * G = G * (F * (R * (E1 * (E2 * (R * (F * G)))))) := by
      simp only [Matrix.mul_assoc]
    have e2 : R * F * G * (K1 * K2) * (R * F * G) = R * (F * (G * (K1 * (K2 * (R * (F * G)))))) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, hL, hRside]
  have hRFGh : (R * F * G)ᴴ = G * F * R := by
    rw [conjTranspose_mul, conjTranspose_mul, hRh, hFh, hGh, Matrix.mul_assoc]
  calc Thᴴ * Th = Cᴴ * (G * F * R * (dᴴ * d) * R * F * G) * C := by
        rw [hTh]
        simp only [conjTranspose_mul, hRh, hFh, hGh, Matrix.mul_assoc]
    _ = lam ^ 2 • ((R * F * G * C)ᴴ * (K1 * K2) * (R * F * G * C)) := by
        have hGFR : G * F * R = R * F * G := by
          rw [Matrix.mul_assoc, ← hRF, ← Matrix.mul_assoc, ← hRG, Matrix.mul_assoc, ← hFG, Matrix.mul_assoc]
        rw [hdd, hmid, conjTranspose_mul, hRFGh, hGFR]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = lam ^ 2 • (Pc * Cᴴ * (K1 * K2 * C) * Pc) := by
        rw [← hCP, conjTranspose_mul, hPh]
        simp only [Matrix.mul_assoc]
    _ = lam ^ 2 • (Pc * B12 * B23 * K1s * K2s * Pc) := by
        rw [hslide]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc Pc Cᴴ C, hCC]
        simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
