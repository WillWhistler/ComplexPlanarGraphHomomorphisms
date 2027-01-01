module

public import SymPlGH.Problem.Tied.TiedGridCoordinatePullback

/-!
# Reading tie weights with two positive probes

Both tests have positive entries and positive Fourier eigenvalues.
The ratio against the constant one-half test reads the number of
active coordinates in one tie group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube eigenvalue tensor)
open scoped Classical BigOperators

variable {G : Type} {e : ℕ}

/-- Change one tie without introducing a zero entry in any factor. -/
def positiveTieProbe (group : Fin e → G) (g : G) (j : Fin e) : ℝ :=
  if group j = g then 1 / 3 else 1 / 2

/-- Strict parameters give positive eigenvalues. -/
theorem eigenvalue_positive_of_strictParameters
    (ρ : Fin e → ℝ) (lower : ∀ j, 0 ≤ ρ j) (upper : ∀ j, ρ j < 1) (h : Cube e) :
    0 < eigenvalue ρ h := by
  apply Finset.prod_pos
  intro j _
  cases h j
  · simp only [Bool.false_eq_true,ite_false,one_mul]
    linarith [lower j]
  · simp only [ite_true,neg_one_mul]
    linarith [upper j]

/-- A positive tie probe has positive eigenvalues. -/
theorem eigenvalue_positiveTieProbe_positive (group : Fin e → G) (g : G) (h : Cube e) :
    0 < eigenvalue (positiveTieProbe group g) h := by
  apply eigenvalue_positive_of_strictParameters
  · intro j
    by_cases same : group j = g <;> norm_num [positiveTieProbe,same]
  · intro j
    by_cases same : group j = g <;> norm_num [positiveTieProbe,same]

/-- The eigenvalue of the positive tie probe factors through the tie weight of the character. -/
theorem eigenvalue_positiveTieProbe_factor
    (group : Fin e → G) (g : G) (h : Cube e) :
    eigenvalue (positiveTieProbe group g) h =
      eigenvalue (fun _ => 1 / 2) h *
        (8 / 9 : ℝ) ^ (Finset.univ.filter (fun j => group j = g)).card *
        (3 / 2 : ℝ) ^ tieWeight group g h := by
  have each (j : Fin e) :
      1 + (if h j then (-1 : ℝ) else 1) * positiveTieProbe group g j =
        ((1 + (if h j then (-1 : ℝ) else 1) * (1 / 2)) *
          (if group j = g then 8 / 9 else 1)) *
        (if group j = g ∧ h j = true then 3 / 2 else 1) := by
    by_cases same : group j = g <;> cases bit : h j <;> norm_num [positiveTieProbe,same,bit]
  simp only [eigenvalue,each,Finset.prod_mul_distrib]
  congr 1
  · congr 1
    rw [← Finset.prod_filter,Finset.prod_const]
  · unfold tieWeight
    rw [← Finset.prod_filter,Finset.prod_const]

/-- Tie weights agree on a positive tie probe pair. -/
theorem tieWeight_eq_of_positiveTieProbe_pair (group : Fin e → G) (g : G) (h h' : Cube e)
    (baseline : eigenvalue (fun _ => 1 / 2) h = eigenvalue (fun _ => 1 / 2) h')
    (test : eigenvalue (positiveTieProbe group g) h = eigenvalue (positiveTieProbe group g) h') :
    tieWeight group g h = tieWeight group g h' := by
  rw [eigenvalue_positiveTieProbe_factor,eigenvalue_positiveTieProbe_factor,← baseline] at test
  have baselinePositive : 0 < eigenvalue (fun _ => 1 / 2) h :=
    eigenvalue_positive_of_strictParameters _ (by intro; norm_num) (by intro; norm_num) h
  have nonzero : eigenvalue (fun _ => 1 / 2) h *
      (8 / 9 : ℝ) ^ (Finset.univ.filter (fun j => group j = g)).card ≠ 0 := by positivity
  have powers := mul_left_cancel₀ nonzero test
  exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) ≠ 1)) powers

/-- The fixed translation cancels for every real tied probe, including
the baseline with all parameters equal. -/
theorem tiedIsingTensor_of_signedCoordinates
    {d : ℕ} (σ : Cube d ≃ Cube e) (p : Fin d ≃ Fin e) (offset : Cube e)
    (read : ∀ x, σ x = PlanarHom.Boolean.xor offset (fun j => x (p.symm j)))
    (group : Fin e → G) (parameter : G → ℝ) (s t : Cube d) :
    tensor (parameter ∘ group) (σ s) (σ t) = tensor (parameter ∘ group ∘ p) s t :=
  read_tiedGridTable_of_signedCoordinates σ p offset read group (fun _ => (1 : ℝ)) parameter s t

end SymPlGH.TwoSorted
