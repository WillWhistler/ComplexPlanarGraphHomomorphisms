module

public import SymPlGH.Problem.GridWalshKernel

/-!
# Walsh spectrum of the windowed character mixture

A strict Ising factor gives a positive Walsh coefficient at every
character. Multiplying by an outer product of one character
translates that spectrum. Positive sums retain positivity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean
open scoped Classical BigOperators Matrix

variable {d : ℕ} {A : Type}

/-- The real mixture of grid characters. -/
def realGridCharacterMixture
    (active : Finset A) (mass : A → ℝ) (h : A → Cube d) : Matrix (Cube d) (Cube d) ℝ :=
  fun s t => ∑ a ∈ active, mass a * character (h a) s * character (h a) t

/-- The windowed Walsh spectrum at `b`. -/
def windowedGridSpectrum (ρ : Fin d → ℝ)
    (active : Finset A) (mass : A → ℝ) (h : A → Cube d) (b : Cube d) : ℝ :=
  ∑ a ∈ active, mass a * eigenvalue ρ (xor (h a) b)

/-- The windowed grid mixture is a Walsh grid kernel. -/
theorem windowedGridMixture_eq_walshGridKernel (ρ : Fin d → ℝ)
    (active : Finset A) (mass : A → ℝ) (h : A → Cube d) :
    (realGridCharacterMixture active mass h ⊙ Matrix.of (tensor ρ)) =
      walshGridKernel (windowedGridSpectrum ρ active mass h) := by
  apply eq_walshGridKernel_of_mul_walshMatrix
  ext x b
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  change (∑ y : Cube d, (∑ a ∈ active, mass a * character (h a) x * character (h a) y) *
    tensor ρ x y * character y b) = character x b * windowedGridSpectrum ρ active mass h b
  rw [character_symm x b]
  calc
    _ = ∑ a ∈ active, (mass a * character (h a) x) *
          ∑ y, tensor ρ x y * (character (h a) y * character b y) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro y _
        rw [character_symm y b]
        ring
    _ = character b x * windowedGridSpectrum ρ active mass h b := by
        have fold (a : A) :
            (∑ y, tensor ρ x y * (character (h a) y * character b y)) =
              eigenvalue ρ (xor (h a) b) * character (xor (h a) b) x := by
          simp only [character_mul,tensor_character]
        have matchSign (a : A) : character (h a) x * character (xor (h a) b) x = character b x := by
          rw [← character_mul,← mul_assoc,character_mul_self,one_mul]
        simp only [fold,windowedGridSpectrum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = (mass a * eigenvalue ρ (xor (h a) b)) *
                (character (h a) x * character (xor (h a) b) x) := by ring
          _ = _ := by rw [matchSign,mul_comm]

/-- The windowed grid spectrum is positive. -/
theorem windowedGridSpectrum_positive (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (active : Finset A) (nonempty : active.Nonempty) (mass : A → ℝ) (live : ∀ a ∈ active, 0 < mass a)
    (h : A → Cube d) (b : Cube d) : 0 < windowedGridSpectrum ρ active mass h b := by
  apply Finset.sum_pos _ nonempty
  intro a ma
  exact mul_pos (live a ma) (eigenvalue_pos (fun j => (strict j).1) (fun j => (strict j).2) _)

end SymPlGH.TwoSorted
