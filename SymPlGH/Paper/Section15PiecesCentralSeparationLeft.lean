module

public import SymPlGH.Paper.Section15PiecesRangeProjection
public import SymPlGH.Paper.Section15PiecesRegularCentre

/-!
# Recovering a central cut from vanishing of left module maps

For Lemma 15.72(i), the left action is regular on the first factor. A projection commuting
with its commutant acts trivially on the second factor, so the central projection can be
read off directly on the regular space.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Classical Kronecker Matrix

variable {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]

private theorem commutes_second_factor [Nonempty Y] (K : Matrix (Λ × Y) (Λ × Y) ℂ)
    (hc : ∀ D : Matrix Y Y ℂ, K * ((1 : Matrix Λ Λ ℂ) ⊗ₖ D) = ((1 : Matrix Λ Λ ℂ) ⊗ₖ D) * K) :
    ∃ T : Matrix Λ Λ ℂ, K = T ⊗ₖ (1 : Matrix Y Y ℂ) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨Matrix.of (fun a b => K (a,y) (b,y)), ?_⟩
  ext ⟨a,i⟩ ⟨b,j⟩
  have he := congrFun (congrFun (hc (Matrix.single j y 1)) (a,i)) (b,y)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.one_apply, ite_and, eq_comm] using he

omit [Fintype Λ] [DecidableEq Λ] in
private theorem tensor_one_inj (Y : Type) [DecidableEq Y] [Nonempty Y]
    {T S : Matrix Λ Λ ℂ} (h : T ⊗ₖ (1 : Matrix Y Y ℂ) = S ⊗ₖ (1 : Matrix Y Y ℂ)) : T = S := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  ext a b
  simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun h (a,y)) (b,y)

private theorem regular_central_amplified_left [Nonempty Y] (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (hAdj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
    (K : Matrix (Λ × Y) (Λ × Y) ℂ) (hK2 : K * K = K) (hKs : Kᴴ = K)
    (hL : ∀ z, K * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) = (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * K)
    (hB : ∀ T : Matrix (Λ × Y) (Λ × Y) ℂ,
      (∀ z, T * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) = (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * T) →
      K * T = T * K) :
    ∃ r, RegAlgCentral A r ∧ regAlgProd A r r = r ∧ regAlgStar A r = r ∧
      K = leftMulR A r ⊗ₖ (1 : Matrix Y Y ℂ) := by
  have hD (D : Matrix Y Y ℂ) := hB ((1 : Matrix Λ Λ ℂ) ⊗ₖ D) (by
    intro z
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul])
  obtain ⟨T, rfl⟩ := commutes_second_factor K hD
  have hR (x : Λ → ℂ) := hB (rightMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) (by
    intro z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      StepsBimoduleMaps.leftMulR_mul_rightMulR A hA z x])
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one] at hK2 hKs hL hR
  obtain ⟨r, hc, he, hs, hT⟩ := exists_regAlgCentral_of_commuting_proj A hA hmu hAdj T
    (tensor_one_inj Y hK2) (tensor_one_inj Y hKs)
    (fun x => tensor_one_inj Y (hL x)) (fun x => tensor_one_inj Y (hR x))
  have hTr : T = leftMulR A r := hT.trans (Eq.symm hc)
  exact ⟨r, hc, he, hs, by rw [hTr]⟩

open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)

/-- **Left central separation for an arbitrary numbering.** If the cut `E` commutes with the
left action and there is no left module map across the two parts of `G`, then `E` is the
cut of `G` by a central projection on the left. The multiplicity space may be empty. -/
theorem exists_numbered_left_cut {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (G E : Matrix (Fin k × Y) (Fin k × Y) ℂ) (hG : Gᴴ = G) (hE : Eᴴ = E)
    (hEc : ∀ z, E * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) * E)
    (hvan : ∀ T : Matrix (Fin k × Y) (Fin k × Y) ℂ, (∀ z,
      T * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) * T) → (G-E) * T * E = 0) :
    ∃ r, RegAlgCentral (frobRegAlg R) r ∧ regAlgProd (frobRegAlg R) r r = r ∧
      regAlgStar (frobRegAlg R) r = r ∧ (leftMulR (frobRegAlg R) r ⊗ₖ (1 : Matrix Y Y ℂ)) * G = E := by
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    obtain ⟨r, hr, hrr, hrs, -⟩ := exists_regAlgCentral_of_commuting_proj (frobRegAlg R)
      (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) 0
      (by simp) (by simp) (by simp) (by simp)
    exact ⟨r, hr, hrr, hrs, Subsingleton.elim _ _⟩
  | inr hy =>
    let ρ := fun z => leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)
    have hclosed (z) : ∃ w, (ρ z)ᴴ = ρ w := by
      refine ⟨regAlgStar (frobRegAlg R) z, ?_⟩
      simp only [ρ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj R]
    obtain ⟨K, hKs, hK2, hEK, hFK, hL, hB⟩ :=
      exists_commuting_range ρ hclosed E (G-E) hE hEc hvan
    obtain ⟨r, hr, hrr, hrs, hkr⟩ := regular_central_amplified_left (frobRegAlg R)
      (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) K hK2 hKs hL hB
    rw [Matrix.sub_mul, hEK, sub_eq_zero] at hFK
    have hKG := congrArg Matrix.conjTranspose hFK
    rw [Matrix.conjTranspose_mul, hKs, hG, hE] at hKG
    exact ⟨r, hr, hrr, hrs, by rw [← hkr, hKG]⟩

end SymPlGH.Paper.Section15Steps
