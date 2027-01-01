module

public import SymPlGH.Paper.Section15PiecesRangeProjection
public import SymPlGH.Paper.Section15PiecesRegularCentre

/-!
# Recovering a central cut from vanishing of right module maps
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Kronecker Matrix

variable {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]

private theorem commutes_first_factor [Nonempty Y] (K : Matrix (Y × Λ) (Y × Λ) ℂ)
    (hc : ∀ D : Matrix Y Y ℂ, K * (D ⊗ₖ (1 : Matrix Λ Λ ℂ)) = (D ⊗ₖ (1 : Matrix Λ Λ ℂ)) * K) :
    ∃ T : Matrix Λ Λ ℂ, K = (1 : Matrix Y Y ℂ) ⊗ₖ T := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨Matrix.of (fun a b => K (y,a) (y,b)), ?_⟩
  ext ⟨i,a⟩ ⟨j,b⟩
  have he := congrFun (congrFun (hc (Matrix.single j y 1)) (i,a)) (y,b)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.one_apply, ite_and, eq_comm] using he

omit [Fintype Λ] [DecidableEq Λ] in
private theorem one_tensor_inj (Y : Type) [DecidableEq Y] [Nonempty Y]
    {T S : Matrix Λ Λ ℂ} (h : (1 : Matrix Y Y ℂ) ⊗ₖ T = (1 : Matrix Y Y ℂ) ⊗ₖ S) : T = S := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  ext a b
  simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun h (y,a)) (y,b)

private theorem regular_central_amplified [Nonempty Y] (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (hAdj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
    (K : Matrix (Y × Λ) (Y × Λ) ℂ) (hK2 : K * K = K) (hKs : Kᴴ = K)
    (hR : ∀ z, K * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) = ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) * K)
    (hB : ∀ T : Matrix (Y × Λ) (Y × Λ) ℂ,
      (∀ z, T * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) = ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) * T) →
      K * T = T * K) :
    ∃ r, RegAlgCentral A r ∧ regAlgProd A r r = r ∧ regAlgStar A r = r ∧
      K = (1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A r := by
  have hD (D : Matrix Y Y ℂ) := hB (D ⊗ₖ (1 : Matrix Λ Λ ℂ)) (by
    intro z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one])
  obtain ⟨T, rfl⟩ := commutes_first_factor K hD
  have hL (x : Λ → ℂ) := hB ((1 : Matrix Y Y ℂ) ⊗ₖ leftMulR A x) (by
    intro z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      StepsBimoduleMaps.leftMulR_mul_rightMulR A hA x z])
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one] at hK2 hKs hL hR
  obtain ⟨r, hc, he, hs, hT⟩ := exists_regAlgCentral_of_commuting_proj A hA hmu hAdj T
    (one_tensor_inj Y hK2) (one_tensor_inj Y hKs)
    (fun x => one_tensor_inj Y (hL x)) (fun x => one_tensor_inj Y (hR x))
  exact ⟨r, hc, he, hs, by rw [hT]⟩

/-- A projection splitting the two summands in the commutant is already a
central regular action on the ambient space. The multiplicity factor may be empty. -/
theorem exists_regular_cut (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (hAdj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
    (hRAdj : ∀ x, ∃ y, (rightMulR A x)ᴴ = rightMulR A y)
    (P : RefPassage Λ Y ℂ) (hU : P.cinv = P.cᴴ)
    (ρ : (Λ → ℂ) → Matrix (Λ × Y) (Λ × Y) ℂ)
    (hρ : ∀ z, ρ z = P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) * P.c)
    (G E : Matrix (Λ × Y) (Λ × Y) ℂ) (hE : Eᴴ = E) (hEc : ∀ z, E * ρ z = ρ z * E)
    (hvan : ∀ T : Matrix (Λ × Y) (Λ × Y) ℂ, (∀ z, T * ρ z = ρ z * T) → (G-E) * T * E = 0) :
    ∃ r, RegAlgCentral A r ∧ regAlgProd A r r = r ∧ regAlgStar A r = r ∧ G * ρ r = E := by
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    obtain ⟨r, hr, hrr, hrs, -⟩ := exists_regAlgCentral_of_commuting_proj A hA hmu hAdj 0
      (by simp) (by simp) (by simp) (by simp)
    exact ⟨r, hr, hrr, hrs, Subsingleton.elim _ _⟩
  | inr hy =>
    let pull := fun T : Matrix (Y × Λ) (Y × Λ) ℂ => P.cinv * T * P.c
    have hU' : P.cinvᴴ = P.c := by rw [hU, Matrix.conjTranspose_conjTranspose]
    have hinv (T) : P.c * pull T * P.cinv = T := by
      unfold pull
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul, Matrix.mul_assoc, P.c_cinv,
        Matrix.mul_one]
    have hinj : Function.Injective pull := Function.LeftInverse.injective
      (show Function.LeftInverse (fun S => P.c * S * P.cinv) pull from hinv)
    have hm (T U) : pull (T*U) = pull T * pull U := by
      unfold pull
      rw [Matrix.mul_assoc _ P.c (P.cinv * U * P.c), ← Matrix.mul_assoc P.c, ← Matrix.mul_assoc P.c,
        P.c_cinv, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    have hs (T) : pull Tᴴ = (pull T)ᴴ := by
      unfold pull
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hU', ← hU, Matrix.mul_assoc]
    let R := fun z => (1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z
    have he (z) : ρ z = pull (R z) := hρ z
    have hclosed (z) : ∃ w, (ρ z)ᴴ = ρ w := by
      obtain ⟨w, hw⟩ := hRAdj z
      refine ⟨w, ?_⟩
      rw [he, he, ← hs]
      simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hw]
    obtain ⟨K, hKs, hK2, hEK, hFK, hR, hB⟩ :=
      exists_commuting_range ρ hclosed E (G-E) hE hEc hvan
    let K' := P.c * K * P.cinv
    have hK : pull K' = K := by
      unfold K' pull
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul,
        Matrix.mul_assoc, P.cinv_c, Matrix.mul_one]
    have hK2' : K' * K' = K' := hinj (by rw [hm, hK, hK2])
    have hKs' : K'ᴴ = K' := hinj (by rw [hs, hK, hKs])
    have hR' (z) : K' * R z = R z * K' := hinj (by rw [hm, hm, hK, ← he, hR])
    have hB' (T) (hT : ∀ z, T * R z = R z * T) : K' * T = T * K' := by
      apply hinj
      rw [hm, hm, hK]
      apply hB
      intro z
      rw [he, ← hm, ← hm, hT]
    obtain ⟨r, hr, hrr, hrs, hkr⟩ :=
      regular_central_amplified A hA hmu hAdj K' hK2' hKs' hR' hB'
    have hkr' : ρ r = K := (he r).trans ((congrArg pull hkr.symm).trans hK)
    rw [Matrix.sub_mul, hEK] at hFK
    exact ⟨r, hr, hrr, hrs, by rw [hkr']; exact sub_eq_zero.mp hFK⟩

open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)

/-- **Right central separation for an arbitrary numbering and carrier.** If the cut
`E` commutes with the right action, and there is no right module map across the two
parts of `G`, then `E` is the cut of `G` by a central projection on the right. -/
theorem exists_numbered_right_cut {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ} (R : Cs.FrameResolution k) (V : F.Carrier Y)
    (G E : Matrix (Fin k × Y) (Fin k × Y) ℂ) (hE : Eᴴ = E)
    (hEc : ∀ z, E * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R V) z * E)
    (hvan : ∀ T : Matrix (Fin k × Y) (Fin k × Y) ℂ, (∀ z,
      T * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
        numberedRightAct (frobRegAlg R) (frobRefPass R V) z * T) → (G-E) * T * E = 0) :
    ∃ r, RegAlgCentral (frobRegAlg R) r ∧ regAlgProd (frobRegAlg R) r r = r ∧
      regAlgStar (frobRegAlg R) r = r ∧ G * numberedRightAct (frobRegAlg R) (frobRefPass R V) r = E := by
  have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
      ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
  apply exists_regular_cut (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (frobRegAlg_leftMulR_adj R) (fun x => ⟨_, rightMulR_conjTranspose_star _ hF (frobRegAlg_mul_unit R) x⟩)
    (frobRefPass R V) rfl _ _ G E hE hEc hvan
  exact fun z => (SymPlGH.Paper.passRightAct_eq_numbered _ (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (frobRefPass R V) (passLeft_of_passMul _ _ (frobRefPass_productLaw R V)) (frobRefPass_unit R V) z).symm

end SymPlGH.Paper.Section15Steps

