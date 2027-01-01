module

public import SymPlGH.Evaluation.Structural.CodeMul
public import SymPlGH.Evaluation.Structural.CodeNatural

/-!
# The code of the atoms: projection, product, unit and vacuum

See Section 17. With `U = codeIso C`: `P_K = U U†`, `μ_K = U Δ† (U† ⊗ U†) =
√d m_C (P_K ⊗ P_K)`, `η_K = U η = ω / √d`, and the vacuum `e_0 = U e_0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The projection `P_K = U U†` onto the code. -/
def codePK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := codeIso C * (codeIso C)ᴴ

/-- The code projection is an orthogonal projection. -/
theorem codePK_proj : IsOrthProjection (codePK C) := by
  refine ⟨?_, ?_⟩
  · rw [codePK, Matrix.mul_assoc, ← Matrix.mul_assoc (codeIso C)ᴴ, codeIso_isometry, Matrix.one_mul]
  · rw [codePK, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The cup is `√d` times the unit of the code: `ω = vec I = ∑_a vec P_a`. -/
theorem cupVec_eq : (cupVec : Fin n × Fin n → ℂ) =
    (Real.sqrt C.d : ℂ) • (codeIso C *ᵥ fun _ => (1 : ℂ)) := by
  funext ⟨x, y⟩
  have hd := sqrt_d_ne_zero C
  have tot : (∑ a, C.P a) x y = (1 : Matrix (Fin n) (Fin n) ℂ) x y := by rw [C.total]
  rw [Matrix.sum_apply] at tot
  simp only [cupVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, codeIso, mul_one]
  rw [← Finset.sum_div, mul_div_cancel₀ _ hd, tot, Matrix.one_apply]

/-- The code projection fixes the cup vector. -/
theorem codePK_cup : codePK C *ᵥ cupVec = cupVec := by
  rw [cupVec_eq C, mulVec_smul, codePK, ← mulVec_mulVec, mulVec_mulVec (M := (codeIso C)ᴴ) (N := codeIso C),
    codeIso_isometry, one_mulVec]

/-- The sum of the entries of an atom is `n` for the vacuum and `0` otherwise. -/
theorem atom_sum_entries (a : C.A) :
    ∑ x, ∑ y, C.P a x y = if a = C.vac then (Fintype.card (Fin n) : ℂ) else 0 := by
  have h : C.P a *ᵥ (fun _ => (1 : ℂ)) = if a = C.vac then (fun _ => 1) else (0 : Fin n → ℂ) := by
    rw [← C.unit, mulVec_mulVec, C.atom_mul]
    split_ifs with h
    · rw [h]
    · rw [zero_mulVec]
  split_ifs with ha
  · have := congrFun h
    simp only [ha, ite_true] at this
    simp only [mulVec, dotProduct, mul_one] at this
    simp [ha, this]
  · have := congrFun h
    simp only [ha, ite_false, Pi.zero_apply] at this
    simp only [mulVec, dotProduct, mul_one] at this
    simp [this]

/-- The all-ones vector of the pair, `η ⊗ η`. -/
def onesPair : Matrix (Fin n × Fin n) Unit ℂ := Matrix.of fun _ _ => 1

/-- `P_K (η ⊗ η) = (n / √d) e_0` (Theorem 17.5: `E_D(ηη*) = s P_0`). -/
theorem codePK_ones :
    codePK C * onesPair (n := n) = ((Fintype.card (Fin n) : ℂ) / Real.sqrt C.d) • basisPoint (codeIso C) C.vac := by
  have hd := sqrt_d_ne_zero C
  have adj : (codeIso C)ᴴ * onesPair (n := n) = ((Fintype.card (Fin n) : ℂ) / Real.sqrt C.d) •
      Matrix.of (fun (a : C.A) (_ : Unit) => if a = C.vac then (1 : ℂ) else 0) := by
    ext a u
    simp only [Matrix.mul_apply, conjTranspose_apply, codeIso, onesPair, Matrix.of_apply, mul_one,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have real : ∀ x y, star (C.P a x y / (Real.sqrt C.d : ℂ)) = C.P a y x / Real.sqrt C.d := by
      intro x y
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      have := congrFun (congrFun (C.herm a) y) x
      rw [conjTranspose_apply] at this
      rw [← Complex.star_def, this]
    simp_rw [real, ← Finset.sum_div]
    rw [Finset.sum_comm, atom_sum_entries]
    split_ifs <;> simp [div_eq_mul_inv]
  rw [codePK, Matrix.mul_assoc, adj, Matrix.mul_smul, basisPoint]

end SymPlGH.Evaluation.Structural
