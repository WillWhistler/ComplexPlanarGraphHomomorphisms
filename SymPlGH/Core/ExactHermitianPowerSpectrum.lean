module

public import SymPlGH.Core.ExactPowerMomentCoefficients
public import SymPlGH.Core.HermitianGramPowerCoefficients

/-!
# Exact spectral powers of a Hermitian image

A lift of the distinct eigenvalues suffices to recover the
projectors. Their entries are Lagrange combinations of the
first matrix powers, so the coefficient field needs no lifts
of orthonormal eigenvectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical BigOperators Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

private theorem mul_hermitianSpectralLine {G : Matrix I I ℂ} (h : G.IsHermitian) (i : I) :
    G * hermitianSpectralLine h i = (h.eigenvalues i : ℂ) • hermitianSpectralLine h i := by
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) h.eigenvectorUnitary
  let A := Matrix.diagonal (fun j => (h.eigenvalues j : ℂ))
  let P := Matrix.diagonal (Pi.single i (1 : ℂ))
  have diagonal : G = U A := h.spectral_theorem
  have corner : A * P = (h.eigenvalues i : ℂ) • P := by
    dsimp only [A, P]
    rw [Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases same : x = y
    · subst y
      by_cases pivot : x = i
      · subst x
        simp
      · simp [Pi.single_eq_of_ne pivot]
    · simp [Matrix.diagonal_apply_ne _ same]
  change G * U P = (h.eigenvalues i : ℂ) • U P
  calc
    _ = U A * U P := congrArg (· * U P) diagonal
    _ = _ := by rw [← map_mul, corner, map_smul]

/-- Given lifts of the eigenvalues, all the exact power coefficients
lie in the same field and satisfy the eigenprojector equations. -/
theorem exists_exactHermitianPowerSpectrum (A : Matrix I I K) (embed : K →+* ℂ)
    (hermitian : (A.map embed).IsHermitian) (lift : I → K)
    (liftRead : ∀ i, embed (lift i) = (hermitian.eigenvalues i : ℂ)) :
    ∃ (r : ℕ) (eigenvalue : Fin r → K) (projector : Fin r → Matrix I I K),
      (∀ i, ∃ j, eigenvalue i = lift j) ∧
      (∀ n : ℕ, A ^ n = ∑ i, eigenvalue i ^ n • projector i) ∧
      ∀ i, A * projector i = eigenvalue i • projector i := by
  let roots := Finset.univ.image lift
  let r := Fintype.card ↥roots
  let number := (Fintype.equivFin ↥roots).symm
  let eigenvalue (j : Fin r) := (number j).val
  have distinct : Function.Injective eigenvalue := fun _ _ eq => number.injective (Subtype.ext eq)
  have represented (j : Fin r) : ∃ i, eigenvalue j = lift i := by
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp (number j).property
    exact ⟨i, eq.symm⟩
  let line (i : I) := hermitianSpectralLine hermitian i
  let group (j : Fin r) := ∑ i : I, if lift i = eigenvalue j then line i else 0
  have regroup (f : K → ℂ) :
      (∑ i, f (lift i) • line i) = ∑ j, f (eigenvalue j) • group j := by
    symm
    simp only [group, Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    let j := number.symm ⟨lift i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have read : eigenvalue j = lift i := by simp [eigenvalue, j]
    rw [Finset.sum_eq_single j]
    · simp only [read, ite_true]
    · intro k _ different
      have neq : lift i ≠ eigenvalue k := fun eq => different (distinct (eq.symm.trans read.symm))
      simp only [neq, ite_false]
    · simp
  have powerRead (n : ℕ) :
      (A ^ n).map embed = ∑ j, embed (eigenvalue j) ^ n • group j := by
    rw [Matrix.map_pow, hermitian_power_eq_sum_spectralLines hermitian]
    simpa only [liftRead, line] using regroup (fun a => embed a ^ n)
  let entry (n : ℕ) (p : I × I) := (A ^ n) p.1 p.2
  let complexEntry (j : Fin r) (p : I × I) := group j p.1 p.2
  obtain ⟨coefficient, coefficientRead, powers⟩ := exists_exact_powerMomentCoefficients
    embed eigenvalue distinct entry complexEntry (fun n p => by
      have read := congrArg (fun T : Matrix I I ℂ => T p.1 p.2) (powerRead n)
      simpa only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using read)
  let projector (j : Fin r) := Matrix.of fun x y => coefficient j (x, y)
  have mapProjector (j : Fin r) : (projector j).map embed = group j := by
    ext x y
    exact coefficientRead j (x, y)
  refine ⟨r, eigenvalue, projector, represented, fun n => ?_, fun j => ?_⟩
  · ext x y
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, projector, Matrix.of_apply] using
      powers n (x, y)
  · apply Matrix.map_injective embed.injective
    change (A * projector j).map embed = (eigenvalue j • projector j).map embed
    have scale : (eigenvalue j • projector j).map embed =
        embed (eigenvalue j) • (projector j).map embed := by
      ext x y
      exact map_mul embed _ _
    rw [Matrix.map_mul, scale, mapProjector]
    simp only [group, Matrix.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : lift i = eigenvalue j
    · simp only [same, ite_true, line]
      rw [mul_hermitianSpectralLine, ← liftRead, same]
    · simp [same]

end SymPlGH
