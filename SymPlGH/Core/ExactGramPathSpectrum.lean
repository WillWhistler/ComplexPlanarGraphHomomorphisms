module

public import SymPlGH.Core.AlgebraicHermitianEigenvalues
public import SymPlGH.Core.HermitianGramPowerCoefficients
public import SymPlGH.Core.ExactPowerMomentCoefficients
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Exact positive spectral expansion of a normalized Gram path

Lift each distinct positive eigenvalue from the characteristic
polynomial. The first exact path values determine the coefficient
tables over the coefficient field by the Lagrange inverse.
The zero eigenspace contributes nothing, including at exponent zero.
The coefficient at eigenvalue one reads the top projected table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical BigOperators Matrix

/-- There are exact eigenvalues `eig` with real images `ρ` in `(0, 1]` and coefficients such that
    every entry of `G ^ n * A` is the sum of `eig j ^ n` times the coefficients, and the
    coefficients at eigenvalue `1` give the spectral line of the eigenvalue `1` applied to `A`. -/
theorem exists_exactGramPathSpectrum
    {L R K : Type*} [Fintype L] [DecidableEq L] [Fintype R] [Field K] [IsAlgClosed K]
    (A : Matrix L R K) (G : Matrix L L K) (embed : K →+* ℂ)
    (hermitian : (G.map embed).IsHermitian)
    (scale : ℂ) (scaleLive : scale ≠ 0)
    (gram : G.map embed = scale • (A.map embed * (A.map embed)ᴴ))
    (nonnegative : ∀ i, 0 ≤ hermitian.eigenvalues i)
    (bounded : ∀ i, hermitian.eigenvalues i ≤ 1) :
    ∃ (r : ℕ) (eig : Fin r → K) (ρ : Fin r → ℝ) (coefficient : Fin r → L × R → K),
      (∀ j, embed (eig j) = (ρ j : ℂ)) ∧ (∀ j, 0 < ρ j) ∧ (∀ j, ρ j ≤ 1) ∧
      (∀ (n : ℕ) (p : L × R), (G ^ n * A) p.1 p.2 = ∑ j, eig j ^ n * coefficient j p) ∧
      ∀ (p : L × R),
        embed (∑ j, (if eig j = 1 then 1 else 0) * coefficient j p) =
          ∑ i : L, if hermitian.eigenvalues i = 1 then
            (hermitianSpectralLine hermitian i * A.map embed) p.1 p.2 else 0 := by
  choose root rootRead using (exists_lift_of_hermitian_eigenvalue G embed
    (IsAlgClosed.splits G.charpoly) hermitian)
  let active := Finset.univ.filter fun i : L => 0 < hermitian.eigenvalues i
  let roots := active.image root
  let r := Fintype.card ↥roots
  let number := (Fintype.equivFin ↥roots).symm
  let eig (j : Fin r) := (number j).val
  have distinct : Function.Injective eig := fun _ _ eq => number.injective (Subtype.ext eq)
  have fromActive (j : Fin r) : ∃ i ∈ active, root i = eig j :=
    Finset.mem_image.mp (number j).property
  choose repr live lifted using fromActive
  let ρ j := hermitian.eigenvalues (repr j)
  have real (j : Fin r) : embed (eig j) = (ρ j : ℂ) := (congrArg embed (lifted j)).symm.trans (rootRead _)
  have pos (j : Fin r) : 0 < ρ j := (Finset.mem_filter.mp (live j)).2
  let C (i : L) (p : L × R) := (hermitianSpectralLine hermitian i * A.map embed) p.1 p.2
  have Czero (i : L) (missing : i ∉ active) (p : L × R) : C i p = 0 := by
    have evZero : hermitian.eigenvalues i = 0 :=
      le_antisymm (le_of_not_gt (fun h => missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
        (nonnegative i)
    exact congrArg (fun M : Matrix L R ℂ => M p.1 p.2)
      (hermitianSpectralLine_mul_eq_zero_of_gram hermitian (A.map embed) scale scaleLive gram i evZero)
  let grouped (j : Fin r) (p : L × R) := ∑ i ∈ active, if root i = eig j then C i p else 0
  have regroup (f : K → ℂ) (p : L × R) :
      (∑ i, f (root i) * C i p) = ∑ j, f (eig j) * grouped j p := by
    calc
      _ = ∑ i ∈ active, f (root i) * C i p := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        rw [Czero i hi, mul_zero]
      _ = _ := by
        symm
        simp only [grouped, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        let j := number.symm ⟨root i, Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
        have atJ : eig j = root i := by
          simp only [eig, j, Equiv.apply_symm_apply]
        rw [Finset.sum_eq_single j]
        · simp only [atJ, ite_true]
        · intro k _ different
          have neq : root i ≠ eig k := fun h => different (distinct (h.symm.trans atJ.symm))
          simp only [neq, ite_false]
        · simp
  let moment (n : ℕ) (p : L × R) := (G ^ n * A) p.1 p.2
  have complexPower (n : ℕ) (p : L × R) :
      embed (moment n p) = ∑ i, embed (root i) ^ n * C i p := by
    change ((G ^ n * A).map embed) p.1 p.2 = _
    rw [Matrix.map_mul, Matrix.map_pow, hermitian_power_mul_eq_sum_spectralLines hermitian]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rootRead, C]
  obtain ⟨coefficient, coefficientRead, expansion⟩ := exists_exact_powerMomentCoefficients
    embed eig distinct moment grouped (fun n p => (complexPower n p).trans (regroup (fun x => embed x ^ n) p))
  refine ⟨r,eig,ρ,coefficient,real,pos,fun j => bounded (repr j),expansion,fun p => ?_⟩
  let isOne (x : K) : ℂ := if x = 1 then 1 else 0
  have test (i : L) : root i = 1 ↔ hermitian.eigenvalues i = 1 := by
    rw [← embed.injective.eq_iff, rootRead, map_one, ← Complex.ofReal_one, Complex.ofReal_inj]
  calc
    _ = ∑ j, isOne (eig j) * grouped j p := by
      simp only [map_sum, map_mul, apply_ite, map_zero, map_one, coefficientRead, isOne]
    _ = ∑ i, isOne (root i) * C i p := (regroup isOne p).symm
    _ = _ := by simp only [isOne, test, ite_mul, one_mul, zero_mul, C]

end SymPlGH
