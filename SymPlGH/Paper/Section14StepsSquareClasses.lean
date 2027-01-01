module

public import SymPlGH.Paper.Section14StepsSquareRangeChord

/-!
# The wire of the square classes and the passages of the left colour through it (Lemma 14.25(ii), the matrix
form)

The wire `D` of the square classes of the right side is spanned by the orthonormal vectors
`e_J = t^{-1/2} ∑_{y ∈ J} e_y` (`SquareClasses.eD`, `eD_iso`). For an exponent `u` prime to the order of the
entries the vector `ρ^{uu}_{xz}(y) = (C(z, y)/C(x, y))^u` is constant on every square class, and then lies in
`D`, or it sums to zero on every square class, and then is orthogonal to `D` (the chord test and the
automorphism raising roots of unity to the power `u`; `rhoD_range`). So the projections `P^{(u)}_{zx}`
commute with the projection onto `D` (`Pu_commute_D`), and their compressions to `D` are an array of
orthogonal projections with sum `1` in every row and column (`cu_passageArray`): the entries of the map
`c_u` of Lemma 14.25.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.Paper.StepsRuns

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ}

namespace SquareClasses

variable (Q : SquareClasses C Cl)

theorem rhoD_eq (hC : C.IsHadamard) (u : ℤ) (x z y : ι) :
    rho C u u x z y = (fun _ => (1 : ℂ)) y * (C z y * star (C x y)) ^ u := by
  simp only [rho, pw_apply, one_mul]
  rw [star_zpow₀, mul_zpow, mul_comm]

/-- **Lemma 14.25(ii), the ranges**: every `ρ^{uu}_{xz}` lies in `D` or is orthogonal to it. -/
theorem rhoD_range (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chord : ChordRows C Q.clR) (u : ℤ) (cop : u.natAbs.Coprime N) (x z : ι) :
    (Q.eD * Q.eDᴴ) *ᵥ rho C u u x z = rho C u u x z ∨ Q.eDᴴ *ᵥ rho C u u x z = 0 := by
  have e : rho C u u x z = fun y => (fun _ => (1 : ℂ)) y * (C z y * star (C x y)) ^ u :=
    funext (rhoD_eq hC u x z)
  have unit : ∀ y : ι, star ((fun _ => (1 : ℂ)) y) * (fun _ => (1 : ℂ)) y = 1 := fun _ => by simp
  rw [e, Q.eD_eq]
  rcases chord x z with c | c
  · left
    refine Q.classMat_mem Q.clR Q.fibR _ _ unit fun y y' hy => ?_
    rw [c y y' hy]
  · right
    refine Q.classMat_perp Q.clR _ _ unit fun J => ?_
    exact sum_zpow_eq_zero hN _ _ (fun y => ratio_roots roots z y x y) (c J) u cop

/-- **Lemma 14.25(ii)**: the projections `P^{(u)}_{zx}` commute with the projection onto `D`. -/
theorem Pu_commute_D (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chord : ChordRows C Q.clR) (u : ℤ) (cop : u.natAbs.Coprime N) (z x : ι) :
    Q.eD * Q.eDᴴ * Pab C u u z x = Pab C u u z x * (Q.eD * Q.eDᴴ) := by
  simp only [Pab, rankOne, Matrix.mul_smul, Matrix.smul_mul]
  rw [commute_vecMulVec Q.eD Q.eD_iso _ (Q.rhoD_range hC hN roots chord u cop x z)]

/-- **The entries of `c_u`**: the compressions of `P^{(u)}_{zx}` to `D`, an array of orthogonal projections with
sum `1` in every row and column. -/
theorem cu_passageArray [Nonempty ι] (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chord : ChordRows C Q.clR) (u : ℤ) (cop : u.natAbs.Coprime N) :
    PassageArray (fun z x => Q.eDᴴ * Pab C u u z x * Q.eD) :=
  (Pab_passageArray (pw_isHadamard hC hN roots u cop) (pw_isHadamard hC hN roots u cop)).compress Q.eD Q.eD_iso
    fun z x => Q.Pu_commute_D hC hN roots chord u cop z x

end SquareClasses

end SymPlGH.Paper.StepsSquareRange
