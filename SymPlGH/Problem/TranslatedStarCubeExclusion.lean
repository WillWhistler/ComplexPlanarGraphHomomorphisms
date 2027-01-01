module

public import SymPlGH.Problem.HadamardFourierCubeExclusion
public import SymPlGH.Problem.FourierStarPhases

/-!
# Cube exclusion from translated character rows

Literal row charts and the modulus on a flat cube give the Fourier
data for the physical cube and prism. The three subgroups span every
argument of that Fourier sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A : Type*} [AddCommGroup A]
variable {side₁ side₂ side₃ : AddSubgroup A}

private theorem exists_cubeOffset_of_span {N : ℕ} (odd : Odd N) (period : ∀ u : A, N • u = 0)
    (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤) (u : A) :
    ∃ (a : side₁) (b : side₂) (c : side₃), 2 • b.val - a.val - c.val = u := by
  have members : u ∈ side₁ ⊔ side₂ ⊔ side₃ := by rw [span]; trivial
  obtain ⟨v, c, total⟩ := AddSubgroup.mem_sup'.mp members
  obtain ⟨a, d, first⟩ := AddSubgroup.mem_sup'.mp v.property
  obtain ⟨k, hN⟩ := odd
  let b : side₂ := -(k • d)
  have two : 2 • b.val = d.val := by
    have zero := period d.val
    rw [hN, add_nsmul, one_nsmul] at zero
    change (2 : ℕ) • (-(k • d.val)) = d.val
    rw [smul_neg, ← mul_nsmul]
    apply neg_eq_of_add_eq_zero_left
    rwa [Nat.mul_comm k 2, add_comm d.val]
  refine ⟨-a, b, -c, ?_⟩
  rw [two, AddSubgroup.coe_neg, AddSubgroup.coe_neg, ← total, ← first]
  abel

/-- A nontrivial flat cube on translated character rows precludes finite
binary residue rays at every compatible odd prime-power period. -/
theorem not_finite_rays_of_translated_star_cube {G I : Type*}
    [Fintype A] [AddCommGroup G] [Finite G] [Fintype I]
    {spectrum : I ↪ AddChar A ℂ} {q p k : ℕ} [Fact p.Prime] {P : Presentation q q}
    (R : ResiduePalette P) (oddPrime : Odd p)
    (leftPeriod : R.leftOrder ∣ p ^ (k + 1)) (rightPeriod : R.rightOrder ∣ p ^ (k + 1))
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (entry : ∀ i j, embed (P.block i j) = H i j) (torsion : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (base₁ base₂ base₃ : G) (includeRows : A →+ G)
    (column : Fin q → AddChar G ℂ) (label : Fin q → I)
    (entry₁ : ∀ a j, H (row₁ a) j = column j (base₁ + includeRows a.val))
    (entry₂ : ∀ a j, H (row₂ a) j = column j (base₂ + includeRows a.val))
    (entry₃ : ∀ a j, H (row₃ a) j = column j (base₃ + includeRows a.val))
    (restricts : ∀ u j, column j (includeRows u) = spectrum (label j) u)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤) (large : 1 < Fintype.card I)
    (ambientPeriod : ∀ u : A, (p ^ (k + 1)) • u = 0)
    (flat : ∀ a b c, ‖universalStar H (row₁ a) (row₂ b) (row₃ c)‖ ^ 2 = (Fintype.card I : ℝ)⁻¹) :
    ¬ (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite := by
  let N := p ^ (k + 1)
  have odd : Odd N := oddPrime.pow
  have countLive : (Fintype.card I : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (zero_lt_one.trans large).ne'
  have count : Fintype.card side₃ = Fintype.card I :=
    AddChar.card_eq.symm.trans (Fintype.card_congr third.coords).symm
  have full : (∑ c, ‖universalStar H (row₁ 0) (row₂ 0) (row₃ c)‖ ^ 2) = 1 := by
    simp only [flat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count]
    exact mul_inv_cancel₀ countLive
  obtain ⟨phase, represented, _, values⟩ :=
    exists_spectrumAverage_of_star_slice H hadamard row₁ row₂ row₃ base₁ base₂ base₃ includeRows column
      label entry₁ entry₂ entry₃ restricts third restrict₃ full
  have phasePeriod (i : I) : phase i ^ N = 1 := by
    obtain ⟨j, _, phaseRead⟩ := represented i
    have arm₁ : column j base₁ = H (row₁ 0) j := by simpa using (entry₁ 0 j).symm
    have arm₂ : column j base₂ = H (row₂ 0) j := by simpa using (entry₂ 0 j).symm
    have arm₃ : column j base₃ = H (row₃ 0) j := by simpa using (entry₃ 0 j).symm
    have power (a b : Fin q) : H a b ^ N = 1 := torsion a b
    rw [← phaseRead]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow,
      AddChar.map_neg_eq_conj, arm₁, arm₂, arm₃, mul_pow, ← map_pow, power, map_one, mul_one]
    rw [← pow_mul, Nat.mul_comm 2 N, pow_mul, power, one_pow]
  have bent (u : A) : ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ) := by
    obtain ⟨a, b, c, offset⟩ := exists_cubeOffset_of_span odd ambientPeriod span u
    have value := flat a b c
    rw [values, offset, spectrumAverage, norm_div, Complex.norm_natCast, div_pow] at value
    rw [(div_eq_iff (pow_ne_zero 2 countLive)).mp value, pow_two, ← mul_assoc,
      inv_mul_cancel₀ countLive, one_mul]
  exact not_finite_rays_of_hadamard_fourier_cube R oddPrime leftPeriod rightPeriod embed H hadamard entry
    torsion row₁ row₂ row₃ phase values first second third restrict₁ restrict₂ restrict₃ span large phasePeriod
    ambientPeriod bent

end SymPlGH.TwoSorted
