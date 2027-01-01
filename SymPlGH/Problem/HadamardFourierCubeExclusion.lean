module

public import SymPlGH.Problem.PrimePowerCubeExclusion
public import SymPlGH.Problem.Odd.OddFourierStarSupport
public import SymPlGH.Problem.TriangleZigzagFourierColumns

/-!
# Odd prime-power cube exclusion from a Hadamard star

One exact local Fourier star supplies both physical gadgets.
Hadamard slice norms give its support and equality anchors, and
its coprime square gives the doubled column of the prism.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- A represented nontrivial bent Fourier cube of an odd prime-power
Hadamard block excludes finite binary residue rays. -/
theorem not_finite_rays_of_hadamard_fourier_cube {q p k : ℕ} [Fact p.Prime] {P : Presentation q q}
    (R : ResiduePalette P) (oddPrime : Odd p)
    (leftPeriod : R.leftOrder ∣ p ^ (k + 1)) (rightPeriod : R.rightOrder ∣ p ^ (k + 1))
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (entry : ∀ i j, embed (P.block i j) = H i j) (torsion : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q) (phase : I → ℂ)
    (values : ∀ a b c, universalStar H (row₁ a) (row₂ b) (row₃ c) =
      spectrumAverage spectrum phase (2 • b.val - a.val - c.val))
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤) (large : 1 < Fintype.card I)
    (phasePeriod : ∀ i, phase i ^ (p ^ (k + 1)) = 1) (ambientPeriod : ∀ u : A, (p ^ (k + 1)) • u = 0)
    (bent : ∀ u, ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ)) :
    ¬ (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite := by
  let N := p ^ (k + 1)
  let anchor := row₁ 0
  have odd : Odd N := oddPrime.pow
  have orderLive : (q : P.field.K) ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr anchor.isLt.pos.ne'
  have starAnchor₁ := universalStar_same_first_middle H hadamard anchor
  have starAnchor₂ (u : Fin q) : universalStar H u anchor anchor = if u = anchor then 1 else 0 :=
    (universalStar_swap_outer H u anchor anchor).trans (starAnchor₁ u)
  have starAnchor₃ := universalStar_same_outer H hadamard N odd torsion anchor
  have starSupport := cubeStarSupport_of_bent_fourier H hadamard N odd torsion row₁ row₂ row₃ phase
    values bent first second third
  have prismSupport := TriangleZigzag.cubeColumnSupport_of_star embed H entry N odd torsion row₁ row₂ row₃ starSupport
  have prismValues := TriangleZigzag.cubeColumnValues_of_fourier embed H entry N odd torsion row₁ row₂ row₃
    phase phasePeriod ambientPeriod values
  exact not_finite_rays_of_oddPrimePower_cube R oddPrime leftPeriod rightPeriod embed H entry torsion anchor
    starAnchor₁ starAnchor₂ starAnchor₃ row₁ row₂ row₃ starSupport phase values
    (q : P.field.K) orderLive (TriangleZigzag.normalizedColumnTable P N)
    (TriangleZigzag.columnTable_eq_order_mul_normalized embed N)
    (fun i u => TriangleZigzag.normalizedColumnTable_same_first_middle embed H entry hadamard N odd torsion i anchor u)
    prismSupport prismValues first second third restrict₁ restrict₂ restrict₃ span large phasePeriod ambientPeriod bent

end SymPlGH.TwoSorted
