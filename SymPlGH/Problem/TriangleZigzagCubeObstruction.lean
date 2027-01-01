module

public import SymPlGH.Problem.TriangleZigzagCubeReadout
public import SymPlGH.Problem.Odd.OddSweepCubePhase

/-!
# The prism obstruction on a bent odd cube

The normalized prism diagonal at a cube position is the corresponding
weighted sweep diagonal. Odd returns and a nonzero fixed-state sum
then contradict equality of the nonzero moduli of the physical prism.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators Matrix ComplexConjugate Classical

variable {l r : ℕ} {P : Presentation l r}
variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- Local columns of the prism whose normalized values are the cube
values read the weighted sweep with position-dependent phases. -/
theorem twoStepDiagonal_eq_cubeSweepDiagonal
    (embed : P.field.K →+* ℂ) (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) (row₃ : side₃ ↪ Fin l)
    (support : CubeColumnSupport tables row₁ row₂ row₃) (phase : I → ℂ)
    (values : CubeColumnValues embed tables row₁ row₂ row₃ spectrum phase)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (odd : Odd (Nat.card (AddChar A ℂ))) (x : side₁ × side₂) :
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    embed (twoStepDiagonal tables ![row₁ x.1, row₂ x.2]) =
      sweepDiagonal step (third.cubeSweepWeight odd (SpectrumChart.cubePositionPhases spectrum phase x)) := by
  dsimp only
  rw [twoStepDiagonal_eq_cubeKernel_square embed tables row₁ row₂ row₃ support phase values]
  exact first.cubeKernel_square_diagonal_eq_sweepDiagonal second third restrict₁ restrict₂ restrict₃ odd phase x

omit [Fintype I] in
private theorem coords_hubOfLegs (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) (t : I × I) :
    third.coords (third.hubOfLegs odd t) =
      (oddDouble (third.odd_card odd)).symm (third.coords t.1 + third.coords t.2) := by
  apply (oddDouble (third.odd_card odd)).injective
  rw [AddEquiv.apply_symm_apply]
  change (2 : ℕ) • third.coords (third.hubOfLegs odd t) = _
  rw [← third.agrees, ← third.agrees, ← third.agrees, ← map_add]
  exact third.double_read_hubOfLegs odd t

omit [Fintype I] in
private theorem cubeSweepWeight_mul_legs_eq_hub_sq (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) (w : I → ℂ) (unit : ∀ i, ‖w i‖ = 1) (s : I × I) :
    third.cubeSweepWeight odd w s * (w s.1 * w s.2) = w (third.hubOfLegs odd s) ^ 2 := by
  have normOne (i : I) : conj (w i) * w i = 1 := by
    rw [mul_comm, Complex.mul_conj', unit]
    norm_num
  calc
    _ = w (third.hubOfLegs odd s) ^ 2 * (conj (w s.1) * w s.1) * (conj (w s.2) * w s.2) := by
      unfold SpectrumChart.cubeSweepWeight
      ring
    _ = _ := by simp only [normOne, mul_one]

/-- Finite rays exclude a bent cube with the stated local column
readouts and odd sweep returns, as soon as its fixed-state sum is nonzero. -/
theorem not_finite_rays_of_bent_cube
    (R : ResiduePalette P) (period : ℕ) (oddPeriod : Odd period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : P.field.K →+* ℂ) (scale : P.field.K) (scale_ne : scale ≠ 0)
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (normalize : ∀ p a b c, columnTable P period p a b c = scale * tables p a b c)
    (anchorColour : Fin l) (anchor : embed (twoStepDiagonal tables (fun _ => anchorColour)) = 1)
    (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) (row₃ : side₃ ↪ Fin l)
    (support : CubeColumnSupport tables row₁ row₂ row₃) (phase : I → ℂ)
    (values : CubeColumnValues embed tables row₁ row₂ row₃ spectrum phase)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (odd : Odd (Nat.card (AddChar A ℂ))) (large : 1 < Fintype.card I)
    (phasePeriod : ∀ i, phase i ^ period = 1) (ambientPeriod : ∀ u : A, period • u = 0)
    (unit : ∀ i, ‖phase i‖ = 1) (bent : ∀ u, ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ))
    (intersection : ∀ a, first.read a = 0 → second.read a = 0 → third.read a = 0 → a = 0)
    (returns : ∀ t, ∃ k : ℕ, ((first.sweep second third odd (first.odd_card odd)
      (second.odd_card odd))^[2 * k + 1]) t = t)
    (fixedTrace : let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
      (∑ t : I × I, if step t = t then third.cubeSweepWeight odd phase t ^ 2 else 0) ≠ 0) :
    ¬ (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite := by
  let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
  let legs := third.coords.prodCongr third.coords
  let half := (oddDouble (third.odd_card odd)).symm
  let translated (x : side₁ × side₂) := SpectrumChart.cubePositionPhases spectrum phase x
  let spectralPhase (x : side₁ × side₂) (i : AddChar side₃ ℂ) := translated x (third.coords.symm i)
  let sweepWeight (x : side₁ × side₂) := third.cubeSweepWeight odd (translated x)
  have periodPhase (x : side₁ × side₂) (i : I) : translated x i ^ period = 1 := by
    simp only [translated, SpectrumChart.cubePositionPhases, mul_pow, phasePeriod, one_mul,
      ← AddChar.map_nsmul_eq_pow, ambientPeriod, AddChar.map_zero_eq_one]
  have periodic (x : side₁ × side₂) (t : I × I) : sweepWeight x t ^ period = 1 := by
    simp only [sweepWeight, SpectrumChart.cubeSweepWeight, mul_pow, pow_right_comm _ 2 period, ← map_pow,
      periodPhase, map_one, one_pow, one_mul]
  have unitAt (x : side₁ × side₂) (i : I) : ‖translated x i‖ = 1 := by
    simp only [translated, SpectrumChart.cubePositionPhases, norm_mul, unit, AddChar.norm_apply, one_mul]
  have shape (x : side₁ × side₂) (t : I × I) :
      sweepWeight x t * (spectralPhase x (legs t).1 * spectralPhase x (legs t).2) =
        spectralPhase x (half ((legs t).1 + (legs t).2)) ^ 2 := by
    change _ * (translated x (third.coords.symm (third.coords t.1)) *
      translated x (third.coords.symm (third.coords t.2))) =
        translated x (third.coords.symm (half (third.coords t.1 + third.coords t.2))) ^ 2
    rw [← coords_hubOfLegs third odd t]
    simp only [Equiv.symm_apply_apply]
    exact cubeSweepWeight_mul_legs_eq_hub_sq third odd _ (unitAt x) t
  have trivial (x : side₁ × side₂) : ∃ t, sweepWeight x t * sweepWeight x (step t) = 1 := by
    let i := third.coords.symm 0
    let t := (i, i)
    have hub : third.hubOfLegs odd t = i := by
      apply third.coords.injective
      rw [coords_hubOfLegs]
      change half (third.coords i + third.coords i) = third.coords i
      rw [← two_nsmul]
      exact (oddDouble (third.odd_card odd)).symm_apply_apply (third.coords i)
    have fixed : step t = t := (first.sweep_fixed_iff_midpoint second third odd (first.odd_card odd)
        (second.odd_card odd) t intersection).mpr (by rw [hub]; exact two_nsmul _)
    refine ⟨t, ?_⟩
    rw [fixed]
    have value : sweepWeight x t = 1 := by
      have product : translated x i * conj (translated x i) = 1 := by
        rw [Complex.mul_conj', unitAt]
        norm_num
      change translated x (third.hubOfLegs odd t) ^ 2 * conj (translated x i) * conj (translated x i) = 1
      rw [hub]
      calc
        _ = (translated x i * conj (translated x i)) ^ 2 := by ring
        _ = _ := by rw [product, one_pow]
    rw [value, one_mul]
  have card : Fintype.card (AddChar side₃ ℂ) = Fintype.card I := (Fintype.card_congr third.coords).symm
  have normSum (x : side₁ × side₂) : ‖∑ i, spectralPhase x i‖ ^ 2 = (Fintype.card (AddChar side₃ ℂ) : ℝ) := by
    rw [show (∑ i, spectralPhase x i) = ∑ i, translated x i from third.coords.symm.sum_comp (translated x), card]
    exact bent (2 • x.2.val - x.1.val)
  have trace : (∑ x : side₁ × side₂, sweepDiagonal step (sweepWeight x)) ≠ 0 := by
    change (∑ x : side₁ × side₂, sweepDiagonal step (third.cubeSweepWeight odd
      (SpectrumChart.cubePositionPhases spectrum phase x))) ≠ 0
    rw [first.sum_cubeSweepDiagonal_eq_fixed_weights second third restrict₁ restrict₂ odd phase returns]
    exact fixedTrace
  exact not_finite_rays_of_bent_oddSweep R period oddPeriod leftPeriod rightPeriod embed scale scale_ne
    tables normalize anchorColour anchor (fun x : side₁ × side₂ => ![row₁ x.1, row₂ x.2])
    step legs half sweepWeight spectralPhase returns periodic trivial shape (fun x i => unitAt x _)
    (by rwa [card]) normSum
    (fun x => twoStepDiagonal_eq_cubeSweepDiagonal embed tables row₁ row₂ row₃ support phase values
      first second third restrict₁ restrict₂ restrict₃ odd x) trace

end SymPlGH.TwoSorted.TriangleZigzag
