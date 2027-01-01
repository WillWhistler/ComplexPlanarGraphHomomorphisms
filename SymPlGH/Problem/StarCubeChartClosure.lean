module

public import SymPlGH.Problem.StarCubeMixedPeriodicity
public import SymPlGH.Problem.Odd.OddSpectrumMixedClosure
public import SymPlGH.Problem.Odd.OddSweepCubeKernel

/-!
# Chart closure from the physical star cube

The bent Fourier table normalizes to a unit phase. Its mixed
third difference is symmetric in the three shifts, so the
physical periodicity theorem provides closure in all three charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open scoped BigOperators ComplexConjugate Classical

variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {side₁ side₂ side₃ : AddSubgroup A}

private theorem covers_of_sup_eq_top
    (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤) (odd₂ : Odd (Nat.card side₂)) (x : A) :
    ∃ (a : side₁) (b : side₂) (c : side₃), x = 2 • b.val - a.val - c.val := by
  have live : x ∈ side₁ ⊔ side₂ ⊔ side₃ := by rw [span]; trivial
  obtain ⟨ab, c, x_eq⟩ := AddSubgroup.mem_sup'.mp live
  obtain ⟨a, b, ab_eq⟩ := AddSubgroup.mem_sup'.mp ab.property
  refine ⟨-a, (oddDouble odd₂).symm b, -c, ?_⟩
  calc
    _ = a.val + b.val + c.val := by rw [← x_eq, ab_eq]
    _ = _ := by
      have double : (2 : ℕ) • ((oddDouble odd₂).symm b).val = b.val :=
        congrArg Subtype.val (double_oddDouble_symm odd₂ b)
      rw [double]
      change a.val + b.val + c.val = b.val - (-a.val) - (-c.val)
      abel

private def thirdDifference (w : A → ℂ) (a b c u : A) : ℂ :=
  mixedDifference w a b u * conj (mixedDifference w a b (u + c))

omit [Fintype A] in
private theorem thirdDifference_swap_last (w : A → ℂ) (a b c u : A) :
    thirdDifference w a b c u = thirdDifference w a c b u := by
  simp only [thirdDifference, mixedDifference, map_mul, starRingEnd_self_apply,
    add_left_comm, add_comm]
  ring

omit [Fintype A] in
private theorem thirdDifference_cycle (w : A → ℂ) (a b c u : A) :
    thirdDifference w a b c u = thirdDifference w b c a u := by
  simp only [thirdDifference, mixedDifference, map_mul, starRingEnd_self_apply,
    add_left_comm, add_comm]
  ring

omit [Fintype A] in
private theorem thirdDifference_eq_one_iff (w : A → ℂ) (unit : ∀ u, ‖w u‖ = 1) (a b c u : A) :
    thirdDifference w a b c u = 1 ↔ mixedDifference w a b (u + c) = mixedDifference w a b u := by
  let v := mixedDifference w a b (u + c)
  have normOne : ‖v‖ = 1 := by simp [v, mixedDifference, unit]
  have prod : v * conj v = 1 := by rw [Complex.mul_conj', normOne]; norm_num
  change mixedDifference w a b u * conj v = 1 ↔ v = mixedDifference w a b u
  rw [← prod, mul_left_inj' (by simp [norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [normOne]; exact one_ne_zero)])]
  exact eq_comm

variable {I : Type*} [Fintype I] {spectrum : I ↪ AddChar A ℂ}

/-- The physical star cube yields simultaneous phase and support
closure for each pair of charts under finite raw type. -/
theorem closesWithPhase_of_finite_rays {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) (torsion : ∀ i j, H i j ^ period = 1)
    (anchor : Fin q)
    (anchor₁ : ∀ z, universalStar H anchor anchor z = if z = anchor then 1 else 0)
    (anchor₂ : ∀ u, universalStar H u anchor anchor = if u = anchor then 1 else 0)
    (anchor₃ : ∀ v, universalStar H anchor v anchor = if v = anchor then 1 else 0)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (support : CubeStarSupport (universalStar H) row₁ row₂ row₃) (phase : I → ℂ)
    (values : ∀ a b c, universalStar H (row₁ a) (row₂ b) (row₃ c) =
      spectrumAverage spectrum phase (2 • b.val - a.val - c.val))
    (phaseUnit : ∀ t, ‖phase t‖ = 1) (bent : ∀ x, ‖spectrumSum spectrum phase x‖ ^ 2 = (Fintype.card I : ℝ))
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (odd₂ : Odd (Nat.card side₂)) (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    first.ClosesWithPhase second third phase ∧ first.ClosesWithPhase third second phase ∧
      second.ClosesWithPhase third first phase := by
  let size := (Fintype.card side₃ : ℝ)
  let scale := (Real.sqrt size)⁻¹
  let G := spectrumSum spectrum phase
  let w (x : A) := (scale : ℂ) * G x
  have sizePos : 0 < size := by
    change (0 : ℝ) < Fintype.card side₃
    exact_mod_cast Fintype.card_pos (α := side₃)
  have scalePos : 0 < scale := inv_pos.mpr (Real.sqrt_pos.2 sizePos)
  have scaleSq : scale ^ 2 = size⁻¹ := by
    change ((Real.sqrt size)⁻¹) ^ 2 = _
    rw [inv_pow, Real.sq_sqrt sizePos.le]
  have card₁ : Fintype.card I = Fintype.card side₁ := (Fintype.card_congr first.coords).trans AddChar.card_eq
  have card₂ : Fintype.card I = Fintype.card side₂ := (Fintype.card_congr second.coords).trans AddChar.card_eq
  have card₃ : Fintype.card I = Fintype.card side₃ := (Fintype.card_congr third.coords).trans AddChar.card_eq
  have unit (x : A) : ‖w x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖(scale : ℂ) * G x‖ ^ 2 = 1 ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg scalePos.le,
      mul_pow, scaleSq, show ‖G x‖ ^ 2 = _ from bent x, card₃, one_pow]
    exact inv_mul_cancel₀ sizePos.ne'
  have normalized (a : side₁) (b : side₂) (c : side₃) :
      universalStar H (row₁ a) (row₂ b) (row₃ c) = (scale : ℂ) * w (2 • b.val - a.val - c.val) := by
    rw [values, spectrumAverage, div_eq_mul_inv, card₃]
    change G _ * ((Fintype.card side₃ : ℂ)⁻¹) = (scale : ℂ) * ((scale : ℂ) * G _)
    rw [← mul_assoc, ← pow_two, ← Complex.ofReal_pow, scaleSq, Complex.ofReal_inv]
    change G _ * _ = ((Fintype.card side₃ : ℝ) : ℂ)⁻¹ * G _
    rw [Complex.ofReal_natCast, mul_comm]
  have actual := mixedPeriodic_of_finite_rays R embed H entry period positive leftPeriod rightPeriod torsion
    anchor anchor₁ anchor₂ anchor₃ row₁ row₂ row₃ support w scale scaleSq normalized unit
    (card₁.symm.trans card₃) (card₂.symm.trans card₃) odd₂ (covers_of_sup_eq_top span odd₂) finite
  have scaleDifference (a b x : A) : mixedDifference w a b x = (scale : ℂ) ^ 4 * mixedDifference G a b x := by
    simp only [mixedDifference, w, map_mul, Complex.conj_ofReal]
    ring
  have unscale (a b c x : A) (same : mixedDifference w a b (x + c) = mixedDifference w a b x) :
      mixedDifference G a b (x + c) = mixedDifference G a b x :=
    mul_left_cancel₀ (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr scalePos.ne')) (by simpa only [scaleDifference] using same)
  have thirdOne (a : side₁) (b : side₂) (c : side₃) (x : A) : thirdDifference w a.val b.val c.val x = 1 :=
    (thirdDifference_eq_one_iff w unit a.val b.val c.val x).2 (actual a b x c)
  refine ⟨(SpectrumChart.mixedPeriodic_iff_closesWithPhase side₁ side₂ side₃
    first second third restrict₁ restrict₂ restrict₃ phase phaseUnit bent).mp (fun a b x c =>
      unscale a.val b.val c.val x (actual a b x c)), ?_, ?_⟩
  · apply (SpectrumChart.mixedPeriodic_iff_closesWithPhase side₁ side₃ side₂
      first third second restrict₁ restrict₃ restrict₂ phase phaseUnit bent).mp
    intro a c x b
    apply unscale
    exact (thirdDifference_eq_one_iff w unit a.val c.val b.val x).mp
      ((thirdDifference_swap_last w a.val b.val c.val x).symm.trans (thirdOne a b c x))
  · apply (SpectrumChart.mixedPeriodic_iff_closesWithPhase side₂ side₃ side₁
      second third first restrict₂ restrict₃ restrict₁ phase phaseUnit bent).mp
    intro b c x a
    apply unscale
    exact (thirdDifference_eq_one_iff w unit b.val c.val a.val x).mp
      ((thirdDifference_cycle w a.val b.val c.val x).symm.trans (thirdOne a b c x))

end SymPlGH.TwoSorted.StarCube
