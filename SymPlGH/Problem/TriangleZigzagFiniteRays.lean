module

public import SymPlGH.Problem.TriangleZigzagValue
public import SymPlGH.Problem.ResidueParallelPowerRays
public import SymPlGH.Problem.Odd.OddSweepBentMidpoint
public import SymPlGH.Problem.Odd.OddSweepMatrixReadout
public import SymPlGH.Problem.Binary.BinaryLeftOpenPowers

/-!
# Finite rays and the six-row prism

The two-step diagonal of the normalized transfer is read at the
two ports. A diagonal of strictly intermediate modulus and a
unit diagonal give different nonzero moduli in the same gadget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators Matrix ComplexConjugate

variable {l r : ℕ} {P : Presentation l r}

/-- The normalized two-step transfer at the given pair of row colours. -/
def twoStepDiagonal (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (colour : Fin 2 → Fin l) : P.field.K :=
  (transfer tables ^ 2) (colour 0, colour 1) (colour 0, colour 1)

/-- The equal-row state is fixed with weight one if each normalized
column fixes the third colour when its first two colours agree. -/
theorem twoStepDiagonal_eq_one_of_equal_row_columns
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K) (a : Fin l)
    (columns : ∀ p b, tables p a a b = if b = a then 1 else 0) :
    twoStepDiagonal tables (fun _ => a) = 1 := by
  have row (s : Fin l × Fin l) : transfer tables (a, a) s = if s = (a, a) then 1 else 0 := by
    change (∑ y : Fin l, tables 1 a a y * tables 2 a y s.1 * tables 0 y s.1 s.2) = _
    rw [Finset.sum_eq_single a]
    · rcases s with ⟨b, c⟩
      rw [columns, ite_eq_left rfl, one_mul, columns]
      by_cases hb : b = a
      · subst b
        simp [columns]
      · simp [hb, Prod.mk.injEq]
    · intro y _ hy
      simp [columns, hy]
    · simp
  change (transfer tables ^ 2) (a, a) (a, a) = 1
  rw [pow_two, Matrix.mul_apply, Finset.sum_eq_single (a, a)]
  · simp [row]
  · intro b _ hb
    simp [row, hb]
  · simp

/-- A set of states preserved by the transfer can be used to
compute its squared diagonal in the original order of indices. -/
theorem twoStepDiagonal_eq_restrictedSquare {X : Type*} [Fintype X] [DecidableEq X]
    (embed : P.field.K →+* ℂ) (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (position : X ↪ Fin l × Fin l)
    (preserved : ∀ x y, y ∉ Set.range position → transfer tables (position x) y = 0) (x : X) :
    embed (twoStepDiagonal tables ![(position x).1, (position x).2]) =
      ((((transfer tables).submatrix position position).map embed) ^ 2) x x := by
  let T := transfer tables
  let U := (T.submatrix position position).map embed
  have raw : twoStepDiagonal tables ![(position x).1, (position x).2] =
      ∑ y : X, T (position x) (position y) * T (position y) (position x) := by
    change (T ^ 2) (position x) (position x) = _
    rw [pow_two, Matrix.mul_apply]
    have trim : (∑ y : Fin l × Fin l, T (position x) y * T y (position x)) =
        ∑ y ∈ Finset.univ.map position, T (position x) y * T y (position x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ missing
      have outside : y ∉ Set.range position := by
        rintro ⟨z, rfl⟩
        exact missing (Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩)
      rw [show T (position x) y = 0 from preserved x y outside, zero_mul]
    rw [trim, Finset.sum_map]
  have embedded : embed (∑ y : X, T (position x) (position y) * T (position y) (position x)) =
      (U ^ 2) x x := by
    rw [map_sum, pow_two, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    simp only [U, Matrix.map_apply, Matrix.submatrix_apply, map_mul]
  first | rw [raw, embedded] | (rw [raw]; dsimp only; rw [embedded])

/-- An intermediate two-step diagonal obstructs finite raw type.
Parallel powers of the six-row prism compare its nonzero moduli. -/
theorem not_finite_rays_of_intermediate_diagonal
    (R : ResiduePalette P) (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : P.field.K →+* ℂ) (scale : P.field.K) (scale_ne : scale ≠ 0)
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (normalize : ∀ p a b c, columnTable P period p a b c = scale * tables p a b c)
    (a : Fin l) (anchor : embed (twoStepDiagonal tables (fun _ => a)) = 1)
    (b : Fin 2 → Fin l)
    (intermediate : 0 < ‖embed (twoStepDiagonal tables b)‖ ∧
      ‖embed (twoStepDiagonal tables b)‖ < 1) :
    ¬ (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite := by
  intro finite
  let G := residueGadget R 0 period positive leftPeriod rightPeriod
  let encode (c : Fin 2 → Fin l) : Fin 2 → Fin l ⊕ Fin r := fun i => .inl (c i)
  let d := ‖embed scale‖ ^ 6
  have pos : 0 < d := pow_pos (norm_pos_iff.mpr ((map_ne_zero embed).mpr scale_ne)) _
  have readout (c : Fin 2 → Fin l) :
      ‖embed (G.tensor (encode c))‖ = d * ‖embed (twoStepDiagonal tables c)‖ := by
    have value : G.tensor (encode c) = scale ^ 6 * twoStepDiagonal tables c :=
      tensor_eq_scaledTransferPower R 0 period positive leftPeriod rightPeriod c scale tables normalize
    rw [value, map_mul, map_pow, norm_mul, norm_pow]
  have first : ‖embed (G.tensor (encode (fun _ => a)))‖ = d := by
    rw [readout, anchor, norm_one, mul_one]
  have live (c : Fin 2 → Fin l) (h : 0 < ‖embed (G.tensor (encode c))‖) :
      G.tensor (encode c) ≠ 0 :=
    (map_ne_zero embed).mp (norm_pos_iff.mp h)
  have same := G.equal_nonzero_moduli_of_finite_power_rays embed finite
    (G.exists_tensor_power_of_unmarked_left (fun _ => rfl) (fun _ => rfl))
    (live b (by rw [readout]; exact mul_pos pos intermediate.1))
    (live (fun _ => a) (by rw [first]; exact pos))
  rw [readout, first] at same
  exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_left intermediate.2 pos)
    (mul_one d)).ne same

/-- A normalized cube readout of an odd sweep obstructs finite raw
type for the actual prism. The chart supplies its translated phases
and the nonzero trace of their two-step readout. -/
theorem not_finite_rays_of_bent_oddSweep {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [AddCommGroup A]
    (R : ResiduePalette P) (period : ℕ) (odd : Odd period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : P.field.K →+* ℂ) (scale : P.field.K) (scale_ne : scale ≠ 0)
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (normalize : ∀ p a b c, columnTable P period p a b c = scale * tables p a b c)
    (a : Fin l) (anchor : embed (twoStepDiagonal tables (fun _ => a)) = 1)
    (position : X → Fin 2 → Fin l)
    (step : S → S) (legs : S ≃ A × A) (half : A → A)
    (phase : X → S → ℂ) (spectrum : X → A → ℂ)
    (returns : ∀ t, ∃ k : ℕ, (step^[2 * k + 1]) t = t)
    (phasePeriod : ∀ x t, phase x t ^ period = 1)
    (trivial : ∀ x, ∃ t, phase x t * phase x (step t) = 1)
    (shape : ∀ x t, phase x t * (spectrum x (legs t).1 * spectrum x (legs t).2) =
      spectrum x (half ((legs t).1 + (legs t).2)) ^ 2)
    (unit : ∀ x b, ‖spectrum x b‖ = 1) (large : 1 < Fintype.card A)
    (bent : ∀ x, ‖∑ b, spectrum x b‖ ^ 2 = (Fintype.card A : ℝ))
    (readout : ∀ x, embed (twoStepDiagonal tables (position x)) = sweepDiagonal step (phase x))
    (trace : (∑ x, sweepDiagonal step (phase x)) ≠ 0) :
    ¬ (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite := by
  obtain ⟨x, hx⟩ := exists_intermediate_sweepDiagonal_of_bent step legs half phase spectrum returns
    period odd phasePeriod trivial shape unit large bent trace
  exact not_finite_rays_of_intermediate_diagonal R period odd.pos leftPeriod rightPeriod
    embed scale scale_ne tables normalize a anchor (position x) (by simpa only [readout] using hx)

end SymPlGH.TwoSorted.TriangleZigzag
