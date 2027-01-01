module

public import SymPlGH.Paper.Section14StepsSquareRangeWire
public import SymPlGH.Paper.ChordTestFiniteType
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwapTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chord test for the square classes (the proof of Lemma 14.15)

The classes of proportional rows (columns) of `C^{∘2}` are the square classes of the left (right) side
(`proportional_rows_iff`, `proportional_cols_iff`); so Lemma 9.8 for `C` and the power `2`, from finitely
many lines at two terminals of one side, is the chord test on the columns and on the rows for the square
classes (`chordCols_of_finite`, `chordRows_of_finite`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.TwoSorted

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ}

namespace SquareClasses

variable (Q : SquareClasses C Cl)

/-- Two rows of `C^{∘2}` are proportional iff the two left colours have one square class. -/
theorem proportional_rows_iff (hC : C.IsHadamard) (x y : ι) :
    PoweredColumnsProportional Cᵀ 2 x y ↔ Q.clL x = Q.clL y := by
  constructor
  · rintro ⟨u, hu, h⟩
    by_contra hne
    have s1 : ∑ i, star (C x i ^ 2) * C y i ^ 2 = u * (Fintype.card ι : ℂ) := by
      have e : ∀ i, star (C x i ^ 2) * C y i ^ 2 = u := fun i => by
        have := h i
        simp only [transpose_apply] at this
        rw [this, star_pow, ← mul_assoc, mul_comm _ u, mul_assoc, ← mul_pow, habs hC x i, one_pow, mul_one]
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have s2 : ∑ i, star (C x i ^ 2) * C y i ^ 2 = 0 := by
      have e : ∀ i, star (C x i ^ 2) * C y i ^ 2 =
          (star (Q.α x) * Q.α y) * (Q.K (Q.clL y) (Q.clR i) * star (Q.K (Q.clL x) (Q.clR i))) := fun i => by
        rw [Q.sq, Q.sq, star_mul', star_mul']
        have := Q.β_unit i
        linear_combination (star (Q.α x) * Q.α y * Q.K (Q.clL y) (Q.clR i) * star (Q.K (Q.clL x) (Q.clR i))) * this
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum,
        Q.sum_clR (fun J => Q.K (Q.clL y) J * star (Q.K (Q.clL x) J)), Q.K_row, if_neg (Ne.symm hne)]
      simp
    have hn : (Fintype.card ι : ℂ) ≠ 0 := by
      have : Nonempty ι := ⟨x⟩
      exact_mod_cast Fintype.card_ne_zero
    have hu0 : u ≠ 0 := by
      intro h0
      have := Unitary.star_mul_self_of_mem hu
      rw [h0] at this; simp at this
    rw [s1] at s2
    exact mul_ne_zero hu0 hn s2
  · intro hxy
    refine ⟨Q.α y * star (Q.α x), mul_mem ?_ (Unitary.star_mem ?_), fun i => ?_⟩
    · rw [Unitary.mem_iff_star_mul_self]; exact Q.α_unit y
    · rw [Unitary.mem_iff_star_mul_self]; exact Q.α_unit x
    · simp only [transpose_apply]
      rw [Q.sq, Q.sq, hxy]
      have := Q.α_unit x
      linear_combination (-(Q.α y * Q.β i * Q.K (Q.clL y) (Q.clR i))) * this

/-- Two columns of `C^{∘2}` are proportional iff the two right colours have one square class. -/
theorem proportional_cols_iff (hC : C.IsHadamard) (x y : ι) :
    PoweredColumnsProportional C 2 x y ↔ Q.clR x = Q.clR y := by
  constructor
  · rintro ⟨u, hu, h⟩
    by_contra hne
    have s1 : ∑ i, star (C i x ^ 2) * C i y ^ 2 = u * (Fintype.card ι : ℂ) := by
      have e : ∀ i, star (C i x ^ 2) * C i y ^ 2 = u := fun i => by
        rw [h i, star_pow, ← mul_assoc, mul_comm _ u, mul_assoc, ← mul_pow, habs hC i x, one_pow, mul_one]
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have s2 : ∑ i, star (C i x ^ 2) * C i y ^ 2 = 0 := by
      have e : ∀ i, star (C i x ^ 2) * C i y ^ 2 =
          (star (Q.β x) * Q.β y) * (star (Q.K (Q.clL i) (Q.clR x)) * Q.K (Q.clL i) (Q.clR y)) := fun i => by
        rw [Q.sq, Q.sq, star_mul', star_mul']
        have := Q.α_unit i
        linear_combination (star (Q.β x) * Q.β y * star (Q.K (Q.clL i) (Q.clR x)) * Q.K (Q.clL i) (Q.clR y)) * this
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum,
        Q.sum_clL (fun I => star (Q.K I (Q.clR x)) * Q.K I (Q.clR y)), Q.K_col, if_neg hne]
      simp
    have hn : (Fintype.card ι : ℂ) ≠ 0 := by
      have : Nonempty ι := ⟨x⟩
      exact_mod_cast Fintype.card_ne_zero
    have hu0 : u ≠ 0 := by
      intro h0
      have := Unitary.star_mul_self_of_mem hu
      rw [h0] at this; simp at this
    rw [s1] at s2
    exact mul_ne_zero hu0 hn s2
  · intro hxy
    refine ⟨Q.β y * star (Q.β x), mul_mem ?_ (Unitary.star_mem ?_), fun i => ?_⟩
    · rw [Unitary.mem_iff_star_mul_self]; exact Q.β_unit y
    · rw [Unitary.mem_iff_star_mul_self]; exact Q.β_unit x
    · rw [Q.sq, Q.sq, hxy]
      have := Q.β_unit x
      linear_combination (-(Q.α i * Q.β y * Q.K (Q.clL i) (Q.clR y))) * this

theorem exists_mem_fibre (cl : ι → Cl) (fib : ∀ J, (Finset.univ.filter fun y => cl y = J).card = Q.t) (J : Cl) :
    ∃ y, cl y = J := by
  have h := fib J
  have : (Finset.univ.filter fun y => cl y = J).Nonempty := by
    rw [← Finset.card_pos, h]; exact Q.t_pos
  obtain ⟨y, hy⟩ := this
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

end SquareClasses

section Datum

open SymPlGH.Paper.StepsFiveWire

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

/-- **The chord test on the columns** for the left square classes, from finitely many lines at two right
terminals (Lemma 9.8 for `C` and the power `2`). -/
theorem chordCols_of_finite (Q : SquareClasses (blockMatrix D) Cl) (had : (blockMatrix D).IsHadamard)
    {period : ℕ} (positive : 0 < period) (roots : ∀ x y, blockMatrix D x y ^ period = 1)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => true)).Finite) :
    ChordCols (blockMatrix D) Q.clL := by
  classical
  obtain ⟨-, -, h⟩ := chordTest_of_finiteType D.residuePalette (blockMatrix D)ᵀ had.transpose
    (fun i x => rfl) 2 period positive (fun i x => roots x i) leftDivides rightDivides finite
  intro y yh
  rcases h y yh with c | c
  · left
    intro x x' hx
    exact c x x' ((Q.proportional_rows_iff had x x').mpr hx)
  · right
    intro I
    obtain ⟨x0, hx0⟩ := Q.exists_mem_fibre Q.clL Q.fibL I
    have e : Finset.univ.filter (fun x => Q.clL x = I) =
        Finset.univ.filter (PoweredColumnsProportional (blockMatrix D)ᵀ 2 x0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Q.proportional_rows_iff had x0 x, hx0]
      exact eq_comm
    rw [e]
    exact c x0

/-- **The chord test on the rows** for the right square classes, from finitely many lines at two left
terminals (Lemma 9.8 for the transposed matrix and the power `2`). -/
theorem chordRows_of_finite (Q : SquareClasses (blockMatrix D) Cl) (had : (blockMatrix D).IsHadamard)
    {period : ℕ} (positive : 0 < period) (roots : ∀ x y, blockMatrix D x y ^ period = 1)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => false)).Finite) :
    ChordRows (blockMatrix D) Q.clR := by
  classical
  have finT := ResidueBoundaryGadget.finite_rays_transpose D.residuePalette (fun _ : Fin 2 => false)
    (fun _ : Fin 2 => true) (fun _ => rfl) finite
  obtain ⟨-, -, h⟩ := chordTest_of_finiteType D.residuePalette.transpose (blockMatrix D) had
    (fun i x => rfl) 2 period positive roots rightDivides leftDivides finT
  intro x z
  rcases h z x with c | c
  · left
    intro y y' hy
    exact c y y' ((Q.proportional_cols_iff had y y').mpr hy)
  · right
    intro J
    obtain ⟨y0, hy0⟩ := Q.exists_mem_fibre Q.clR Q.fibR J
    have e : Finset.univ.filter (fun y => Q.clR y = J) =
        Finset.univ.filter (PoweredColumnsProportional (blockMatrix D) 2 y0) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Q.proportional_cols_iff had y0 y, hy0]
      exact eq_comm
    rw [e]
    exact c y0

end Datum

end SymPlGH.Paper.StepsSquareRange
