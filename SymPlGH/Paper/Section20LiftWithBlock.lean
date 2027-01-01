module

public import SymPlGH.Paper.FormHardnessMultiplicities
public import SymPlGH.Paper.FormHardnessMultiplicitiesSorted
public import SymPlGH.Paper.WithoutMagnitudes

/-!
# The lift with multiplicities is the block without magnitudes

For a nonbipartite block with the profile law and admissible multiplicities `ν`, the presentation `I.liftWith ν hν`
of Section 20 is the block without magnitudes `B̂` as printed: for the colour `x_C` of each twin class `C` the row of
`C` at the level of the first colour, the magnitude `ρ(x) = |B(x, ·)| / |B(x_C, ·)|`, its colours are the pairs of a
colour `x` and a number below `ν` at the level of `x` (one multiplicity for each magnitude), and its entry at copies of
`x` and `y` is `B(x, y) / (ρ(x) ρ(y))` (`liftWith_withoutMagnitudes`).
The same holds on each side of a bipartite block with named sides and the profile law on both sides
(`SortedLift.Input.liftWith_withoutMagnitudes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Paper.FormHardness
open scoped BigOperators Classical

variable {q : ℕ} (I : Input q) (ν : Fin I.n → ℕ) (hν : AdmissibleProfileMultiplicity I.p ν)

/-- The colour of the class of `x` at the level of the first colour: `x_C`. -/
def classColour (x : Fin q) : Fin q := I.atRef (I.o x)

theorem classColour_class (x : Fin q) : twinClassOf I.M (I.classColour x) = twinClassOf I.M x := by
  unfold classColour
  rw [I.atRef_class, I.o_spec]

theorem classColour_eq {x x' : Fin q} (h : twinClassOf I.M x = twinClassOf I.M x') :
    I.classColour x = I.classColour x' := by
  unfold classColour
  rw [I.o_eq_of_class h]

theorem L_classColour (x : Fin q) : I.L (I.classColour x) = I.L I.ostar := I.atRef_L _

/-- The square of the base is the quotient of the levels by the level of the first colour. -/
theorem base_sq_ostar (x : Fin q) : I.base x ^ 2 = I.L x / I.L I.ostar := by
  unfold base
  have h1 := I.β_sq (I.atLevel x)
  have h2 := I.β_sq I.ostar
  have ho : I.o (I.atLevel x) = I.o I.ostar := I.o_eq_of_class (I.atLevel_class x)
  rw [ho, I.atLevel_L] at h1
  rw [div_pow, h1, h2]
  have hL := (I.L_pos (I.o I.ostar)).ne'
  have hL' := (I.L_pos I.ostar).ne'
  field_simp

/-- The base of a colour is the quotient of its row norm by that of `x_C`. -/
theorem base_eq_sqrt (x : Fin q) :
    ((I.base x : ℚ) : ℝ) = Real.sqrt (rowLevel I.A x) / Real.sqrt (rowLevel I.A (I.classColour x)) := by
  rw [I.rowLevel_eq, I.rowLevel_eq, I.L_classColour, ← Real.sqrt_div' _ (by exact_mod_cast (I.L_pos I.ostar).le)]
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by exact_mod_cast I.base_pos x)]
  have h := I.base_sq_ostar x
  have : ((I.base x : ℚ) : ℝ) ^ 2 = ((I.L x : ℚ) : ℝ) / ((I.L I.ostar : ℚ) : ℝ) := by
    rw [← Rat.cast_pow, h, Rat.cast_div]
  rw [← this]
  ring

/-- The colour of an expansion colour of the lift with multiplicities `ν`. -/
def withE (i : Fin (Fintype.card (MomentExpansionColor
    (MultiplicityFibre (I.dataWith ν hν).level (I.dataWith ν hν).multiplicity)))) : Fin q :=
  (momentExpansionFinEquiv i).2.1.val

/-- **The lift with multiplicities `ν` is the table on copies divided by the bases.** -/
theorem liftWith_entry : (EdgeProblem.ordinary (I.liftWith ν hν)).entry =
    copyTable I.A (I.withE ν hν) (I.withE ν hν) I.w I.w := by
  funext i j
  have h := m1CopyEntry I.P (I.dataWith ν hν) (momentExpansionFinEquiv i) (momentExpansionFinEquiv j)
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  change I.ι ((I.liftWith ν hν).interaction.table i j) =
    I.A (I.withE ν hν i) (I.withE ν hν j) * I.w (I.withE ν hν i) * I.w (I.withE ν hν j)
  have hb : ∀ z : MomentExpansionColor (MultiplicityFibre (I.dataWith ν hν).level (I.dataWith ν hν).multiplicity),
      (I.dataWith ν hν).base ((I.dataWith ν hν).level z.1 z.2.1) = ((I.base z.2.1.val : ℚ) : I.P.field.K) := by
    intro z
    change ((I.b (I.levIdx z.2.1.val) : ℚ) : I.P.field.K) = _
    rw [I.b_levIdx]
  rw [hb, hb] at h
  have bne : ∀ z, ((I.base z : ℚ) : I.P.field.K) ≠ 0 := fun z hz => by
    have := congrArg I.ι hz
    rw [map_ratCast, map_zero] at this
    exact (I.base_pos z).ne' (by exact_mod_cast this)
  have : (I.liftWith ν hν).interaction.table i j = I.M.table (I.withE ν hν i) (I.withE ν hν j) /
      (((I.base (I.withE ν hν i) : ℚ) : I.P.field.K) * ((I.base (I.withE ν hν j) : ℚ) : I.P.field.K)) := by
    rw [eq_div_iff (mul_ne_zero (bne _) (bne _))]
    exact h.symm
  rw [this, map_div₀, map_mul, map_ratCast, map_ratCast]
  simp only [w, a_apply, withE]
  field_simp

/-- The expansion colours of the lift with multiplicities `ν`: a colour `x` with a number below `ν` at its level. -/
def withSigma : MomentExpansionColor
    (MultiplicityFibre (I.dataWith ν hν).level (I.dataWith ν hν).multiplicity) ≃
    Σ x : Fin q, Fin (ν (I.levIdx x)) where
  toFun z := ⟨z.2.1.val, z.2.2⟩
  invFun z := ⟨twinClassIndex I.M z.1, ⟨⟨z.1, rfl⟩, z.2⟩⟩
  left_inv := by
    rintro ⟨c, ⟨x, hx⟩, k⟩
    subst hx
    rfl
  right_inv _ := rfl

/-- The colours of the lift with multiplicities `ν`: a colour `x` with a number below `ν` at its level. -/
def withColours : Fin (Fintype.card (MomentExpansionColor
    (MultiplicityFibre (I.dataWith ν hν).level (I.dataWith ν hν).multiplicity))) ≃
    Σ x : Fin q, Fin (ν (I.levIdx x)) :=
  momentExpansionFinEquiv.trans (I.withSigma ν hν)

theorem withColours_fst (i : Fin (Fintype.card (MomentExpansionColor
    (MultiplicityFibre (I.dataWith ν hν).level (I.dataWith ν hν).multiplicity)))) :
    (I.withColours ν hν i).1 = I.withE ν hν i := rfl

/-- **The lift with multiplicities `ν` is the block without magnitudes** (Section 20). With the colour `x_C` of each
twin class `C` its row at the level of the first colour, and the magnitudes `ρ(x) = |B(x, ·)| / |B(x_C, ·)|`: the
colours of the lift are the pairs of a colour `x` of `B` and a number below its multiplicity, which depends only on
the magnitude of `x`; and the entry at copies of `x` and `y` is `B(x, y) / (ρ(x) ρ(y))`. -/
theorem liftWith_withoutMagnitudes :
    (∀ x, RowsProportional I.A x (I.classColour x)) ∧
    (∀ x x', RowsProportional I.A x x' → I.classColour x = I.classColour x') ∧
    (∀ x x', Real.sqrt (rowLevel I.A x) / Real.sqrt (rowLevel I.A (I.classColour x)) =
        Real.sqrt (rowLevel I.A x') / Real.sqrt (rowLevel I.A (I.classColour x')) → I.levIdx x = I.levIdx x') ∧
    ∀ i j, (EdgeProblem.ordinary (I.liftWith ν hν)).entry i j =
      I.A (I.withColours ν hν i).1 (I.withColours ν hν j).1 /
        (((Real.sqrt (rowLevel I.A (I.withColours ν hν i).1) /
            Real.sqrt (rowLevel I.A (I.classColour (I.withColours ν hν i).1)) : ℝ) : ℂ) *
          ((Real.sqrt (rowLevel I.A (I.withColours ν hν j).1) /
            Real.sqrt (rowLevel I.A (I.classColour (I.withColours ν hν j).1)) : ℝ) : ℂ)) := by
  refine ⟨fun x => (I.rowsProportional_iff_class x _).mpr (I.classColour_class x).symm,
    fun x x' h => I.classColour_eq ((I.rowsProportional_iff_class x x').mp h), fun x x' h => ?_, fun i j => ?_⟩
  · rw [← I.base_eq_sqrt, ← I.base_eq_sqrt] at h
    have hb : I.base x = I.base x' := by exact_mod_cast h
    have hL : I.L x = I.L x' := by
      have h1 := I.base_sq_ostar x
      have h2 := I.base_sq_ostar x'
      rw [hb] at h1
      rw [h1] at h2
      have hL0 := (I.L_pos I.ostar).ne'
      field_simp at h2
      exact h2
    unfold levIdx
    congr 2
  · rw [I.liftWith_entry, ← I.base_eq_sqrt, ← I.base_eq_sqrt]
    simp only [copyTable, w]
    push_cast
    rw [div_eq_mul_inv, mul_inv, mul_assoc]
    rfl

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Assembly
open scoped BigOperators Classical

namespace Shore

variable {l r : ℕ} (S : Shore l r)

/-- The colour of the class of `x` at the level of the reference row: `x_C`. -/
def classColour (x : Fin l) : Fin l := S.atRef (S.o x)

theorem o_classColour (x : Fin l) : S.o (S.classColour x) = S.o x := by
  unfold classColour
  rw [S.o_atRef, S.o_o]

theorem prop_classColour (x : Fin l) : RowsProportional S.A x (S.classColour x) :=
  (S.o_eq_iff _ _).mp (S.o_classColour x).symm

theorem classColour_eq {x x' : Fin l} (h : RowsProportional S.A x x') : S.classColour x = S.classColour x' := by
  unfold classColour
  rw [(S.o_eq_iff x x').mpr h]

/-- The base of a row is the quotient of its row norm by that of `x_C`. -/
theorem base_eq_sqrt (x : Fin l) :
    ((S.base x : ℚ) : ℝ) = Real.sqrt (rowLevel S.A x) / Real.sqrt (rowLevel S.A (S.classColour x)) := by
  rw [S.rowLevel_eq, S.rowLevel_eq, classColour, S.atRef_L,
    ← Real.sqrt_div' _ (by exact_mod_cast (S.L_pos S.ostar).le)]
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by exact_mod_cast S.base_pos x)]
  have h := S.b_sq (S.levIdx x)
  rw [S.b_levIdx, S.value_levIdx] at h
  have : ((S.base x : ℚ) : ℝ) ^ 2 = ((S.L x : ℚ) : ℝ) / ((S.L S.ostar : ℚ) : ℝ) := by
    rw [← Rat.cast_pow, h, Rat.cast_div]
  rw [← this]
  ring

/-- Rows with the same quotient of norms by that of `x_C` have the same level. -/
theorem levIdx_eq_of (x x' : Fin l)
    (h : Real.sqrt (rowLevel S.A x) / Real.sqrt (rowLevel S.A (S.classColour x)) =
      Real.sqrt (rowLevel S.A x') / Real.sqrt (rowLevel S.A (S.classColour x'))) : S.levIdx x = S.levIdx x' := by
  rw [← S.base_eq_sqrt, ← S.base_eq_sqrt] at h
  have hb : S.base x = S.base x' := by exact_mod_cast h
  have hL : S.L x = S.L x' := by
    have h1 := S.b_sq (S.levIdx x)
    have h2 := S.b_sq (S.levIdx x')
    rw [S.b_levIdx, S.value_levIdx, hb] at h1
    rw [S.b_levIdx, S.value_levIdx, h1] at h2
    have hL0 := (S.L_pos S.ostar).ne'
    field_simp at h2
    exact h2
  unfold levIdx
  congr 2

/-- The copies of a shore for multiplicities `ν`: a row `x` with a number below `ν` at its level. -/
def withSigma (ν : Fin S.n → ℕ) : S.CopiesWith ν ≃ Σ x : Fin l, Fin (ν (S.levIdx x)) where
  toFun z := ⟨z.2.1.val, z.2.2⟩
  invFun z := ⟨S.classIdx z.1, ⟨⟨z.1, rfl⟩, z.2⟩⟩
  left_inv := by
    rintro ⟨c, ⟨x, hx⟩, k⟩
    subst hx
    rfl
  right_inv _ := rfl

end Shore

namespace Input

variable {l r : ℕ} (I : Input l r)

/-- The colours on the left of the lift with multiplicities `νL`. -/
def withColoursL (νL : Fin I.rows.n → ℕ) :
    Fin (Fintype.card (I.rows.CopiesWith νL)) ≃ Σ x : Fin l, Fin (νL (I.rows.levIdx x)) :=
  (I.copiesLWith νL).trans (I.rows.withSigma νL)

/-- The colours on the right of the lift with multiplicities `νR`. -/
def withColoursR (νR : Fin I.cols.n → ℕ) :
    Fin (Fintype.card (I.cols.CopiesWith νR)) ≃ Σ y : Fin r, Fin (νR (I.cols.levIdx y)) :=
  (I.copiesRWith νR).trans (I.cols.withSigma νR)

/-- The block of the lift with multiplicities factors through the representatives. -/
theorem liftPresWith_block (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ) (i j) :
    (I.liftPresWith νL νR).block i j =
      I.rows.alg (I.rows.u (I.rows.classIdx (I.withColoursL νL i).1) ^ (0 + 1)) *
        I.rows.ξ (I.withColoursL νL i).1 *
      I.core 0 (I.rows.classIdx (I.withColoursL νL i).1) (I.cols.classIdx (I.withColoursR νR j).1) *
      (I.cols.alg (I.cols.u (I.cols.classIdx (I.withColoursR νR j).1) ^ (0 + 1)) *
        I.cols.ξ (I.withColoursR νR j).1) := by
  have hl : ((I.copiesLWith νL) i).1 = I.rows.classIdx (I.withColoursL νL i).1 :=
    ((I.copiesLWith νL) i).2.1.2.symm
  have hr : ((I.copiesRWith νR) j).1 = I.cols.classIdx (I.withColoursR νR j).1 :=
    ((I.copiesRWith νR) j).2.1.2.symm
  change I.rows.alg (I.rows.u ((I.copiesLWith νL) i).1 ^ (0 + 1)) * I.rows.ξ _ *
    I.core 0 ((I.copiesLWith νL) i).1 ((I.copiesRWith νR) j).1 *
    (I.cols.alg (I.cols.u ((I.copiesRWith νR) j).1 ^ (0 + 1)) * I.cols.ξ _) = _
  rw [hl, hr]
  rfl

/-- **The bipartite lift with multiplicities is the block without magnitudes** (Section 20). With the colour `x_C`
of each twin class `C` of rows its row at the level of the reference row, and likewise for the columns, and the
magnitudes `ρ(x) = |B(x, ·)| / |B(x_C, ·)|` and `ρ'(y) = |B(·, y)| / |B(·, y_C')|`: the colours of the lift are, on
the left, the pairs of a row `x` and a number below its multiplicity, which depends only on `ρ(x)`, on the right the
pairs of a column `y` and a number below its multiplicity, which depends only on `ρ'(y)`; and the entry at copies of
`x` and `y` is `B(x, y) / (ρ(x) ρ'(y))`. -/
theorem liftWith_withoutMagnitudes (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ) :
    (∀ x, RowsProportional I.rows.A x (I.rows.classColour x)) ∧
    (∀ x x', RowsProportional I.rows.A x x' → I.rows.classColour x = I.rows.classColour x') ∧
    (∀ y, RowsProportional I.cols.A y (I.cols.classColour y)) ∧
    (∀ y y', RowsProportional I.cols.A y y' → I.cols.classColour y = I.cols.classColour y') ∧
    (∀ x x', Real.sqrt (rowLevel I.rows.A x) / Real.sqrt (rowLevel I.rows.A (I.rows.classColour x)) =
        Real.sqrt (rowLevel I.rows.A x') / Real.sqrt (rowLevel I.rows.A (I.rows.classColour x')) →
      I.rows.levIdx x = I.rows.levIdx x') ∧
    (∀ y y', Real.sqrt (rowLevel I.cols.A y) / Real.sqrt (rowLevel I.cols.A (I.cols.classColour y)) =
        Real.sqrt (rowLevel I.cols.A y') / Real.sqrt (rowLevel I.cols.A (I.cols.classColour y')) →
      I.cols.levIdx y = I.cols.levIdx y') ∧
    ∀ i j, I.F.complexEmbedding ((I.liftPresWith νL νR).block i j) =
      I.rows.A (I.withColoursL νL i).1 (I.withColoursR νR j).1 /
        (((Real.sqrt (rowLevel I.rows.A (I.withColoursL νL i).1) /
            Real.sqrt (rowLevel I.rows.A (I.rows.classColour (I.withColoursL νL i).1)) : ℝ) : ℂ) *
          ((Real.sqrt (rowLevel I.cols.A (I.withColoursR νR j).1) /
            Real.sqrt (rowLevel I.cols.A (I.cols.classColour (I.withColoursR νR j).1)) : ℝ) : ℂ)) := by
  refine ⟨I.rows.prop_classColour, fun _ _ h => I.rows.classColour_eq h, I.cols.prop_classColour,
    fun _ _ h => I.cols.classColour_eq h, I.rows.levIdx_eq_of, I.cols.levIdx_eq_of, fun i j => ?_⟩
  rw [← I.rows.base_eq_sqrt, ← I.cols.base_eq_sqrt]
  rw [I.liftPresWith_block]
  set x := (I.withColoursL νL i).1
  set y := (I.withColoursR νR j).1
  unfold core
  rw [I.rows_o_mem, I.cols_o_mem, I.rows.u_classIdx, I.cols.u_classIdx]
  change _ = I.F.complexEmbedding (I.B x y) / _
  rw [I.b_factor x y, I.rows.lam_eq, I.cols.lam_eq, I.rows.β_split, I.cols.β_split]
  simp only [Shore.alg, map_mul, map_pow, pow_zero, map_one, mul_one]
  have e1 := I.rows.ι_alg (I.rows.base x)
  have e2 := I.cols.ι_alg (I.cols.base y)
  have e3 := I.rows.ι_alg (I.rows.unit x)
  have e4 := I.cols.ι_alg (I.cols.unit y)
  simp only [Shore.alg] at e1 e2 e3 e4
  change I.F.complexEmbedding (algebraMap ℚ I.F.K (I.rows.base x)) = _ at e1
  rw [e1, e2, e3, e4]
  have b1 : ((I.rows.base x : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (I.rows.base_pos x).ne'
  have b2 : ((I.cols.base y : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (I.cols.base_pos y).ne'
  push_cast
  field_simp

end Input

end SymPlGH.Structure.SortedLift
