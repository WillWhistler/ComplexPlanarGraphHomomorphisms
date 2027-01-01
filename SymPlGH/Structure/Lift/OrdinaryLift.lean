module

public import SymPlGH.Structure.Lift.OrdinaryProfile
public import SymPlGH.Problem.AmplitudeMultiplicityFiniteQuery

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ordinary lift

Lemma 20.5 in ordinary mode: at a specialized zero-free edge passing
the class tests, the record `CanonicalAmplitudeLiftData` with the
rational bases of `OrdinaryData`, the profile of `OrdinaryProfile` and the
multiplicities `ν_a = (D L_a)^k`. Its physical matrix repeats every colour
`ν` times and divides the entries by the two bases (`m1CopyEntry`).

* `Input.lifted`: the lift satisfies `LiftedTable` (Lemma 20.5, last
  paragraph): one class size, the rank test, root-of-unity twin ratios and
  phases.
* `Input.fp_of_lift`: Lemma 20.4, polynomial time descends from the lift
  (`CanonicalAmplitudeLiftData.algorithm_transfer`).
-/

noncomputable section

namespace SymPlGH.Structure.OrdinaryLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open scoped BigOperators Classical

variable {q : ℕ}

namespace Input

variable (I : Input q)

/-- The record of the ordinary forward step. -/
def data : CanonicalAmplitudeLiftData I.P I.n I.h :=
  m1Lift I.P I.h_pos (fun _ x => I.levIdx x.val) (fun a => ((I.b a : ℚ) : I.P.field.K)) I.ν
    (fun _ x => I.ξ x.val) (fun _ x => I.ξ_pow_h x.val) (fun c => ((I.u c : ℚ) : I.P.field.K))
    I.ω I.p
    (by
      intro c x
      change twinAmplitude I.M x.val = _
      have hu : I.u c = I.unit x.val := by
        have := I.u_index x.val
        rw [x.2] at this
        exact this
      rw [← lam, I.lam_eq, I.β_split, I.b_levIdx, hu]
      have : CharZero I.P.field.K := algebraRat.charZero _
      push_cast
      ring)
    (fun c r a => I.coefK_eq c r a) I.admissible

/-- The lifted presentation. -/
abbrev lift := I.data.presentation I.P

/-- The number of colours of the lift. -/
abbrev N : ℕ := Fintype.card (MomentExpansionColor (MultiplicityFibre I.data.level I.data.multiplicity))

/-- The original colour of a copy. -/
def E (i : Fin I.N) : Fin q := (momentExpansionFinEquiv i).2.1.val

/-- The copy map of the ordinary lift is surjective. -/
theorem E_surjective : Function.Surjective I.E := by
  intro x
  let c := twinClassIndex I.M x
  let col : MomentExpansionColor (MultiplicityFibre I.data.level I.data.multiplicity) :=
    ⟨c, ⟨⟨x, rfl⟩, ⟨0, I.ν_pos (I.levIdx x)⟩⟩⟩
  refine ⟨momentExpansionFinEquiv.symm col, ?_⟩
  show (momentExpansionFinEquiv (momentExpansionFinEquiv.symm col)).2.1.val = x
  rw [Equiv.apply_symm_apply]

/-- The inverse base at a colour. -/
def w (x : Fin q) : ℂ := ((I.base x : ℚ) : ℂ)⁻¹

/-- The copy weights of the ordinary lift are nonzero. -/
theorem w_ne_zero (x : Fin q) : I.w x ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (I.base_pos x).ne')

/-- The lift is the table on copies divided by the two bases. -/
theorem lift_entry : (EdgeProblem.ordinary I.lift).entry = copyTable I.A I.E I.E I.w I.w := by
  funext i j
  have h := m1CopyEntry I.P I.data (momentExpansionFinEquiv i) (momentExpansionFinEquiv j)
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  change I.ι ((I.lift).interaction.table i j) = I.A (I.E i) (I.E j) * I.w (I.E i) * I.w (I.E j)
  have hb : ∀ z : MomentExpansionColor (MultiplicityFibre I.data.level I.data.multiplicity),
      I.data.base (I.data.level z.1 z.2.1) = ((I.base z.2.1.val : ℚ) : I.P.field.K) := by
    intro z
    change ((I.b (I.levIdx z.2.1.val) : ℚ) : I.P.field.K) = _
    rw [I.b_levIdx]
  rw [hb, hb] at h
  have bne : ∀ z, ((I.base z : ℚ) : I.P.field.K) ≠ 0 := fun z hz => by
    have := congrArg I.ι hz
    rw [map_ratCast, map_zero] at this
    exact (I.base_pos z).ne' (by exact_mod_cast this)
  have : (I.lift).interaction.table i j = I.M.table (I.E i) (I.E j) /
      (((I.base (I.E i) : ℚ) : I.P.field.K) * ((I.base (I.E j) : ℚ) : I.P.field.K)) := by
    rw [eq_div_iff (mul_ne_zero (bne _) (bne _))]
    exact h.symm
  rw [this, map_div₀, map_mul, map_ratCast, map_ratCast]
  simp only [w, a_apply, E]
  field_simp

/-- The lift table is symmetric. -/
theorem lift_symm : transposeTable (copyTable I.A I.E I.E I.w I.w) =
    copyTable I.A I.E I.E I.w I.w := by
  rw [copyTable_transpose]
  congr 1
  funext x y
  exact I.a_symm y x

/-! ### One class size -/

/-- Copies satisfying a predicate of the original colour. -/
theorem card_copies (Q : Fin q → Prop) :
    (Finset.univ.filter (fun i => Q (I.E i))).card =
      ∑ x, if Q x then I.ν (I.levIdx x) else 0 := by
  classical
  let Col := MomentExpansionColor (MultiplicityFibre I.data.level I.data.multiplicity)
  rw [← Finset.card_map momentExpansionFinEquiv.toEmbedding]
  have hmap : (Finset.univ.filter (fun i => Q (I.E i))).map momentExpansionFinEquiv.toEmbedding =
      Finset.univ.filter (fun z : Col => Q z.2.1.val) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, E]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hz
      exact ⟨momentExpansionFinEquiv.symm z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by erw [Equiv.apply_symm_apply]; exact hz⟩, by simp⟩
  rw [hmap, Finset.card_filter]
  rw [Fintype.sum_sigma]
  simp only [MultiplicityFibre, Fintype.sum_sigma]
  have inner : ∀ (c : I.Cl) (x : TwinFiber I.M c),
      (∑ _j : Fin (I.data.multiplicity (I.data.level c x)),
        if Q x.val then 1 else 0) = if Q x.val then I.ν (I.levIdx x.val) else 0 := by
    intro c x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    change I.ν (I.levIdx x.val) * _ = _
    split_ifs <;> simp
  simp only [inner]
  rw [← (originalTwinExpansionEquiv I.M).symm.sum_comp]
  rw [Fintype.sum_sigma]
  rfl

/-- The row class size of the lift is the weighted level count. -/
theorem rowClassSize_lift (i : Fin I.N) :
    rowClassSize (copyTable I.A I.E I.E I.w I.w) i =
      ∑ a, I.ν a * levelCount I.A (I.E i) (I.value a : ℝ) := by
  rw [rowClassSize_copyTable I.A I.E I.E I.w I.w I.E_surjective I.w_ne_zero I.w_ne_zero,
    I.card_copies (fun x => RowsProportional I.A x (I.E i))]
  unfold levelCount
  simp only [Finset.card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  · by_cases hx : RowsProportional I.A x (I.E i)
    · simp only [hx, ite_true, true_and]
      rw [Finset.sum_eq_single (I.levIdx x)]
      · rw [rowLevel_eq, ← I.value_levIdx x]
        simp
      · intro a _ ha
        have : rowLevel I.A x ≠ (I.value a : ℝ) := by
          rw [rowLevel_eq, ← I.value_levIdx x]
          exact fun h => ha (I.value_injective (by exact_mod_cast h)).symm
        simp [this]
      · simp
    · simp [hx]

/-! ### The lift is a lifted table -/

/-- The embedded phase ratios have finite order. -/
theorem ξ_torsion' (x : Fin q) : IsOfFinOrder (I.ι (I.ξ x)) := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.ξ_torsion x)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hp, map_one]⟩

/-- The copy table of the ordinary lift is a lifted table. -/
theorem liftedCopy (rankTest : RankTest I.A) : LiftedTable (copyTable I.A I.E I.E I.w I.w) := by
  have N_pos : 0 < I.N := by
    obtain ⟨i, _⟩ := I.E_surjective ⟨0, I.positive⟩
    exact Fin.pos i
  have rowUniform : ∀ i i', rowClassSize (copyTable I.A I.E I.E I.w I.w) i =
      rowClassSize (copyTable I.A I.E I.E I.w I.w) i' := by
    intro i i'
    rw [rowClassSize_lift, rowClassSize_lift]
    apply Finset.sum_congr rfl
    intro a _
    rw [I.levelCount_eq (I.E i) (I.E i')]
  have count : rowClassCount (copyTable I.A I.E I.E I.w I.w) = rowClassCount I.A :=
    rowClassCount_copyTable I.A I.E I.E I.w I.w I.E_surjective I.E_surjective
      I.w_ne_zero I.w_ne_zero
  have rank : (Matrix.of (copyTable I.A I.E I.E I.w I.w)).rank = (Matrix.of I.A).rank :=
    rank_copyTable I.A I.E I.E I.w I.w I.E_surjective I.E_surjective I.w_ne_zero I.w_ne_zero
  have twins : RowTwinRatiosTorsion (copyTable I.A I.E I.E I.w I.w) := by
    intro i i' c hrow
    have ratio := copyTable_ratio I.A I.E I.E I.w I.w I.E_surjective I.w_ne_zero I.w_ne_zero
      i i' c hrow
    have prop : RowsProportional I.A (I.E i) (I.E i') := by
      have ne : c * I.w (I.E i') / I.w (I.E i) ≠ 0 := by
        intro h0
        have := ratio I.y0
        rw [h0, zero_mul] at this
        exact I.zeroFree _ _ this
      exact ⟨_, ne, ratio⟩
    have cls := (I.rowsProportional_iff_class _ _).mp prop
    have ho := I.o_eq_of_class cls
    -- read the ratio at the first column
    have at0 := ratio I.y0
    rw [I.A_eq_lam (I.E i), I.A_eq_lam (I.E i'), ho] at at0
    have Ane : I.A (I.o (I.E i')) I.y0 ≠ 0 := I.zeroFree _ _
    have key : I.ι (I.lam (I.E i)) = c * I.w (I.E i') / I.w (I.E i) * I.ι (I.lam (I.E i')) :=
      mul_right_cancel₀ Ane (by rw [at0]; ring)
    have hc : c = I.ι (I.ξ (I.E i)) / I.ι (I.ξ (I.E i')) := by
      have unit := I.unit_eq_of cls
      rw [I.lam_eq, I.lam_eq, map_mul, map_mul, map_ratCast, map_ratCast, I.β_split,
        I.β_split, unit] at key
      have wne := I.w_ne_zero
      have ξne : ∀ z, I.ι (I.ξ z) ≠ 0 := fun z h => by
        obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.ξ_torsion z)
        have := congrArg (· ^ k) h
        simp only [← map_pow, hp, map_one, zero_pow hk.ne'] at this
        exact one_ne_zero this
      have bne : ∀ z, ((I.base z : ℚ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (I.base_pos z).ne'
      have une : ((I.unit (I.E i') : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (I.unit_pos _).ne'
      simp only [w] at key
      push_cast at key
      have simpl : c * (((I.base (I.E i') : ℚ) : ℂ))⁻¹ / (((I.base (I.E i) : ℚ) : ℂ))⁻¹ *
          (I.ι (I.ξ (I.E i')) * (((I.base (I.E i') : ℚ) : ℂ) * ((I.unit (I.E i') : ℚ) : ℂ))) =
          c * I.ι (I.ξ (I.E i')) * (((I.base (I.E i) : ℚ) : ℂ) * ((I.unit (I.E i') : ℚ) : ℂ)) := by
        have hb := bne (I.E i)
        have hb' := bne (I.E i')
        field_simp
      rw [simpl] at key
      rw [eq_div_iff (ξne _)]
      exact mul_right_cancel₀ (mul_ne_zero (bne (I.E i)) une) key.symm
    rw [hc, div_eq_mul_inv]
    refine (I.ξ_torsion' _).mul ?_
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.ξ_torsion' (I.E i'))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [inv_pow, hp, inv_one]⟩
  refine ⟨N_pos, N_pos, fun i j => ?_, rowUniform, ?_, ⟨?_, ?_⟩, twins, ?_, 1, one_ne_zero, ?_⟩
  · simp only [copyTable]
    exact mul_ne_zero (mul_ne_zero (I.zeroFree _ _) (I.w_ne_zero _)) (I.w_ne_zero _)
  · rw [I.lift_symm]
    exact rowUniform
  · rw [I.lift_symm]
  · rw [rank, count]
    exact rankTest.2
  · rw [I.lift_symm]
    exact twins
  · intro i j
    simp only [div_one, copyTable, w]
    rw [I.A_eq]
    have pos : (0 : ℝ) < (I.ρ (I.E i) (I.E j) : ℝ) / ((I.base (I.E i) : ℝ) * (I.base (I.E j) : ℝ)) :=
      div_pos (by exact_mod_cast I.ρ_pos _ _)
        (mul_pos (by exact_mod_cast I.base_pos _) (by exact_mod_cast I.base_pos _))
    have value : I.φ (I.E i) (I.E j) * ((I.ρ (I.E i) (I.E j) : ℚ) : ℂ) *
        ((I.base (I.E i) : ℚ) : ℂ)⁻¹ * ((I.base (I.E j) : ℚ) : ℂ)⁻¹ =
        I.φ (I.E i) (I.E j) * (((I.ρ (I.E i) (I.E j) : ℝ) /
          ((I.base (I.E i) : ℝ) * (I.base (I.E j) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [value, norm_mul, I.norm_φ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
    have rne : (((I.ρ (I.E i) (I.E j) : ℝ) / ((I.base (I.E i) : ℝ) * (I.base (I.E j) : ℝ)) : ℝ) : ℂ)
        ≠ 0 := by exact_mod_cast pos.ne'
    rw [mul_div_assoc, div_self rne, mul_one]
    exact I.φ_torsion _ _

/-- The ordinary lift of the data is a lifted edge problem. -/
theorem lifted (rankTest : RankTest I.A) : (EdgeProblem.ordinary I.lift).Lifted := by
  change LiftedTable (EdgeProblem.ordinary I.lift).entry
  rw [I.lift_entry]
  exact I.liftedCopy rankTest

/-- Lemma 20.4: polynomial time descends from the lift. -/
theorem fp_of_lift (fp : HasPolynomialTimeAlgorithm I.lift) : HasPolynomialTimeAlgorithm I.P :=
  I.data.algorithm_transfer I.P fp

end Input

end SymPlGH.Structure.OrdinaryLift

end
