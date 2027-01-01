module

public import SymPlGH.Paper.WithoutMagnitudes
public import SymPlGH.Paper.ProcedurePurifiedTheorem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The form of the block without magnitudes

Lemma 20.6, for any admissible multiplicities. Let `B` be a purified
table (every entry a root of unity times a positive rational number) read with two sides, that
satisfies the profile law on both sides and whose quotient by twins is invertible
(`RankTest B`). For admissible multiplicities `n` on the rows and `n'` on the columns the block
without magnitudes `withoutMagnitudes B n n'`

* has no zero entry, and its entries are roots of unity times positive rational numbers;
* any two of its twins, on either side, differ by a root of unity;
* its twin classes on each side have one size;
* its two sides have the same number of twin classes, equal to its rank

(`withoutMagnitudes_form`); in particular it is a `LiftedTable`
(`liftedTable_withoutMagnitudes`).

The magnitudes are rational: by the profile law at the degree zero every twin class has the
same squared row norms with the same multiplicities (`levelCount_eq_of_profileLaw`), so every
class contains a row of least norm, and the magnitude of a row is the modulus of the quotient
of its row by such a twin (`magnitude_rational`).
-/

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure SymPlGH.Paper.Procedure
open scoped BigOperators

variable {l r : ℕ}

/-- A quotient of two roots of unity in `ℂ` is a root of unity. -/
theorem isOfFinOrder_div_of_isOfFinOrder {a b : ℂ} (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) :
    IsOfFinOrder (a / b) := by
  obtain ⟨m, hm, hma⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  obtain ⟨k, hk, hkb⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m * k, Nat.mul_pos hm hk, ?_⟩
  rw [div_pow, pow_mul, hma, one_pow, mul_comm, pow_mul, hkb, one_pow, div_one]

/-- The modulus of a root of unity times a positive rational number is the rational number. -/
theorem norm_rootOfUnity_mul_rat {φ : ℂ} {c : ℚ} (hφ : IsOfFinOrder φ) (hc : 0 < c) :
    ‖φ * (c : ℂ)‖ = (c : ℝ) := by
  rw [norm_mul, IsOfFinOrder.norm_eq_one hφ, one_mul, ← Complex.ofReal_ratCast,
    Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast hc.le)]

/-- A purified table has no zero entry. -/
theorem live_of_isPurifiedTable {B : Fin l → Fin r → ℂ} (pure : IsPurifiedTable B) :
    ∀ x y, B x y ≠ 0 := by
  intro x y
  obtain ⟨φ, c, hφ, hc, e⟩ := pure x y
  rw [e]
  exact mul_ne_zero (SymPlGH.Paper.Formula.ne_zero_of_finOrder hφ) (by exact_mod_cast hc.ne')

section Row

variable {B : Fin l → Fin r → ℂ}

/-- In a purified table the relative phase of every row is a root of unity. -/
theorem rowPhase_isOfFinOrder (hr : 0 < r) (pure : IsPurifiedTable B) (x : Fin l) :
    IsOfFinOrder (rowPhase B x) := by
  have live := live_of_isPurifiedTable pure
  obtain ⟨μ, hμ, rows⟩ := rowsProportional_rowRep B x
  rw [SymPlGH.Paper.Formula.rowPhase_eq_of_ratio B x rows (rowLevel_pos live hr _)]
  let y₀ : Fin r := ⟨0, hr⟩
  obtain ⟨φ₁, c₁, h₁, hc₁, e₁⟩ := pure x y₀
  obtain ⟨φ₂, c₂, h₂, hc₂, e₂⟩ := pure (rowRep B x) y₀
  have hB : B (rowRep B x) y₀ ≠ 0 := live _ _
  have hμe : μ = B x y₀ / B (rowRep B x) y₀ := by rw [rows y₀, mul_div_cancel_right₀ _ hB]
  have hnorm : ‖μ‖ = (c₁ : ℝ) / (c₂ : ℝ) := by
    rw [hμe, norm_div, e₁, e₂, norm_rootOfUnity_mul_rat h₁ hc₁, norm_rootOfUnity_mul_rat h₂ hc₂]
  have hφ₂ := SymPlGH.Paper.Formula.ne_zero_of_finOrder h₂
  have hc₁' : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
  have hc₂' : (c₂ : ℂ) ≠ 0 := by exact_mod_cast hc₂.ne'
  have e : μ * ((‖μ‖⁻¹ : ℝ) : ℂ) = φ₁ / φ₂ := by
    rw [hnorm, hμe, e₁, e₂]
    push_cast
    field_simp
  rw [e]
  exact isOfFinOrder_div_of_isOfFinOrder h₁ h₂

/-- **The magnitudes are rational.** Under the profile law every magnitude of a purified table
is a positive rational number. -/
theorem magnitude_rational (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B)
    (law : RowProfileLaw B) (x : Fin l) : ∃ s : ℚ, 0 < s ∧ magnitude B x = s := by
  classical
  have live := live_of_isPurifiedTable pure
  obtain ⟨xm, -, hxm⟩ := Finset.exists_mem_eq_inf'
    (⟨⟨0, hl⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin l)).Nonempty) (rowLevel B)
  have hmin : minRowLevel B = rowLevel B xm := by
    unfold minRowLevel
    simp only [hl, ↓reduceDIte]
    exact hxm
  have count := levelCount_eq_of_profileLaw law x xm (rowLevel B xm)
  have pos : 0 < levelCount B xm (rowLevel B xm) := by
    unfold levelCount
    exact Finset.card_pos.mpr ⟨xm, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rowsProportional_refl B xm, rfl⟩⟩
  rw [← count] at pos
  unfold levelCount at pos
  obtain ⟨x', hx'⟩ := Finset.card_pos.mp pos
  obtain ⟨-, prop, lev⟩ := Finset.mem_filter.mp hx'
  obtain ⟨μ, -, rows⟩ := rowsProportional_symm prop
  have one : magnitude B x' = 1 := by
    unfold magnitude levelMagnitude
    rw [lev, hmin]
    exact div_self (Real.sqrt_pos.mpr (rowLevel_pos live hr xm)).ne'
  let y₀ : Fin r := ⟨0, hr⟩
  obtain ⟨φ₁, c₁, h₁, hc₁, e₁⟩ := pure x y₀
  obtain ⟨φ₂, c₂, h₂, hc₂, e₂⟩ := pure x' y₀
  have hB : B x' y₀ ≠ 0 := live _ _
  have hμe : μ = B x y₀ / B x' y₀ := by rw [rows y₀, mul_div_cancel_right₀ _ hB]
  have hnorm : ‖μ‖ = (c₁ : ℝ) / (c₂ : ℝ) := by
    rw [hμe, norm_div, e₁, e₂, norm_rootOfUnity_mul_rat h₁ hc₁, norm_rootOfUnity_mul_rat h₂ hc₂]
  refine ⟨c₁ / c₂, div_pos hc₁ hc₂, ?_⟩
  rw [magnitude_of_ratio B rows, one, mul_one, hnorm]
  push_cast
  rfl

/-- The core of a table without zero entry has no zero value. -/
theorem core_ne_zero (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (x : Fin l)
    (y : Fin r) : core B x y ≠ 0 := by
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  unfold core
  refine div_ne_zero (live x y) (mul_ne_zero ?_ ?_)
  · exact_mod_cast (magnitude_pos hl hr live x).ne'
  · exact_mod_cast (magnitude_pos hr hl live' y).ne'

variable {n n' : ℝ → ℕ}

theorem inv_magnitude_ne_zero (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (x : Fin l) :
    (magnitude B x : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (magnitude_pos hl hr live x).ne')

/-- The block without magnitudes has no zero entry. -/
theorem withoutMagnitudes_ne_zero (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (i : Fin (Fintype.card (Copies B n))) (j : Fin (Fintype.card (Copies (transposeTable B) n'))) :
    withoutMagnitudes B n n' i j ≠ 0 := by
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  unfold withoutMagnitudes copyTable
  exact mul_ne_zero (mul_ne_zero (live _ _) (inv_magnitude_ne_zero hl hr live _))
    (inv_magnitude_ne_zero hr hl live' _)

/-- The entries of the block without magnitudes are roots of unity times positive rational
numbers. -/
theorem withoutMagnitudes_isPurifiedTable (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B)
    (lawL : RowProfileLaw B) (lawR : RowProfileLaw (transposeTable B)) :
    IsPurifiedTable (withoutMagnitudes B n n') := by
  have pure' : IsPurifiedTable (transposeTable B) := fun y x => pure x y
  intro i j
  obtain ⟨φ, c, hφ, hc, e⟩ := pure (copyRow B n i) (copyRow (transposeTable B) n' j)
  obtain ⟨s, hs, es⟩ := magnitude_rational hl hr pure lawL (copyRow B n i)
  obtain ⟨s', hs', es'⟩ := magnitude_rational hr hl pure' lawR (copyRow (transposeTable B) n' j)
  refine ⟨φ, c / (s * s'), hφ, div_pos hc (mul_pos hs hs'), ?_⟩
  unfold withoutMagnitudes copyTable
  beta_reduce
  rw [e, es, es']
  push_cast
  ring

/-- **Twins of the block without magnitudes differ by roots of unity.** -/
theorem withoutMagnitudes_twinRatios (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B)
    (pos' : ∀ y, 0 < n' (magnitude (transposeTable B) y)) :
    RowTwinRatiosTorsion (withoutMagnitudes B n n') := by
  have live := live_of_isPurifiedTable pure
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  have pure' : IsPurifiedTable (transposeTable B) := fun y x => pure x y
  intro i i' c hc
  obtain ⟨j₀, -⟩ := copyRow_surjective (transposeTable B) n' pos' ⟨0, hr⟩
  have h₀ := hc j₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h₀
    exact withoutMagnitudes_ne_zero hl hr live i j₀ h₀
  have prop : RowsProportional B (copyRow B n i) (copyRow B n i') :=
    (rowsProportional_copyTable_iff B (copyRow B n) (copyRow (transposeTable B) n') _ _
      (copyRow_surjective (transposeTable B) n' pos') (inv_magnitude_ne_zero hl hr live)
      (inv_magnitude_ne_zero hr hl live') i i').mp ⟨c, hc0, hc⟩
  have hrep := (rowsProportional_iff_rowRep_eq B _ _).mp prop
  rw [withoutMagnitudes_apply hl hr live, withoutMagnitudes_apply hl hr live, hrep] at h₀
  have hu := rowPhase_isOfFinOrder hr pure (copyRow B n i)
  have hu' := rowPhase_isOfFinOrder hr pure (copyRow B n i')
  have hu'0 := SymPlGH.Paper.Formula.ne_zero_of_finOrder hu'
  have hv0 := SymPlGH.Paper.Formula.ne_zero_of_finOrder
    (rowPhase_isOfFinOrder hl pure' (copyRow (transposeTable B) n' j₀))
  have hk0 := core_ne_zero hl hr live (rowRep B (copyRow B n i'))
    (rowRep (transposeTable B) (copyRow (transposeTable B) n' j₀))
  have e : c = rowPhase B (copyRow B n i) / rowPhase B (copyRow B n i') := by
    rw [eq_div_iff hu'0]
    have := mul_right_cancel₀ (mul_ne_zero hv0 hk0)
      (show rowPhase B (copyRow B n i) * (rowPhase (transposeTable B)
          (copyRow (transposeTable B) n' j₀) * core B (rowRep B (copyRow B n i'))
            (rowRep (transposeTable B) (copyRow (transposeTable B) n' j₀))) =
          c * rowPhase B (copyRow B n i') * (rowPhase (transposeTable B)
          (copyRow (transposeTable B) n' j₀) * core B (rowRep B (copyRow B n i'))
            (rowRep (transposeTable B) (copyRow (transposeTable B) n' j₀))) by
        rw [← mul_assoc, h₀]
        ring)
    exact this.symm
  rw [e]
  exact isOfFinOrder_div_of_isOfFinOrder hu hu'

open Classical in
/-- Under the profile law the number of copies in the twin class of a row is the same for
every row: the class sizes count each squared row norm with its multiplicity. -/
theorem copyClassSize_eq (law : RowProfileLaw B) (x x' : Fin l) :
    (∑ z, if RowsProportional B z x then n (magnitude B z) else 0) =
      ∑ z, if RowsProportional B z x' then n (magnitude B z) else 0 := by
  classical
  have key : ∀ x₀ : Fin l, (∑ z, if RowsProportional B z x₀ then n (magnitude B z) else 0) =
      ∑ L ∈ Finset.univ.image (rowLevel B), levelCount B x₀ L * n (levelMagnitude B L) := by
    intro x₀
    rw [← Finset.sum_fiberwise_of_maps_to (g := rowLevel B)
      (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ z))]
    refine Finset.sum_congr rfl fun L _ => ?_
    have h : ∀ z ∈ Finset.univ.filter (fun z => rowLevel B z = L),
        (if RowsProportional B z x₀ then n (magnitude B z) else 0) =
          if RowsProportional B z x₀ then n (levelMagnitude B L) else 0 := by
      intro z hz
      have hL : rowLevel B z = L := (Finset.mem_filter.mp hz).2
      simp only [magnitude, hL]
    rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    congr 1
    unfold levelCount
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [key x, key x']
  exact Finset.sum_congr rfl fun L _ => by rw [levelCount_eq_of_profileLaw law x x' L]

/-- **The twin classes of the block without magnitudes have one size** on the side of the
rows. -/
theorem withoutMagnitudes_rowClassSize (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (law : RowProfileLaw B) (pos' : ∀ y, 0 < n' (magnitude (transposeTable B) y))
    (i i' : Fin (Fintype.card (Copies B n))) :
    rowClassSize (withoutMagnitudes B n n') i = rowClassSize (withoutMagnitudes B n n') i' := by
  classical
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  have size : ∀ i, rowClassSize (withoutMagnitudes B n n') i =
      ∑ z, if RowsProportional B z (copyRow B n i) then n (magnitude B z) else 0 := by
    intro i
    unfold withoutMagnitudes
    rw [rowClassSize_copyTable B (copyRow B n) (copyRow (transposeTable B) n') _ _
      (copyRow_surjective (transposeTable B) n' pos') (inv_magnitude_ne_zero hl hr live)
      (inv_magnitude_ne_zero hr hl live') i, Finset.card_filter,
      sum_copyRow B n (fun z => if RowsProportional B z (copyRow B n i) then 1 else 0)]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [size i, size i', copyClassSize_eq law]

end Row

section Form

variable {B : Fin l → Fin r → ℂ} {n n' : ℝ → ℕ}

/-- The transpose of the block without magnitudes is the block without magnitudes of the
transpose. -/
theorem transpose_withoutMagnitudes :
    transposeTable (withoutMagnitudes B n n') = withoutMagnitudes (transposeTable B) n' n :=
  copyTable_transpose B _ _ _ _

/-- The block without magnitudes has as many twin classes on each side as `B`, and the rank
of `B`. -/
theorem withoutMagnitudes_rankTest (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (rank : RankTest B) (pos : ∀ x, 0 < n (magnitude B x))
    (pos' : ∀ y, 0 < n' (magnitude (transposeTable B) y)) :
    RankTest (withoutMagnitudes B n n') := by
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  have onto := copyRow_surjective B n pos
  have onto' := copyRow_surjective (transposeTable B) n' pos'
  have hw := inv_magnitude_ne_zero hl hr live
  have hw' := inv_magnitude_ne_zero hr hl live'
  have rows : rowClassCount (withoutMagnitudes B n n') = rowClassCount B :=
    rowClassCount_copyTable B _ _ _ _ onto onto' hw hw'
  have cols : rowClassCount (transposeTable (withoutMagnitudes B n n')) =
      rowClassCount (transposeTable B) := by
    rw [transpose_withoutMagnitudes]
    exact rowClassCount_copyTable (transposeTable B) _ _ _ _ onto' onto hw' hw
  have rk : (Matrix.of (withoutMagnitudes B n n')).rank = (Matrix.of B).rank :=
    rank_copyTable B _ _ _ _ onto onto' hw hw'
  exact ⟨by rw [rows, cols, rank.1], by rw [rk, rows, rank.2]⟩

/-- **The block without magnitudes**, for any admissible multiplicities. If `B` is purified,
satisfies the profile law on both sides and its quotient by twins is invertible, then the
block without magnitudes has no zero entry; its entries are roots of unity times positive
rational numbers; any two of its twins, on either side, differ by a root of unity; its twin
classes on each side have one size; and its two sides have the same number of twin classes,
equal to its rank. -/
theorem withoutMagnitudes_form (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B)
    (lawL : RowProfileLaw B) (lawR : RowProfileLaw (transposeTable B)) (rank : RankTest B)
    (adm : Admissible B n) (adm' : Admissible (transposeTable B) n') :
    (∀ i j, withoutMagnitudes B n n' i j ≠ 0) ∧
      IsPurifiedTable (withoutMagnitudes B n n') ∧
      RowTwinRatiosTorsion (withoutMagnitudes B n n') ∧
      RowTwinRatiosTorsion (transposeTable (withoutMagnitudes B n n')) ∧
      (∀ i i', rowClassSize (withoutMagnitudes B n n') i =
        rowClassSize (withoutMagnitudes B n n') i') ∧
      (∀ j j', rowClassSize (transposeTable (withoutMagnitudes B n n')) j =
        rowClassSize (transposeTable (withoutMagnitudes B n n')) j') ∧
      RankTest (withoutMagnitudes B n n') := by
  have live := live_of_isPurifiedTable pure
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  have pure' : IsPurifiedTable (transposeTable B) := fun y x => pure x y
  refine ⟨withoutMagnitudes_ne_zero hl hr live, withoutMagnitudes_isPurifiedTable hl hr pure lawL lawR,
    withoutMagnitudes_twinRatios hl hr pure adm'.1, ?_,
    withoutMagnitudes_rowClassSize hl hr live lawL adm'.1, ?_,
    withoutMagnitudes_rankTest hl hr live rank adm.1 adm'.1⟩
  · rw [transpose_withoutMagnitudes]
    exact withoutMagnitudes_twinRatios hr hl pure' adm.1
  · rw [transpose_withoutMagnitudes]
    exact withoutMagnitudes_rowClassSize hr hl live' lawR adm.1

/-- The block without magnitudes of a purified table that satisfies the profile law on both
sides and has an invertible quotient by twins is a `LiftedTable`, for any admissible
multiplicities. -/
theorem liftedTable_withoutMagnitudes (hl : 0 < l) (hr : 0 < r) (pure : IsPurifiedTable B)
    (lawL : RowProfileLaw B) (lawR : RowProfileLaw (transposeTable B)) (rank : RankTest B)
    (adm : Admissible B n) (adm' : Admissible (transposeTable B) n') :
    LiftedTable (withoutMagnitudes B n n') := by
  obtain ⟨hz, hp, ht, ht', hs, hs', hrk⟩ :=
    withoutMagnitudes_form hl hr pure lawL lawR rank adm adm'
  refine ⟨Fintype.card_pos_iff.mpr ⟨⟨⟨0, hl⟩, ⟨0, adm.1 _⟩⟩⟩,
    Fintype.card_pos_iff.mpr ⟨⟨⟨0, hr⟩, ⟨0, adm'.1 _⟩⟩⟩, hz, hs, hs', hrk, ht, ht',
    1, one_ne_zero, fun i j => ?_⟩
  obtain ⟨φ, c, hφ, hc, e⟩ := hp i j
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [div_one, e, norm_rootOfUnity_mul_rat hφ hc, Complex.ofReal_ratCast,
    mul_div_cancel_right₀ _ hc']
  exact hφ

end Form

end SymPlGH.Paper.Magnitudes

end
