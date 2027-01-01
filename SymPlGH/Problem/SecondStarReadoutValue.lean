module

public import SymPlGH.Problem.SecondStarReadoutTensor
public import SymPlGH.Problem.SecondStarReadout

/-!
# Exact value of the physical second star readout

Each centre contributes the normalized star or its conjugate,
times the order of the block. The two hub sums and the intermediate
row sum multiply the two controlled Grams before summing the controls.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SecondStarReadout

open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q q}

/-- The positive centre gives the signed star and the complementary
multiplicities give its conjugate. -/
theorem embed_columnTable_eq_star (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (large : 2 ≤ period) (rightPeriod : R.rightOrder ∣ period)
    (torsion : ∀ i j, H i j ^ period = 1) (c : Centre) (row : Slot → Fin q) :
    embed (columnTable P period c row) = (q : ℂ) *
      (if positiveCentre c then universalStar H (row 0) (row 1) (row 2)
        else conj (universalStar H (row 0) (row 1) (row 2))) := by
  have positive : 0 < period := by omega
  have neutral : R.rightOrder ∣ ∑ a, universalStarCopies period a := by
    rw [universalStarCopies_sum period positive]
    exact rightPeriod.mul_left 2
  have universal := embed_universalStarResidueGadget_tensor R embed H entry period positive rightPeriod
    torsion (row 0) (row 1) (row 2)
  have rows : (![row 0, row 1, row 2] : Slot → Fin q) = row := by
    funext a
    fin_cases a <;> rfl
  change embed ((signedStarResidueGadget R (universalStarCopies period) neutral).tensor
    (fun i => Sum.inl ((![row 0, row 1, row 2] : Slot → Fin q) i))) = _ at universal
  rw [rows, signedStarResidueGadget_tensor] at universal
  by_cases forward : positiveCentre c = true
  · simpa only [columnTable, armCopies, forward, ite_true] using universal
  · have complementary (a : Slot) : armCopies period c a = period - universalStarCopies period a := by
      fin_cases a <;> simp [armCopies, universalStarCopies, forward] <;> omega
    have bound (a : Slot) : universalStarCopies period a ≤ period := by
      fin_cases a
      · simp [universalStarCopies]
      · exact large
      · simp [universalStarCopies]
    have powers (a : Slot) (j : Fin q) :
        H (row a) j ^ armCopies period c a = conj (H (row a) j ^ universalStarCopies period a) := by
      have unit := Complex.norm_eq_one_of_pow_eq_one (torsion (row a) j) positive.ne'
      have live := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
      rw [complementary, pow_sub₀ _ live (bound a), torsion, one_mul, ← inv_pow,
        Complex.inv_eq_conj unit, map_pow]
    calc
      _ = conj (embed (∑ j : Fin q, ∏ a : Slot, P.block (row a) j ^ universalStarCopies period a)) := by
        simp only [columnTable, map_sum, map_prod, map_pow, entry, powers]
      _ = _ := by rw [universal, map_mul, map_natCast, ite_eq_right forward]

private def normalizedCentre (H : Matrix (Fin q) (Fin q) ℂ) (c : Centre) (row : Row → Fin q) : ℂ :=
  let star := universalStar H (row (armRow c 0)) (row (armRow c 1)) (row (armRow c 2))
  if positiveCentre c then star else conj star

private def rowColourEquiv (A : Type*) : (Row → A) ≃ A × A × A × A × A × A × A where
  toFun f := (f 0, f 1, f 2, f 3, f 4, f 5, f 6)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

private theorem sum_fixed_port_rows {A K : Type*} [Fintype A] [DecidableEq A] [AddCommMonoid K]
    (a b : A) (f : (Row → A) → K) :
    (∑ row : Row → A, if row 0 = a ∧ row 1 = b then f row else 0) =
      ∑ x : A, ∑ y : A, ∑ d : A, ∑ h : A, ∑ k : A, f ![a, b, x, y, d, h, k] := by
  rw [← (rowColourEquiv A).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ u : A, ∑ v : A, ∑ x : A, ∑ y : A, ∑ d : A, ∑ h : A, ∑ k : A,
    if u = a ∧ v = b then f ![u, v, x, y, d, h, k] else 0) = _
  have separate (u v : A) :
      (∑ x : A, ∑ y : A, ∑ d : A, ∑ h : A, ∑ k : A, if u = a ∧ v = b then f ![u, v, x, y, d, h, k] else 0) =
        if u = a ∧ v = b then ∑ x : A, ∑ y : A, ∑ d : A, ∑ h : A, ∑ k : A, f ![u, v, x, y, d, h, k]
        else 0 := by
    by_cases fixed : u = a ∧ v = b
    · simp only [ite_eq_left fixed]
    · simp only [ite_eq_right fixed, Finset.sum_const_zero]
  simp only [separate]
  let remainder (u v : A) := ∑ x : A, ∑ y : A, ∑ d : A, ∑ h : A, ∑ k : A, f ![u, v, x, y, d, h, k]
  change (∑ u : A, ∑ v : A, if u = a ∧ v = b then remainder u v else 0) = remainder a b
  have pick (u : A) : (∑ v : A, if u = a ∧ v = b then remainder u v else 0) =
      if u = a then remainder u b else 0 := by
    by_cases left : u = a <;> simp [left]
  simp [pick]

private theorem product_normalizedCentres (H : Matrix (Fin q) (Fin q) ℂ) (a b x y d h k : Fin q) :
    (∏ c : Centre, normalizedCentre H c ![a, b, x, y, d, h, k]) =
      (controlledDoubleStar H x y a h * conj (controlledDoubleStar H x y d h)) *
        (controlledDoubleStar H x y d k * conj (controlledDoubleStar H x y b k)) := by
  simp [normalizedCentre, positiveCentre, armRow, Fin.prod_univ_succ, controlledDoubleStar,
    map_mul]
  ring

/-- The exact second readout has eight normalized star factors. -/
theorem embed_tensor_eq_secondStarReadout (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (large : 2 ≤ period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) (torsion : ∀ i j, H i j ^ period = 1) (a b : Fin q) :
    embed ((residueGadget R period large leftPeriod rightPeriod).tensor
      (fun i => Sum.inl ((![a, b] : Fin 2 → Fin q) i))) = (q : ℂ) ^ 8 * secondStarReadout H a b := by
  have centre (c : Centre) (row : Row → Fin q) :
      embed (columnTable P period c (fun i => row (armRow c i))) = (q : ℂ) * normalizedCentre H c row :=
    embed_columnTable_eq_star R embed H entry period large rightPeriod torsion c _
  have sum :
      embed ((residueGadget R period large leftPeriod rightPeriod).tensor
        (fun i => Sum.inl ((![a, b] : Fin 2 → Fin q) i))) =
      (q : ℂ) ^ 8 * ∑ row : Row → Fin q, if row 0 = a ∧ row 1 = b then
        ∏ c : Centre, normalizedCentre H c row else 0 := by
    rw [tensor_eq_sum_columnTables, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun row _ => ?_)
    change embed (if row 0 = a ∧ row 1 = b then
      ∏ c : Centre, columnTable P period c (fun i => row (armRow c i)) else 0) =
      (q : ℂ) ^ 8 * (if row 0 = a ∧ row 1 = b then ∏ c : Centre, normalizedCentre H c row else 0)
    split_ifs
    · simp only [map_prod, centre, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp only [map_zero, mul_zero]
  rw [sum, sum_fixed_port_rows]
  congr 1
  simp only [product_normalizedCentres, secondStarReadout, Matrix.sum_apply, pow_two,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun d _ => ?_)))
  exact Finset.sum_comm

end SymPlGH.TwoSorted.SecondStarReadout
