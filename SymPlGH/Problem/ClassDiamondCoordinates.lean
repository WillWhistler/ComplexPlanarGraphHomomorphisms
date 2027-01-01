module

public import SymPlGH.Literature.LamLeungPrimePower
public import SymPlGH.Problem.HadamardBlowupRows
public import SymPlGH.Problem.Nonplanar.NonplanarRowRays

/-!
# Power classes of a class-diamond factorization

A row is indexed by an inside row block and an outside Hadamard
row. The odd size of the outside Hadamard distinguishes its rows
after taking the two-power exponent. At a complementary exponent,
Gram pairings recover the inside blocks. The two class coordinates
together enumerate the original rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.LamLeung (twoPower_sum_ne_zero_of_odd)
open scoped Matrix BigOperators

/-- The row-block/column-block factorization, including literal
unitary side gauges and the period of the inside Hadamard factors. -/
structure ClassDiamondFactorization {q t b : ℕ} (K : Fin q → Fin q → ℂ) (period : ℕ) where
  rowIndex : Fin q ≃ Fin b × Fin t
  columnIndex : Fin q ≃ Fin t × Fin b
  outer : Fin b → Matrix (Fin t) (Fin t) ℂ
  inner : Fin t → Matrix (Fin b) (Fin b) ℂ
  outerHadamard : ∀ r, (outer r).IsHadamard
  innerHadamard : ∀ w, (inner w).IsHadamard
  left : Fin t → Fin b → ℂ
  right : Fin t → Fin b → ℂ
  leftUnit : ∀ w r, left w r ∈ unitary ℂ
  rightUnit : ∀ w y, right w y ∈ unitary ℂ
  innerPeriod : ∀ w r y, inner w r y ^ period = 1
  table : ∀ i j, K i j = outer (rowIndex i).1 (rowIndex i).2 (columnIndex j).1 *
    (left (columnIndex j).1 (rowIndex i).1 *
      inner (columnIndex j).1 (rowIndex i).1 (columnIndex j).2 *
      right (columnIndex j).1 (columnIndex j).2)

namespace ClassDiamondFactorization

variable {q t b d : ℕ} {K : Fin q → Fin q → ℂ}

/-- The inside factor keeps both unitary diagonal gauges. -/
def inside (D : ClassDiamondFactorization (t := t) (b := b) K d) (w : Fin t) :
    Fin b → Fin b → ℂ :=
  gaugeCore (D.inner w) (D.left w) (D.right w)

/-- The inside coordinates of a class-diamond factorization are unitary. -/
theorem inside_unit (D : ClassDiamondFactorization (t := t) (b := b) K d)
    (w : Fin t) (r y : Fin b) : D.inside w r y ∈ unitary ℂ :=
  mul_mem (mul_mem (D.leftUnit w r) ((D.innerHadamard w).apply_mem r y)) (D.rightUnit w y)

/-- Every entry of a class-diamond factorization has modulus one. -/
theorem entry_unit (D : ClassDiamondFactorization (t := t) (b := b) K d)
    (i j : Fin q) : K i j ∈ unitary ℂ := by
  rw [D.table i j]
  exact mul_mem ((D.outerHadamard _).apply_mem _ _) (D.inside_unit _ _ _)

private theorem entry_at (D : ClassDiamondFactorization (t := t) (b := b) K d)
    (r : Fin b) (i w : Fin t) (y : Fin b) :
    K (D.rowIndex.symm (r, i)) (D.columnIndex.symm (w, y)) =
      D.outer r i w * D.inside w r y := by
  rw [D.table]
  simp only [Equiv.apply_symm_apply, inside, gaugeCore]

/-- Distinct outside row labels in a block give distinct proportional
classes at the two-power exponent. -/
theorem not_proportional_twoPower_inside_block {a : ℕ}
    (D : ClassDiamondFactorization (t := t) (b := b) K (2 ^ a))
    (odd : Odd t) (r : Fin b) (i j : Fin t) (different : i ≠ j) :
    ¬ RectRowProportional (fun x y => K x y ^ (2 ^ a : ℕ))
      (D.rowIndex.symm (r, i)) (D.rowIndex.symm (r, j)) := by
  rintro ⟨scalar, hscalar, proportional⟩
  let ratio (w : Fin t) := D.outer r i w * star (D.outer r j w)
  have outerEq (w : Fin t) : D.outer r i w ^ (2 ^ a : ℕ) =
      scalar * D.outer r j w ^ (2 ^ a : ℕ) := by
    have h := proportional (D.columnIndex.symm (w, r))
    change K (D.rowIndex.symm (r, i)) (D.columnIndex.symm (w, r)) ^ (2 ^ a : ℕ) =
      scalar * K (D.rowIndex.symm (r, j)) (D.columnIndex.symm (w, r)) ^ (2 ^ a : ℕ) at h
    rw [D.entry_at r i w r, D.entry_at r j w r, mul_pow, mul_pow, ← mul_assoc] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (nonzero_of_unitary (D.inside_unit w r r))) h
  have ratioPow (w : Fin t) : ratio w ^ (2 ^ a : ℕ) = scalar := by
    unfold ratio
    rw [mul_pow, outerEq, mul_assoc, ← mul_pow,
      Unitary.mul_star_self_of_mem ((D.outerHadamard r).apply_mem j w), one_pow, mul_one]
  let normalized (w : Fin t) := ratio w / ratio i
  have roots (w : Fin t) : normalized w ^ (2 ^ a : ℕ) = 1 := by
    rw [div_pow, ratioPow, ratioPow, div_self hscalar]
  have zero : ∑ w, ratio w = 0 := by
    rw [show (∑ w, ratio w) = complexRowPairing (D.outer r) i j from rfl,
      complexRowPairing_hadamard _ (D.outerHadamard r), ite_eq_right different]
  have normalizedZero : ∑ w, normalized w = 0 := by
    simp only [normalized, ← Finset.sum_div, zero, zero_div]
  exact twoPower_sum_ne_zero_of_odd a odd normalized roots normalizedZero

private theorem insidePairing_power
    (D : ClassDiamondFactorization (t := t) (b := b) K d)
    (e : ℕ) (modOne : e ≡ 1 [MOD d]) (w : Fin t) (r s : Fin b) :
    complexRowPairing (fun x y => D.inside w x y ^ e) r s =
      if r = s then (b : ℂ) else 0 := by
  have heq :
      (fun x y => D.inside w x y ^ e) =
        gaugeCore (D.inner w) (fun x => D.left w x ^ e) (fun y => D.right w y ^ e) := by
    funext x y
    have powerInner := pow_eq_pow_of_modEq modOne (D.innerPeriod w x y)
    simp only [inside, gaugeCore, mul_pow, powerInner, pow_one]
  rw [heq]
  refine (complexRowPairing_gaugeCore (fun x y => D.inner w x y) _ _
    (fun y => pow_mem (D.rightUnit w y) e) r s).trans ?_
  change _ * complexRowPairing (D.inner w) r s = _
  rw [complexRowPairing_hadamard _ (D.innerHadamard w)]
  by_cases same : r = s
  · subst s
    simp only [eq_self, ite_true, Unitary.mul_star_self_of_mem (pow_mem (D.leftUnit w r) e), one_mul]
  · rw [ite_eq_right same, mul_zero]

private theorem pairing_power
    (D : ClassDiamondFactorization (t := t) (b := b) K d) (e : ℕ)
    (modOne : e ≡ 1 [MOD d]) (r s : Fin b) (i j : Fin t) :
    complexRowPairing (fun x y => K x y ^ e) (D.rowIndex.symm (r, i)) (D.rowIndex.symm (s, j)) =
      if r = s then (b : ℂ) * ∑ w, D.outer r i w ^ e * star (D.outer s j w ^ e) else 0 := by
  let factor (w : Fin t) := D.outer r i w ^ e * star (D.outer s j w ^ e)
  have block (w : Fin t) :
      (∑ y, K (D.rowIndex.symm (r, i)) (D.columnIndex.symm (w, y)) ^ e *
          star (K (D.rowIndex.symm (s, j)) (D.columnIndex.symm (w, y)) ^ e)) =
        factor w * complexRowPairing (fun x y => D.inside w x y ^ e) r s := by
    unfold complexRowPairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [D.entry_at r i w y, D.entry_at s j w y, mul_pow, mul_pow, star_mul]
    simp only [factor]
    ring
  unfold complexRowPairing
  rw [← D.columnIndex.symm.sum_comp (fun y =>
    K (D.rowIndex.symm (r, i)) y ^ e * star (K (D.rowIndex.symm (s, j)) y ^ e)),
    Fintype.sum_prod_type]
  simp only [block, D.insidePairing_power e modOne]
  by_cases same : r = s
  · subst s
    simp only [eq_self, ite_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => mul_comm _ _)
  · simp only [same, ite_false, mul_zero, Finset.sum_const_zero]

/-- At the complementary exponent the nonorthogonal rows are exactly
the rows in the same inside block. -/
theorem pairing_ne_zero_iff_inside_block {a m e : ℕ}
    (D : ClassDiamondFactorization (t := t) (b := b) K (2 ^ a))
    (odd : Odd t) (modOne : e ≡ 1 [MOD 2 ^ a]) (divides : m ∣ e)
    (outerPeriod : ∀ r i w, D.outer r i w ^ ((2 ^ a : ℕ) * m) = 1)
    (i j : Fin q) :
    complexRowPairing (fun x y => K x y ^ e) i j ≠ 0 ↔ (D.rowIndex i).1 = (D.rowIndex j).1 := by
  obtain ⟨⟨r, x⟩, rfl⟩ := D.rowIndex.symm.surjective i
  obtain ⟨⟨s, y⟩, rfl⟩ := D.rowIndex.symm.surjective j
  rw [D.pairing_power e modOne]
  simp only [Equiv.apply_symm_apply]
  by_cases same : r = s
  · rw [ite_eq_left same]
    have card : (b : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_of_lt r.isLt).ne'
    have powered (r : Fin b) (i w : Fin t) :
        (D.outer r i w ^ e) ^ (2 ^ a : ℕ) = 1 := by
      obtain ⟨k, hk⟩ := divides
      rw [hk, ← pow_mul,
        show m * k * (2 ^ a : ℕ) = (2 ^ a : ℕ) * m * k by ac_rfl,
        pow_mul, outerPeriod r i w, one_pow]
    have roots (w : Fin t) :
        (D.outer r x w ^ e * star (D.outer s y w ^ e)) ^ (2 ^ a : ℕ) = 1 := by
      rw [mul_pow, powered r x w, ← star_pow, powered s y w, star_one, mul_one]
    exact ⟨fun _ => same, fun _ => mul_ne_zero card (twoPower_sum_ne_zero_of_odd a odd _ roots)⟩
  · rw [ite_eq_right same]
    exact ⟨fun h => (h rfl).elim, fun h => (same h).elim⟩

/-- The supplied Hadamard blow-up turns the Gram zero test into the
proportional-row classification at the complementary exponent. -/
theorem rowProportional_iff_inside_block {a m e : ℕ}
    (D : ClassDiamondFactorization (t := t) (b := b) K (2 ^ a))
    (odd : Odd t) (modOne : e ≡ 1 [MOD 2 ^ a]) (divides : m ∣ e)
    (outerPeriod : ∀ r i w, D.outer r i w ^ ((2 ^ a : ℕ) * m) = 1)
    (blowup : HadamardBlowup (fun x y => K x y ^ e)) (i j : Fin q) :
    RectRowProportional (fun x y => K x y ^ e) i j ↔ (D.rowIndex i).1 = (D.rowIndex j).1 :=
  (blowup.rowProportional_iff_pairing_ne_zero i j).trans
    (D.pairing_ne_zero_iff_inside_block odd modOne divides outerPeriod i j)

end ClassDiamondFactorization

private theorem exists_jointCoordinates
    {F : Type*} [Field F] {q t b low high : ℕ} (M : Fin q → Fin q → F)
    (blocks : Fin q ≃ Fin b × Fin t)
    (cardinality : Nat.card (Quotient (rectRowSetoid (fun i j => M i j ^ low))) = t)
    (distinguish : ∀ r i j, i ≠ j →
      ¬ RectRowProportional (fun x y => M x y ^ low) (blocks.symm (r, i)) (blocks.symm (r, j)))
    (classify : ∀ i j, RectRowProportional (fun x y => M x y ^ high) i j ↔
      (blocks i).1 = (blocks j).1) :
    ∃ coords : Fin q ≃ Fin t × Fin b,
      (∀ i j, (coords i).1 = (coords j).1 ↔ RectRowProportional (fun x y => M x y ^ low) i j) ∧
      (∀ i j, (coords i).2 = (coords j).2 ↔ RectRowProportional (fun x y => M x y ^ high) i j) := by
  let S := rectRowSetoid (fun i j => M i j ^ low)
  let Q := Quotient S
  let _ : Fintype Q := Fintype.ofFinite _
  have card : Fintype.card Q = t := by
    rw [← Nat.card_eq_fintype_card]
    exact cardinality
  let label := Fintype.equivFinOfCardEq card
  let oddClass : Fin q → Q := Quotient.mk S
  let blockClass (r : Fin b) (i : Fin t) := oddClass (blocks.symm (r, i))
  have injectiveBlock (r : Fin b) : Function.Injective (blockClass r) := by
    intro i j equalClass
    by_contra different
    exact distinguish r i j different (Quotient.exact equalClass)
  have surjectiveBlock (r : Fin b) : Function.Surjective (blockClass r) :=
    ((Fintype.bijective_iff_injective_and_card (blockClass r)).mpr
      ⟨injectiveBlock r, by simp [card]⟩).2
  let joint (i : Fin q) : Fin t × Fin b := (label (oddClass i), (blocks i).1)
  have injective : Function.Injective joint := by
    intro i j h
    obtain ⟨⟨r, x⟩, rfl⟩ := blocks.symm.surjective i
    obtain ⟨⟨s, y⟩, rfl⟩ := blocks.symm.surjective j
    have same : r = s := by simpa [joint] using congrArg Prod.snd h
    subst s
    have sameClass : blockClass r x = blockClass r y :=
      label.injective (congrArg Prod.fst h)
    rw [injectiveBlock r sameClass]
  have surjective : Function.Surjective joint := by
    rintro ⟨l, r⟩
    obtain ⟨i, hi⟩ := surjectiveBlock r (label.symm l)
    refine ⟨blocks.symm (r, i), Prod.ext ?_ ?_⟩
    · change label (blockClass r i) = _
      rw [hi, Equiv.apply_symm_apply]
    · simp [joint]
  refine ⟨Equiv.ofBijective joint ⟨injective, surjective⟩, ?_, ?_⟩
  · intro i j
    change label (oddClass i) = label (oddClass j) ↔ _
    exact label.injective.eq_iff.trans Quotient.eq
  · intro i j
    exact (classify i j).symm

namespace ClassDiamondFactorization

variable {q t b : ℕ}

/-- A nonzero pivot pulls every proportionality scalar back into
the fixed field, even if the Hadamard chart was supplied over the
complex numbers. -/
theorem rowProportional_power_embedding_iff
    {F : Type*} [Field F] (embed : F →+* ℂ) (M : Fin q → Fin q → F)
    {d : ℕ} (D : ClassDiamondFactorization (t := t) (b := b) (fun i j => embed (M i j)) d)
    (exponent : ℕ) (i j : Fin q) :
    RectRowProportional (fun x y => M x y ^ exponent) i j ↔
      RectRowProportional (fun x y => embed (M x y) ^ exponent) i j := by
  constructor
  · rintro ⟨s, hs, relation⟩
    refine ⟨embed s, (map_ne_zero embed).mpr hs, ?_⟩
    intro y
    simpa only [map_mul, map_pow] using congrArg embed (relation y)
  · rintro ⟨s, hs, relation⟩
    have pivot : M j i ≠ 0 := (map_ne_zero embed).mp (nonzero_of_unitary (D.entry_unit j i))
    exact SymPlGH.Problem.proportional_reflect_complexEmbedding embed (fun y => M i y ^ exponent)
      (fun y => M j y ^ exponent) i (pow_ne_zero _ pivot) s hs
      (by intro y; simpa only [map_pow] using relation y)

/-- The two power-class maps give joint row coordinates in the
original exact field. The odd-power quotient has the supplied size. -/
theorem exists_jointRowCoordinates
    {F : Type*} [Field F] (embed : F →+* ℂ) (M : Fin q → Fin q → F) {a m e : ℕ}
    (D : ClassDiamondFactorization (t := t) (b := b) (fun i j => embed (M i j)) (2 ^ a))
    (odd : Odd t) (modOne : e ≡ 1 [MOD 2 ^ a]) (divides : m ∣ e)
    (outerPeriod : ∀ r i w, D.outer r i w ^ ((2 ^ a : ℕ) * m) = 1)
    (blowup : HadamardBlowup (fun x y => embed (M x y) ^ e))
    (cardinality : Nat.card (Quotient (rectRowSetoid (fun i j => M i j ^ (2 ^ a : ℕ)))) = t) :
    ∃ coords : Fin q ≃ Fin t × Fin b,
      (∀ i j, (coords i).1 = (coords j).1 ↔ RectRowProportional
        (fun x y => M x y ^ (2 ^ a : ℕ)) i j) ∧
      (∀ i j, (coords i).2 = (coords j).2 ↔ RectRowProportional (fun x y => M x y ^ e) i j) := by
  apply exists_jointCoordinates M D.rowIndex cardinality
  · intro r i j different proportional
    exact D.not_proportional_twoPower_inside_block odd r i j different
      ((D.rowProportional_power_embedding_iff embed M _ _ _).mp proportional)
  · intro i j
    exact (D.rowProportional_power_embedding_iff embed M e i j).trans
      (D.rowProportional_iff_inside_block odd modOne divides outerPeriod blowup i j)

/-- The transpose factorization gives the matching joint column
coordinates, with the supplied powered column quotient size. -/
theorem exists_jointColumnCoordinates
    {F : Type*} [Field F] (embed : F →+* ℂ) (M : Fin q → Fin q → F) {a m e : ℕ}
    (D : ClassDiamondFactorization (t := t) (b := b) (fun i j => embed (M j i)) (2 ^ a))
    (odd : Odd t) (modOne : e ≡ 1 [MOD 2 ^ a]) (divides : m ∣ e)
    (outerPeriod : ∀ r i w, D.outer r i w ^ ((2 ^ a : ℕ) * m) = 1)
    (blowup : HadamardBlowup (fun x y => embed (M y x) ^ e))
    (cardinality : Nat.card (Quotient (rectColumnSetoid (fun i j => M i j ^ (2 ^ a : ℕ)))) = t) :
    ∃ coords : Fin q ≃ Fin t × Fin b,
      (∀ i j, (coords i).1 = (coords j).1 ↔ RectColumnProportional
        (fun x y => M x y ^ (2 ^ a : ℕ)) i j) ∧
      (∀ i j, (coords i).2 = (coords j).2 ↔ RectColumnProportional (fun x y => M x y ^ e) i j) :=
  D.exists_jointRowCoordinates embed (fun i j => M j i) odd modOne divides outerPeriod blowup cardinality

end ClassDiamondFactorization
end SymPlGH.TwoSorted
