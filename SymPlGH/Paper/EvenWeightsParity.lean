module

public import SymPlGH.Paper.EvenWeightsSeparation

/-!
# The parity property of the gadgets of `i^{xy}` with weights read modulo two

Let `C = (i^{xy})` on `ℤ/4` (`phase`), with sides. A bipartite gadget has rows `L`, columns `R`
and edges `F`, each edge joining the row `row f` to the column `col f`; its value at pins of some
rows is the sum over the colourings `x` of the rows and `y` of the columns of the product of one
entry `i^{x y}` per edge and of the weights (`gadgetSum`). The weight of a row is `m v`, cut down
to the pinned colour if the row is pinned (`pinWeight`); a column has the weight `w c`.

Assume that the weights depend on the colour modulo `2` only. Call a set `Z` of rows (a function
to `𝔽₂`) *admissible* when every column has an even number of edges into it (`RowAdmissible`).
Then:
* if a column has an odd number of edges to the rows of odd colour, the sum over `y` vanishes
  (`sum_col_eq_zero`): adding `2` at that column changes the sign of every term;
* hence a nonzero value has a colouring of the rows, agreeing with the pins, whose odd rows form an
  admissible set (`exists_rowAdmissible_of_ne_zero`);
* adding `2` on an admissible set of rows does not change any term (`gadgetSum_shift`): the edge
  product changes by `(-1)` to the number of edges between that set and the columns of odd colour,
  which is even, counted at the columns.

So if all rows form an admissible set (the columns have even degree), the traces of admissible
sets on the ports are closed under pointwise product (on a plane gadget this is the planar input),
and the colours modulo `2` of the support separate any two ports, then for each port there is an
admissible set meeting the ports in it alone, and the value does not depend on the bit `x₁` of
that port: the value has the parity property (`parityProperty_gadgetSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EvenWeights

open Finset
open scoped BigOperators

/-! ### The entries `i^{xy}` -/

/-- The entry `i^{xy}` of `C` at colours `x`, `y` of `ℤ/4`. -/
def phase (x y : ZMod 4) : ℂ := Complex.I ^ (x * y).val

theorem phase_comm (x y : ZMod 4) : phase x y = phase y x := by rw [phase, phase, mul_comm]

/-- The sign `(-1)^b`. -/
def signOf (b : ZMod 2) : ℂ := (-1) ^ b.val

theorem signOf_zero : signOf 0 = 1 := by simp [signOf]

theorem signOf_one : signOf 1 = -1 := by simp [signOf, ZMod.val_one]

theorem signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  unfold signOf
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem signOf_sum {α : Type} (s : Finset α) (b : α → ZMod 2) :
    signOf (∑ x ∈ s, b x) = ∏ x ∈ s, signOf (b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signOf_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, signOf_add, ih]

/-- The colour `2 z` for a bit `z`. -/
def twice (z : ZMod 2) : ZMod 4 := 2 * (z.val : ZMod 4)

theorem I_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4, pow_add, pow_mul, Complex.I_pow_four,
    one_pow, mul_one]

theorem I_pow_two_mul (n : ℕ) : Complex.I ^ (2 * n) = (-1) ^ n := by
  rw [pow_mul, Complex.I_sq]

theorem val_twice_mul (z : ZMod 2) (y : ZMod 4) :
    (twice z * y).val = 2 * (z * colourBit y).val := by
  revert z y; decide

theorem val_mul_twice (x : ZMod 4) (z : ZMod 2) :
    (x * twice z).val = 2 * (colourBit x * z).val := by
  revert x z; decide

theorem phase_add_twice_left (x y : ZMod 4) (z : ZMod 2) :
    phase (x + twice z) y = phase x y * signOf (z * colourBit y) := by
  unfold phase signOf
  rw [add_mul, I_pow_val_add, val_twice_mul, I_pow_two_mul]

theorem phase_add_twice_right (x y : ZMod 4) (z : ZMod 2) :
    phase x (y + twice z) = phase x y * signOf (colourBit x * z) := by
  unfold phase signOf
  rw [mul_add, I_pow_val_add, val_mul_twice, I_pow_two_mul]

theorem twice_one : twice 1 = 2 := by decide

theorem twice_zero : twice 0 = 0 := by decide

theorem add_two_add_two (x : ZMod 4) : x + 2 + 2 = x := by revert x; decide

/-- A function of the colour modulo `2` does not see `2 z`. -/
theorem periodic_twice {M : Type} {m : ZMod 4 → M} (hm : ∀ x, m (x + 2) = m x) (x : ZMod 4)
    (z : ZMod 2) : m (x + twice z) = m x := by
  have : z = 0 ∨ z = 1 := by revert z; decide
  rcases this with rfl | rfl
  · rw [twice_zero, add_zero]
  · rw [twice_one, hm]

/-! ### Bipartite gadgets -/

variable {L R F : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype F]
  (row : F → L) (col : F → R)

/-- The product of the entries `i^{x y}` over the edges. -/
def edgePhase (x : L → ZMod 4) (y : R → ZMod 4) : ℂ := ∏ f, phase (x (row f)) (y (col f))

/-- The weight of a row, cut down to its pinned colour if it is pinned. -/
def pinWeight (m : ZMod 4 → ℂ) (p : Option (ZMod 4)) (x : ZMod 4) : ℂ :=
  if ∀ b ∈ p, x = b then m x else 0

/-- The value of a bipartite gadget of `i^{xy}` with weights `m` on the rows, pinned by `pin`, and
`w` on the columns. -/
def gadgetSum (m : L → ZMod 4 → ℂ) (w : R → ZMod 4 → ℂ) (pin : L → Option (ZMod 4)) : ℂ :=
  ∑ x : L → ZMod 4, ∑ y : R → ZMod 4,
    edgePhase row col x y * (∏ v, pinWeight (m v) (pin v) (x v)) * ∏ c, w c (y c)

/-- A set of rows is admissible when every column has an even number of edges into it. -/
def RowAdmissible (Z : L → ZMod 2) : Prop :=
  ∀ c, ∑ f ∈ univ.filter (fun f => col f = c), Z (row f) = 0

variable {row col}

theorem rowAdmissible_add_const {Z : L → ZMod 2} (h : RowAdmissible row col Z)
    (one : RowAdmissible row col fun _ => 1) (a : ZMod 2) :
    RowAdmissible row col fun v => Z v + a := by
  intro c
  have hc := one c
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [Finset.sum_add_distrib, h c, Finset.sum_const, nsmul_eq_mul, hc, zero_mul, zero_add]

/-- **A column with an odd number of edges to odd rows kills the sum over the columns.** -/
theorem sum_col_eq_zero {w : R → ZMod 4 → ℂ} (hw : ∀ c y, w c (y + 2) = w c y)
    (x : L → ZMod 4) (odd : ¬ RowAdmissible row col (fun v => colourBit (x v))) :
    ∑ y : R → ZMod 4, edgePhase row col x y * ∏ c, w c (y c) = 0 := by
  simp only [RowAdmissible, not_forall] at odd
  obtain ⟨c, hc⟩ := odd
  have hc1 : ∑ f ∈ univ.filter (fun f => col f = c), colourBit (x (row f)) = 1 := by
    generalize ∑ f ∈ univ.filter (fun f => col f = c), colourBit (x (row f)) = t at hc
    revert t; decide
  let σ : (R → ZMod 4) → (R → ZMod 4) := fun y => Function.update y c (y c + 2)
  have inv : Function.Involutive σ := by
    intro y
    funext c'
    by_cases h : c' = c
    · subst h; simp [σ, add_two_add_two]
    · simp [σ, Function.update_of_ne h]
  have term : ∀ y, edgePhase row col x (σ y) * ∏ c', w c' (σ y c') =
      -(edgePhase row col x y * ∏ c', w c' (y c')) := by
    intro y
    have wts : ∏ c', w c' (σ y c') = ∏ c', w c' (y c') := by
      refine Finset.prod_congr rfl fun c' _ => ?_
      by_cases h : c' = c
      · subst h; simp [σ, hw]
      · simp [σ, Function.update_of_ne h]
    have edges : edgePhase row col x (σ y) = -edgePhase row col x y := by
      have each : ∀ f, phase (x (row f)) (σ y (col f)) = phase (x (row f)) (y (col f)) *
          (if col f = c then signOf (colourBit (x (row f))) else 1) := by
        intro f
        by_cases h : col f = c
        · rw [ite_eq_left h, h]
          simp only [σ, Function.update_self]
          rw [← twice_one, phase_add_twice_right, mul_one]
        · rw [ite_eq_right h, mul_one]
          simp [σ, Function.update_of_ne h]
      unfold edgePhase
      simp only [each, Finset.prod_mul_distrib]
      rw [← Finset.prod_filter, ← signOf_sum, hc1, signOf_one, mul_neg_one]
    rw [wts, edges, neg_mul]
  set S := ∑ y : R → ZMod 4, edgePhase row col x y * ∏ c, w c (y c)
  have hS : S = -S := by
    calc S = ∑ y, edgePhase row col x (σ y) * ∏ c', w c' (σ y c') :=
          (Equiv.sum_comp inv.toPerm (fun y => edgePhase row col x y * ∏ c, w c (y c))).symm
      _ = -S := by simp only [term, Finset.sum_neg_distrib, S]
  have : (2 : ℂ) * S = 0 := by linear_combination hS
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem gadgetSum_eq (m : L → ZMod 4 → ℂ) (w : R → ZMod 4 → ℂ) (pin : L → Option (ZMod 4)) :
    gadgetSum row col m w pin = ∑ x : L → ZMod 4, (∏ v, pinWeight (m v) (pin v) (x v)) *
      ∑ y : R → ZMod 4, edgePhase row col x y * ∏ c, w c (y c) := by
  unfold gadgetSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **A nonzero value has a colouring agreeing with the pins whose odd rows are admissible.** -/
theorem exists_rowAdmissible_of_ne_zero {m : L → ZMod 4 → ℂ} {w : R → ZMod 4 → ℂ}
    (hw : ∀ c y, w c (y + 2) = w c y) {pin : L → Option (ZMod 4)}
    (hne : gadgetSum row col m w pin ≠ 0) :
    ∃ x : L → ZMod 4, (∀ v b, pin v = some b → x v = b) ∧
      RowAdmissible row col (fun v => colourBit (x v)) := by
  by_contra hno
  apply hne
  rw [gadgetSum_eq]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hp : ∀ v b, pin v = some b → x v = b
  · have hadm : ¬ RowAdmissible row col (fun v => colourBit (x v)) := fun h => hno ⟨x, hp, h⟩
    rw [sum_col_eq_zero hw x hadm, mul_zero]
  · simp only [not_forall] at hp
    obtain ⟨v, b, hvb, hxb⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    simp [pinWeight, hvb, hxb]

/-- **Adding `2` on an admissible set of rows keeps every term**: if the pinned weights `pin'` at
the shifted colours are those of `pin` at the old ones, the two values agree. -/
theorem gadgetSum_shift {m : L → ZMod 4 → ℂ} (w : R → ZMod 4 → ℂ) {Z : L → ZMod 2}
    (hZ : RowAdmissible row col Z) {pin pin' : L → Option (ZMod 4)}
    (hpin : ∀ v x, pinWeight (m v) (pin' v) (x + twice (Z v)) = pinWeight (m v) (pin v) x) :
    gadgetSum row col m w pin' = gadgetSum row col m w pin := by
  unfold gadgetSum
  let δ : L → ZMod 4 := fun v => twice (Z v)
  symm
  refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun x => Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, δ, hpin]
  congr 2
  symm
  unfold edgePhase
  simp only [Pi.add_apply, phase_add_twice_left, Finset.prod_mul_distrib]
  rw [← signOf_sum]
  have zero : ∑ f, Z (row f) * colourBit (y (col f)) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ col]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun f => Z (row f) * colourBit (y c)) (fun f hf => by
      rw [(Finset.mem_filter.mp hf).2]), ← Finset.sum_mul, hZ c, zero_mul]
  rw [zero, signOf_zero, mul_one]

/-! ### The parity property -/

variable {k : ℕ} (port : Fin k → L)

/-- From separation and the closure of the traces under products: for each port an admissible set
of rows meeting the ports in it alone. -/
theorem exists_rowAdmissible_single (one : RowAdmissible row col fun _ => 1)
    (closure : ∀ Z₁ Z₂, RowAdmissible row col Z₁ → RowAdmissible row col Z₂ →
      ∃ Z, RowAdmissible row col Z ∧ ∀ j, Z (port j) = Z₁ (port j) * Z₂ (port j))
    (i : Fin k) (sep : ∀ j, j ≠ i → ∃ Z, RowAdmissible row col Z ∧ Z (port i) ≠ Z (port j)) :
    ∃ Z, RowAdmissible row col Z ∧ ∀ j, Z (port j) = if j = i then 1 else 0 := by
  have step : ∀ s : Finset (Fin k), ∃ Z, RowAdmissible row col Z ∧ Z (port i) = 1 ∧
      ∀ j ∈ s, j ≠ i → Z (port j) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, one, rfl, by simp⟩
    | insert j s _ ih =>
      obtain ⟨Z, hZ, hi, hs⟩ := ih
      by_cases hji : j = i
      · refine ⟨Z, hZ, hi, fun l hl hli => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact absurd hji hli
        · exact hs l hl hli
      · obtain ⟨Y, hY, hYij⟩ := sep j hji
        have hW := rowAdmissible_add_const hY one (Y (port i) + 1)
        have Wi : Y (port i) + (Y (port i) + 1) = 1 := by
          generalize Y (port i) = a; revert a; decide
        have Wj : Y (port j) + (Y (port i) + 1) = 0 := by
          generalize Y (port i) = a at hYij
          generalize Y (port j) = b at hYij
          revert a b; decide
        obtain ⟨Z', hZ', prod⟩ := closure Z _ hZ hW
        refine ⟨Z', hZ', by rw [prod, hi, Wi, mul_one], fun l hl hli => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · rw [prod, Wj, mul_zero]
        · rw [prod, hs l hl hli, zero_mul]
  obtain ⟨Z, hZ, hi, hs⟩ := step Finset.univ
  refine ⟨Z, hZ, fun j => ?_⟩
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl, hi]
  · rw [ite_eq_right hji, hs j (Finset.mem_univ j) hji]

/-- **The parity property of a bipartite gadget of `i^{xy}`.** Weights depending on the colour
modulo `2`, all rows admissible (columns of even degree), pins `a j` at the rows `port j` and no
others, and traces of admissible sets on the ports closed under products: if the colours modulo
`2` at which the value is not zero separate any two ports, the value does not depend on the bits
`x₁` of the ports. -/
theorem parityProperty_gadgetSum (pin : (Fin k → ZMod 4) → L → Option (ZMod 4))
    (pin_port : ∀ a j, pin a (port j) = some (a j))
    (pin_off : ∀ a v, v ∉ Set.range port → pin a v = none)
    {m : L → ZMod 4 → ℂ} (hm : ∀ v x, m v (x + 2) = m v x)
    {w : R → ZMod 4 → ℂ} (hw : ∀ c y, w c (y + 2) = w c y)
    (one : RowAdmissible row col fun _ => 1)
    (closure : ∀ Z₁ Z₂, RowAdmissible row col Z₁ → RowAdmissible row col Z₂ →
      ∃ Z, RowAdmissible row col Z ∧ ∀ j, Z (port j) = Z₁ (port j) * Z₂ (port j)) :
    ParityProperty (Equiv.refl (ZMod 4)) fun a => gadgetSum row col m w (pin a) := by
  intro sep u i
  have sep' : ∀ j, j ≠ i → ∃ Z, RowAdmissible row col Z ∧ Z (port i) ≠ Z (port j) := by
    intro j hj
    obtain ⟨a, ha, hb⟩ := sep i j (Ne.symm hj)
    obtain ⟨x, hx, hadm⟩ := exists_rowAdmissible_of_ne_zero hw ha
    refine ⟨_, hadm, ?_⟩
    simp only [Equiv.refl_apply] at hb
    rwa [hx _ _ (pin_port a i), hx _ _ (pin_port a j)]
  obtain ⟨Z, hZ, hZp⟩ := exists_rowAdmissible_single port one closure i sep'
  apply gadgetSum_shift w hZ
  intro v x
  by_cases hv : v ∈ Set.range port
  · obtain ⟨j, rfl⟩ := hv
    rw [hZp, pin_port, pin_port]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, twice_one]
      simp only [shiftLeg, Equiv.refl_apply, Equiv.refl_symm, Function.update_self, pinWeight,
        Option.mem_def, Option.some.injEq, forall_eq', add_left_inj, hm]
    · rw [ite_eq_right hji, twice_zero, add_zero]
      simp only [shiftLeg, Equiv.refl_apply, Equiv.refl_symm, Function.update_of_ne hji]
  · rw [pin_off _ _ hv, pin_off _ _ hv]
    simp only [pinWeight, Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true,
      ite_true]
    exact periodic_twice (hm v) x (Z v)

end SymPlGH.Paper.EvenWeights
