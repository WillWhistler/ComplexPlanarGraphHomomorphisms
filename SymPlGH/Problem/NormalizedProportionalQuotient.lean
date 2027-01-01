module

public import SymPlGH.Problem.UnitNormalizedOriginalGram
public import SymPlGH.Core.Finite.FiniteUniformEquivalenceFibres

/-!
# The proportional quotient of a normalized Gram

Each normalized row is a unit phase times its class representative.
The representative Gram retains the original rank. Its squared
modulus is the quotient of the original squared modulus table, and
different quotient rows are distinct.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix Classical

variable {X Y : Type*}

/-- The equivalence relation of proportional rows of the original
rectangular matrix. -/
def proportionalRowsSetoid (A : Matrix X Y ℂ) : Setoid X where
  r := FlatRowsProportional A
  iseqv := by
    constructor
    · exact fun x => ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩
    · rintro x y ⟨c, nonzero, h⟩
      refine ⟨c⁻¹, inv_ne_zero nonzero, fun a => ?_⟩
      rw [h, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
    · rintro x y z ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      refine ⟨c * d, mul_ne_zero hc hd, fun a => ?_⟩
      rw [h, h', mul_assoc]

/-- The actual quotient by proportional rows. -/
abbrev ProportionalRowClass (A : Matrix X Y ℂ) := Quotient (proportionalRowsSetoid A)

/-- `ProportionalRowClass A` is finite. -/
instance proportionalRowClassFintype [Fintype X] (A : Matrix X Y ℂ) :
    Fintype (ProportionalRowClass A) :=
  Quotient.fintype (proportionalRowsSetoid A)

/-- The proportional row class of a row. -/
abbrev proportionalRowClassOf (A : Matrix X Y ℂ) (x : X) : ProportionalRowClass A :=
  Quotient.mk (proportionalRowsSetoid A) x

/-- The class of the representative of a proportional row class is that class. -/
theorem proportionalRowClassOf_out (A : Matrix X Y ℂ) (i : ProportionalRowClass A) :
    proportionalRowClassOf A (Quotient.out i) = i :=
  Quotient.out_eq i

/-- The class fibre above a representative is its actual
proportionality class. -/
theorem proportionalRowClass_fibre_card [Fintype X] (A : Matrix X Y ℂ)
    (i : ProportionalRowClass A) :
    Fintype.card {x : X // proportionalRowClassOf A x = i} =
      Fintype.card {x : X // FlatRowsProportional A (Quotient.out i) x} := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  calc
    _ ↔ proportionalRowClassOf A (Quotient.out i) = proportionalRowClassOf A x := by
      rw [proportionalRowClassOf_out, eq_comm]
    _ ↔ _ := Quotient.eq

/-- Uniform fibres give divisibility by the number of actual classes. -/
theorem proportionalRowClass_card_dvd [Fintype X] (A : Matrix X Y ℂ) (n : ℕ)
    (sameSize : ∀ i : ProportionalRowClass A,
      Fintype.card {x : X // proportionalRowClassOf A x = i} = n) :
    Fintype.card (ProportionalRowClass A) ∣ Fintype.card X :=
  ⟨n, (SymPlGH.Core.uniformQuotient_card_mul (proportionalRowsSetoid A) n sameSize).symm⟩

variable [Fintype Y]

/-- The normalized Gram restricted to the representatives. -/
def representativeRowGram (A : Matrix X Y ℂ) : Matrix (ProportionalRowClass A)
    (ProportionalRowClass A) ℂ :=
  (unitNormalizedRowGram A).submatrix Quotient.out Quotient.out

/-- The phase relating a normalized row to its representative.
It is one of the entries of the normalized Gram. -/
def proportionalRowPhase (A : Matrix X Y ℂ) (x : X) : ℂ :=
  unitNormalizedRowGram A x (Quotient.out (proportionalRowClassOf A x))

omit [Fintype Y] in
private theorem proportional_to_representative (A : Matrix X Y ℂ) (x : X) :
    FlatRowsProportional A x (Quotient.out (proportionalRowClassOf A x)) :=
  Quotient.eq.mp (proportionalRowClassOf_out A _).symm

/-- The proportional row phase of a nonzero row has modulus one. -/
theorem proportionalRowPhase_unit (A : Matrix X Y ℂ) (x : X)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) : ‖proportionalRowPhase A x‖ = 1 :=
  (unitNormalizedRowGram_norm_eq_one_iff A x _ (live x) (live _)).mpr
    (proportional_to_representative A x)

/-- A normalized row is the phase times the normalized row of its class representative. -/
theorem unitNormalizedRows_classPhase (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) (x : X) (a : Y) :
    unitNormalizedRows A x a = proportionalRowPhase A x *
      unitNormalizedRows A (Quotient.out (proportionalRowClassOf A x)) a := by
  let rep := Quotient.out (proportionalRowClassOf A x)
  let C := unitNormalizedRows A
  obtain ⟨c, _, h⟩ := (unitNormalizedRows_proportional_iff A x rep (live x) (live rep)).mpr
    (proportional_to_representative A x)
  have identifies : proportionalRowPhase A x = c := by
    change unitNormalizedRowGram A x rep = c
    calc
      unitNormalizedRowGram A x rep = c * unitNormalizedRowGram A rep rep := by
        change (∑ a, C x a * star (C rep a)) = c * ∑ a, C rep a * star (C rep a)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        have term : C x a = c * C rep a := h a
        rw [term, mul_assoc]
      _ = c := by rw [unitNormalizedRowGram_diagonal A rep (live rep), mul_one]
  rw [identifies]
  exact h a

/-- The normalized Gram is a phase conjugate of the class-lifted
representative Gram. -/
theorem unitNormalizedRowGram_classPhase (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) (x y : X) :
    unitNormalizedRowGram A x y = proportionalRowPhase A x *
      star (proportionalRowPhase A y) *
      representativeRowGram A (proportionalRowClassOf A x) (proportionalRowClassOf A y) := by
  let p := proportionalRowPhase A
  let C := unitNormalizedRows A
  let rep (x : X) := Quotient.out (proportionalRowClassOf A x)
  change (∑ a, C x a * star (C y a)) = p x * star (p y) *
    ∑ a, C (rep x) a * star (C (rep y) a)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have row (u : X) : C u a = p u * C (rep u) a := unitNormalizedRows_classPhase A live u a
  rw [row x, row y, star_mul]
  ac_rfl

/-- The representative row Gram matrix of the proportional row classes has unit diagonal. -/
theorem representativeRowGram_diagonal (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) (i : ProportionalRowClass A) :
    representativeRowGram A i i = 1 :=
  unitNormalizedRowGram_diagonal A (Quotient.out i) (live _)

/-- Distinct proportional row classes have representative row Gram entry of modulus less than one. -/
theorem representativeRowGram_norm_lt_one_of_ne (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) {i j : ProportionalRowClass A}
    (different : i ≠ j) : ‖representativeRowGram A i j‖ < 1 := by
  let x := Quotient.out i
  let y := Quotient.out j
  have bounded : ‖unitNormalizedRowGram A x y‖ ≤ 1 := by
    nlinarith [unitNormalizedRowGram_norm_sq_le_one A x y (live x) (live y),
      norm_nonneg (unitNormalizedRowGram A x y)]
  change ‖unitNormalizedRowGram A x y‖ < 1
  apply bounded.lt_of_ne
  intro maximal
  have same : proportionalRowClassOf A x = proportionalRowClassOf A y := by
    apply Quotient.eq.mpr
    exact (unitNormalizedRowGram_norm_eq_one_iff A x y (live x) (live y)).mp maximal
  change proportionalRowClassOf A (Quotient.out i) =
    proportionalRowClassOf A (Quotient.out j) at same
  rw [proportionalRowClassOf_out, proportionalRowClassOf_out] at same
  exact different same

/-- The norm of the unit-normalized row Gram depends only on the row classes. -/
theorem unitNormalizedRowGram_norm_eq_classNorm (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) (x y : X) :
    ‖unitNormalizedRowGram A x y‖ =
      ‖representativeRowGram A (proportionalRowClassOf A x) (proportionalRowClassOf A y)‖ := by
  rw [unitNormalizedRowGram_classPhase A live, norm_mul, norm_mul,
    norm_star, proportionalRowPhase_unit A x live, proportionalRowPhase_unit A y live, one_mul, one_mul]

variable [Fintype X]

/-- Choosing the representative of every proportionality class
preserves the rank of the original matrix. -/
theorem representativeRowGram_rank (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) :
    (representativeRowGram A).rank = A.rank := by
  let G := unitNormalizedRowGram A
  let N := representativeRowGram A
  let q := proportionalRowClassOf A
  let Q := ProportionalRowClass A
  let L : Matrix X Q ℂ := fun x i => if q x = i then proportionalRowPhase A x else 0
  have factorLeft (x : X) (j : Q) : (L * N) x j = proportionalRowPhase A x * N (q x) j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single (q x) ?_ ?_ |>.trans ?_
    · intro i _ off
      simp [L, Ne.symm off]
    · simp
    · simp [L]
  have factor : G = L * N * Lᴴ := by
    ext x y
    rw [Matrix.mul_apply]
    calc
      G x y = proportionalRowPhase A x * star (proportionalRowPhase A y) *
          N (q x) (q y) := unitNormalizedRowGram_classPhase A live x y
      _ = (L * N) x (q y) * Lᴴ (q y) y := by
        rw [factorLeft, Matrix.conjTranspose_apply]
        simp only [L, ite_true, eq_self]
        ac_rfl
      _ = _ := by
        symm
        apply Finset.sum_eq_single (q y)
        · intro j _ off
          change (L * N) x j * star (L y j) = 0
          simp [L, Ne.symm off]
        · simp
  have lower : N.rank ≤ G.rank := Matrix.rank_submatrix_le G _ _
  have upper : G.rank ≤ N.rank := by
    rw [factor]
    exact (Matrix.rank_mul_le_left (L * N) Lᴴ).trans (Matrix.rank_mul_le_right L N)
  exact (le_antisymm lower upper).trans (unitNormalizedRowGram_rank A live)

end SymPlGH.TwoSorted
