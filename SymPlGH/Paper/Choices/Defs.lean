module

public import SymPlGH.Structure.Lift.Copies
public import SymPlGH.Structure.Sheet.Presentation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Runs of the structural reduction and their choices

Section 47. The structural reduction of a zero-free block (Lemma 18.4, Section 20 and the normal
form test of Section 40) makes
three kinds of choices: a purification of the entries, a lift (the power
`k`, the denominator clearing and the endpoint normalization) and a
presentation of the lift. The tests of the class stage use no choices
(`SymPlGH.Structure.M1Pass`: canonical representatives, every residue).

* `SameRelations A B`: a product of integral powers of entries is a root of
  unity for `A` exactly when it is for `B`, and the two products are then
  equal. A purification of `A` (Lemma 18.4) has this property, and two
  purifications of one table have it with each other.
* `IsPurification A B`: `B` is zero-free, every entry is a root of unity
  times a positive rational, and `SameRelations A B`.
* `LiftData B`: the lift of Section 20, repeating each row colour `x`
  exactly `(c l_x)^k` times and each column colour `y` exactly
  `(c' r_y)^k` times at a power `k` meeting `LiftPower`, and dividing the
  entries by positive endpoint factors `t_x` with `t_x² l_x` constant, so
  that `t_x` is a fixed multiple of `1/√l_x`. `OrdinaryLiftData` is the
  symmetric form, with one copy map and one endpoint factor.
* `Run A` (two-shore mode) and `OrdinaryRun A` (ordinary mode): a
  purification and a lift of it. A run passes when its purification passes
  the class tests and its lift has a reduced presentation, ordinary in
  ordinary mode.
* `GridPresentation.sheet G s u`: the restriction of the presented table to
  the rows of word `s` and the columns of word `u`; at `s = u = 0` this is
  the zero sheet. `GridPresentation.ordinarySheet G s` uses the word `s` on
  both ends.
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators

variable {l r q : ℕ}

/-- The product `∏_{x,y} A(x, y)^{v(x, y)}` of entries with integral exponents. -/
def entryProduct (A : Fin l → Fin r → ℂ) (v : Fin l → Fin r → ℤ) : ℂ :=
  ∏ x, ∏ y, A x y ^ v x y

/-- Two tables have the same multiplicative relations modulo torsion, with
equal torsion values: a product of integral powers of entries is a root of
unity for one table exactly when it is for the other, and then the two
products are equal. -/
def SameRelations (A B : Fin l → Fin r → ℂ) : Prop :=
  ∀ v : Fin l → Fin r → ℤ,
    (IsOfFinOrder (entryProduct A v) ↔ IsOfFinOrder (entryProduct B v)) ∧
      (IsOfFinOrder (entryProduct A v) → entryProduct A v = entryProduct B v)

/-- Every table has the same relations as itself. -/
theorem sameRelations_refl (A : Fin l → Fin r → ℂ) : SameRelations A A :=
  fun _ => ⟨Iff.rfl, fun _ => rfl⟩

theorem SameRelations.symm {A B : Fin l → Fin r → ℂ} (h : SameRelations A B) :
    SameRelations B A := by
  intro v
  obtain ⟨hiff, heq⟩ := h v
  exact ⟨hiff.symm, fun hB => (heq (hiff.mpr hB)).symm⟩

theorem SameRelations.trans {A B C : Fin l → Fin r → ℂ} (h : SameRelations A B)
    (h' : SameRelations B C) : SameRelations A C := by
  intro v
  obtain ⟨hiff, heq⟩ := h v
  obtain ⟨hiff', heq'⟩ := h' v
  exact ⟨hiff.trans hiff', fun hA => (heq hA).trans (heq' (hiff.mp hA))⟩

/-! ### Products of entries -/

section EntryProduct

variable {A : Fin l → Fin r → ℂ}

theorem entryProduct_zero (A : Fin l → Fin r → ℂ) : entryProduct A 0 = 1 := by
  simp [entryProduct]

theorem entryProduct_add (hA : ∀ x y, A x y ≠ 0) (v w : Fin l → Fin r → ℤ) :
    entryProduct A (v + w) = entryProduct A v * entryProduct A w := by
  unfold entryProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun y _ => by rw [Pi.add_apply, Pi.add_apply, zpow_add₀ (hA x y)]

theorem entryProduct_neg (hA : ∀ x y, A x y ≠ 0) (v : Fin l → Fin r → ℤ) :
    entryProduct A (-v) = (entryProduct A v)⁻¹ := by
  have h := entryProduct_add hA v (-v)
  rw [add_neg_cancel, entryProduct_zero] at h
  have hne : entryProduct A v ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact one_ne_zero h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem entryProduct_sub (hA : ∀ x y, A x y ≠ 0) (v w : Fin l → Fin r → ℤ) :
    entryProduct A (v - w) = entryProduct A v / entryProduct A w := by
  rw [sub_eq_add_neg, entryProduct_add hA, entryProduct_neg hA, div_eq_mul_inv]

theorem entryProduct_ne_zero (hA : ∀ x y, A x y ≠ 0) (v : Fin l → Fin r → ℤ) :
    entryProduct A v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun x _ => Finset.prod_ne_zero_iff.mpr fun y _ =>
    zpow_ne_zero _ (hA x y)

/-- The exponent vector of one entry. -/
def unitVector (x : Fin l) (y : Fin r) : Fin l → Fin r → ℤ := fun x' y' => if x' = x ∧
    y' = y then 1 else 0

theorem entryProduct_unitVector (A : Fin l → Fin r → ℂ) (x : Fin l) (y : Fin r) :
    entryProduct A (unitVector x y) = A x y := by
  unfold entryProduct unitVector
  rw [Finset.prod_eq_single x]
  · rw [Finset.prod_eq_single y]
    · simp
    · intro y' _ hy; simp [hy]
    · simp
  · intro x' _ hx; simp [hx]
  · simp

end EntryProduct

/-- `B` is a purification of `A` (Lemma 18.4): zero-free, every entry a root
of unity times a positive rational, with the multiplicative relations of `A`. -/
def IsPurification (A B : Fin l → Fin r → ℂ) : Prop :=
  (∀ x y, B x y ≠ 0) ∧
    (∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c) ∧
    SameRelations A B

/-- A lift of a rectangular table at an admissible power (Section 20): copy
maps with `(c l_x)^k` copies of the row colour `x` and `(c' r_y)^k` copies of
the column colour `y`, and positive endpoint factors `t_x`, `t'_y` with
`t_x² l_x` and `t'_y² r_y` constant. -/
structure LiftData (B : Fin l → Fin r → ℂ) where
  m : ℕ
  n : ℕ
  E : Fin m → Fin l
  E' : Fin n → Fin r
  onto : Function.Surjective E
  onto' : Function.Surjective E'
  k : ℕ
  power : LiftPower B k
  c : ℝ
  c' : ℝ
  c_pos : 0 < c
  c'_pos : 0 < c'
  mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
    ((c * rowLevel B x : ℝ) : ℂ) ^ k
  mult' : ∀ y, ((Finset.univ.filter fun j => E' j = y).card : ℂ) =
    ((c' * rowLevel (transposeTable B) y : ℝ) : ℂ) ^ k
  t : Fin l → ℝ
  t' : Fin r → ℝ
  t_pos : ∀ x, 0 < t x
  t'_pos : ∀ y, 0 < t' y
  t_norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x'
  t'_norm : ∀ y y', t' y ^ 2 * rowLevel (transposeTable B) y =
    t' y' ^ 2 * rowLevel (transposeTable B) y'

/-- The lifted table `D(i, j) = B(E i, E' j) t_{E i} t'_{E' j}`. -/
def LiftData.table {B : Fin l → Fin r → ℂ} (L : LiftData B) : Fin L.m → Fin L.n → ℂ :=
  copyTable B L.E L.E' (fun x => (L.t x : ℂ)) (fun y => (L.t' y : ℂ))

/-- A lift of a symmetric table in ordinary mode: one copy map with
`(c l_x)^k` copies of `x` and one endpoint factor. -/
structure OrdinaryLiftData (B : Fin q → Fin q → ℂ) where
  m : ℕ
  E : Fin m → Fin q
  onto : Function.Surjective E
  k : ℕ
  power : LiftPower B k
  c : ℝ
  c_pos : 0 < c
  mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
    ((c * rowLevel B x : ℝ) : ℂ) ^ k
  t : Fin q → ℝ
  t_pos : ∀ x, 0 < t x
  t_norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x'

/-- The lifted table `D(i, j) = B(E i, E j) t_{E i} t_{E j}`. -/
def OrdinaryLiftData.table {B : Fin q → Fin q → ℂ} (L : OrdinaryLiftData B) :
    Fin L.m → Fin L.m → ℂ :=
  copyTable B L.E L.E (fun x => (L.t x : ℂ)) (fun x => (L.t x : ℂ))

/-- A run of the structural reduction on a rectangular table in two-shore
mode: a purification and a lift of it. -/
structure Run (A : Fin l → Fin r → ℂ) where
  B : Fin l → Fin r → ℂ
  purification : IsPurification A B
  lift : LiftData B

/-- The run passes: the class tests of Theorem 20.2 hold for its purification
and its lift has a reduced presentation (Section 40). -/
def Run.Passes {A : Fin l → Fin r → ℂ} (R : Run A) : Prop :=
  M1Pass R.B ∧ ∃ G : GridPresentation R.lift.table, G.Reduced

/-- A run of the structural reduction on a symmetric table in ordinary mode. -/
structure OrdinaryRun (A : Fin q → Fin q → ℂ) where
  B : Fin q → Fin q → ℂ
  purification : IsPurification A B
  lift : OrdinaryLiftData B

/-- The ordinary run passes: the class tests hold for its purification and
its lift has a reduced ordinary presentation. -/
def OrdinaryRun.Passes {A : Fin q → Fin q → ℂ} (R : OrdinaryRun A) : Prop :=
  M1Pass R.B ∧ ∃ G : GridPresentation R.lift.table, G.IsOrdinary ∧ G.Reduced

section Sheets

variable {m n : ℕ} {D : Fin m → Fin n → ℂ}

/-- The sheet of a presentation at the row word `s` and the column word `u`:
the presented table on those rows and columns. -/
def _root_.SymPlGH.Structure.GridPresentation.sheet (G : GridPresentation D)
    (s u : G.Axis → Bool) :
    Matrix {i // G.leftWord i = s} {j // G.rightWord j = u} ℂ :=
  fun i j => D i.1 j.1

/-- The sheet of a presentation of a square table at the word `s` on both
ends, read on the row words. -/
def _root_.SymPlGH.Structure.GridPresentation.ordinarySheet {D : Fin m → Fin m → ℂ}
    (G : GridPresentation D) (s : G.Axis → Bool) :
    Matrix {i // G.leftWord i = s} {i // G.leftWord i = s} ℂ :=
  fun i j => D i.1 j.1

end Sheets

end SymPlGH.Paper.Choices
