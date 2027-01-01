module

public import SymPlGH.Paper.OrderEightFamily.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Products of rows of the thirty-two matrices

Two computations of Section 50.9 on the thirty-two matrices `N = C^{ε,j,k,l}`
(`family e j k l`).

* `card_triples_not_multiple`: for each of them, `128` of the `512` triples of
  rows `a, a', c` have a product `N_a ∘ conj N_{a'} ∘ N_c` that is not a multiple
  of a row.
* `card_pairs_not_row`: for each of them and each of the `64` choices of a row
  `r` and a column `c`, `16` of the `64` ordered pairs of rows of the matrix
  normalised there, `N(x, x') N(r, c) / (N(x, c) N(r, x'))`, have an entrywise
  product that is not a row.

The entries are powers of `i`, so both questions are questions about the
exponents modulo four. The phases `φ` and the function `f` cancel from both,
which leaves the symmetric exponent `β(x, y) + 2 e x₁ y₁` (`twistedBeta`), and
the remaining counts are decided by the kernel for the two values of `e`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.OrderEight
open scoped ComplexConjugate

namespace RowProducts

/-! ### Powers of `i` -/

/-- `i ^ k` as a Gaussian integer. -/
def gpow (k : ZMod 4) : GaussianInt := ![(1 : GaussianInt), ⟨0, 1⟩, -1, ⟨0, -1⟩] k

theorem cpow_eq_gpow (k : ZMod 4) : cpow k = (gpow k : ℂ) := by
  fin_cases k <;> simp [cpow, gpow, GaussianInt.toComplex_def', ZMod.val, pow_succ]

theorem gpow_add (a b : ZMod 4) : gpow (a + b) = gpow a * gpow b := by
  revert a b; decide

theorem gpow_neg (a : ZMod 4) : gpow (-a) = star (gpow a) := by
  revert a; decide

theorem gpow_injective : Function.Injective gpow := by decide

theorem gpow_ne_zero (a : ZMod 4) : gpow a ≠ 0 := by
  revert a; decide

theorem cpow_add (a b : ZMod 4) : cpow (a + b) = cpow a * cpow b := by
  rw [cpow_eq_gpow, cpow_eq_gpow, cpow_eq_gpow, gpow_add, map_mul]

theorem conj_cpow (a : ZMod 4) : conj (cpow a) = cpow (-a) := by
  rw [cpow_eq_gpow, cpow_eq_gpow, gpow_neg, GaussianInt.toComplex_star]

theorem cpow_injective : Function.Injective cpow := fun a b h => by
  rw [cpow_eq_gpow, cpow_eq_gpow] at h
  exact gpow_injective (GaussianInt.toComplex_injective h)

theorem cpow_ne_zero (a : ZMod 4) : cpow a ≠ 0 := by
  rw [cpow_eq_gpow, Ne, GaussianInt.toComplex_eq_zero]; exact gpow_ne_zero a

theorem cpow_neg (a : ZMod 4) : cpow (-a) = (cpow a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cpow_add, neg_add_cancel, cpow_eq_gpow]
  simp [gpow]

theorem cpow_sub (a b : ZMod 4) : cpow (a - b) = cpow a / cpow b := by
  rw [sub_eq_add_neg, cpow_add, cpow_neg, div_eq_mul_inv]

/-! ### The exponent without the phases -/

/-- The symmetric exponent `β(x, y) + 2 e x₁ y₁` of `C^{ε,j,k,l}` with the phases and `f`
removed. -/
def twistedBeta (e : ZMod 2) (a b : Fin 8) : ZMod 4 :=
  phaseBeta (bits a) (bits b) + 2 * lift e * lift (bits a).2.1 * lift (bits b).2.1

/-- The phase of a colour in `C^{ε,j,k,l}`: `f(x) + φ(x)`. -/
def fullPhase (j : ZMod 4) (k l : ZMod 2) (a : Fin 8) : ZMod 4 :=
  phaseF (bits a) + familyPhase j k l a

theorem familyExponent_eq (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a b : Fin 8) :
    familyExponent e j k l a b = fullPhase j k l a + fullPhase j k l b + twistedBeta e a b := by
  unfold familyExponent exponent fullPhase twistedBeta
  ring

/-! ### Triples of rows -/

theorem family_triple (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a a' c y : Fin 8) :
    family e j k l a y * conj (family e j k l a' y) * family e j k l c y =
      cpow (familyExponent e j k l a y - familyExponent e j k l a' y +
        familyExponent e j k l c y) := by
  simp only [family, ofExponents, conj_cpow, sub_eq_add_neg, cpow_add]

/-- A vector of powers of `i` is a multiple of a vector of powers of `i` exactly when the
difference of the exponents is constant. -/
theorem exists_multiple_iff (v w : Fin 8 → ZMod 4) :
    (∃ s : ℂ, ∀ y, cpow (v y) = s * cpow (w y)) ↔ ∀ y, v y - w y = v 0 - w 0 := by
  constructor
  · rintro ⟨s, hs⟩ y
    apply cpow_injective
    rw [cpow_sub, cpow_sub, hs y, hs 0, mul_div_assoc, mul_div_assoc, div_self (cpow_ne_zero _),
      div_self (cpow_ne_zero _)]
  · intro h
    refine ⟨cpow (v 0 - w 0), fun y => ?_⟩
    rw [← h y, ← cpow_add, sub_add_cancel]

/-- The triple condition, with the phases removed. -/
theorem triple_multiple_iff (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a a' c : Fin 8) :
    (∃ (b : Fin 8) (s : ℂ), ∀ y, family e j k l a y * conj (family e j k l a' y) *
        family e j k l c y = s * family e j k l b y) ↔
      ∃ b : Fin 8, ∀ y : Fin 8, twistedBeta e a y - twistedBeta e a' y + twistedBeta e c y -
        twistedBeta e b y = twistedBeta e a 0 - twistedBeta e a' 0 + twistedBeta e c 0 -
        twistedBeta e b 0 := by
  refine exists_congr fun b => ?_
  simp only [family_triple]
  change (∃ s : ℂ, ∀ y, cpow _ = s * cpow (familyExponent e j k l b y)) ↔ _
  rw [exists_multiple_iff]
  refine forall_congr' fun y => ?_
  simp only [familyExponent_eq]
  constructor <;> intro h <;> linear_combination h

/-- The count of triples, in the exponents. -/
theorem card_triples_twistedBeta : ∀ e : ZMod 2,
    (Finset.univ.filter fun t : Fin 8 × Fin 8 × Fin 8 => ¬ ∃ b : Fin 8, ∀ y : Fin 8,
      twistedBeta e t.1 y - twistedBeta e t.2.1 y + twistedBeta e t.2.2 y - twistedBeta e b y =
        twistedBeta e t.1 0 - twistedBeta e t.2.1 0 + twistedBeta e t.2.2 0 -
          twistedBeta e b 0).card = 128 := by
  decide +kernel

open Classical in
/-- **Triples of rows of the thirty-two matrices** (Section 50.9): for each of the
thirty-two matrices `N`, `128` of the `512` triples of rows `a, a', c` have a product
`N_a ∘ conj N_{a'} ∘ N_c` that is not a multiple of a row. -/
theorem card_triples_not_multiple (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    (Finset.univ.filter fun t : Fin 8 × Fin 8 × Fin 8 => ¬ ∃ (b : Fin 8) (s : ℂ), ∀ y,
      family e j k l t.1 y * conj (family e j k l t.2.1 y) * family e j k l t.2.2 y =
        s * family e j k l b y).card = 128 := by
  refine (congrArg Finset.card (Finset.filter_congr fun t _ =>
    not_congr (triple_multiple_iff e j k l t.1 t.2.1 t.2.2))).trans ?_
  exact card_triples_twistedBeta e

/-! ### Pairs of rows of the normalised matrices -/

/-- The matrix `M(x, x') M(r, c) / (M(x, c) M(r, x'))`, normalised at the row `r` and the
column `c`: its row `r` and its column `c` consist of ones. -/
noncomputable def normalisedAt {C : Type} (M : Matrix C C ℂ) (r c : C) : Matrix C C ℂ :=
  fun x x' => M x x' * M r c / (M x c * M r x')

/-- The exponent of the normalised matrix, with the phases removed. -/
def normalisedBeta (e : ZMod 2) (r c x y : Fin 8) : ZMod 4 :=
  twistedBeta e x y + twistedBeta e r c - twistedBeta e x c - twistedBeta e r y

theorem normalisedAt_family (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (r c x y : Fin 8) :
    normalisedAt (family e j k l) r c x y = cpow (normalisedBeta e r c x y) := by
  have h : normalisedBeta e r c x y = familyExponent e j k l x y + familyExponent e j k l r c -
      (familyExponent e j k l x c + familyExponent e j k l r y) := by
    simp only [normalisedBeta, familyExponent_eq]; ring
  rw [h, cpow_sub, cpow_add, cpow_add]
  rfl

/-- The pair condition, with the phases removed. -/
theorem pair_row_iff (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (r c x x' : Fin 8) :
    (∃ w : Fin 8, ∀ y, normalisedAt (family e j k l) r c x y *
        normalisedAt (family e j k l) r c x' y = normalisedAt (family e j k l) r c w y) ↔
      ∃ w : Fin 8, ∀ y : Fin 8,
        normalisedBeta e r c x y + normalisedBeta e r c x' y = normalisedBeta e r c w y := by
  refine exists_congr fun w => forall_congr' fun y => ?_
  simp only [normalisedAt_family, ← cpow_add]
  exact cpow_injective.eq_iff

/-- The count of pairs, in the exponents. -/
theorem card_pairs_normalisedBeta : ∀ (e : ZMod 2) (r c : Fin 8),
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => ¬ ∃ w : Fin 8, ∀ y : Fin 8,
      normalisedBeta e r c p.1 y + normalisedBeta e r c p.2 y =
        normalisedBeta e r c w y).card = 16 := by
  decide +kernel

open Classical in
/-- **Pairs of rows of the normalised matrices** (Section 50.9): for each of the thirty-two
matrices and each of the `64` choices of a row `r` and a column `c`, `16` of the `64` ordered
pairs of rows of the matrix normalised at `r` and `c` have an entrywise product that is not a
row. -/
theorem card_pairs_not_row (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (r c : Fin 8) :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => ¬ ∃ w : Fin 8, ∀ y,
      normalisedAt (family e j k l) r c p.1 y * normalisedAt (family e j k l) r c p.2 y =
        normalisedAt (family e j k l) r c w y).card = 16 := by
  refine (congrArg Finset.card (Finset.filter_congr fun p _ =>
    not_congr (pair_row_iff e j k l r c p.1 p.2))).trans ?_
  exact card_pairs_normalisedBeta e r c

end RowProducts

end SymPlGH.Paper.OrderEightFamily
