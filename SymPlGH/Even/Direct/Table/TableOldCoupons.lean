module

public import SymPlGH.Even.Direct.Table.TableLabels

/-!
# The old coupons of the replay table, read by label

Theorem 14.1 (every old coupon is fixed with the datum, at one type),
Lemma 14.13 (the vacua), Lemma 14.20 (the completed coupons
`J_T`), Lemma 14.13 (the current products and their adjoints), Section 14 (the old coupons are natural for both
physical passages).

The old labels of the table are the vacua, the current products, their adjoints and the completed coupons
(`TableLabel.IsOld`). Every old label `x` is a state on one word `oldWord x` (its type is `([], oldWord x)`):

* the vacuum of `M`: `[(M, true)]` (the flagged vacuum, Lemma 14.13);
* the product `R₁₂ : M₁ ⊗ M₂ → M₁₂`: `[(M₁, false), (M₂, false), (M₁₂, true)]` (its inputs as stored, its
  output flagged);
* the adjoint `R₁₂^* : M₁₂ → M₁ ⊗ M₂`: `[(M₁₂, false), (M₂, true), (M₁, true)]` (its input as stored, its outputs
  flagged, in the reversed order of the plane boundary);
* a completed coupon: the word fixed with it.

`oldCoupon` reads an entry function on the old labels as a coupon table on the numbers of the labels, with
the entry zero off the type. Off its type a coupon is the zero state, natural for every passage; so the
naturality of an old coupon for a passage on every word is its naturality on its type
(`isNaturalState_oldCoupon`).

* `oldWord`, `oldType`, `oldCoupon`, `oldCoupon_number`, `oldCoupon_offType`, `oldType_number`.
* `IsNaturalState.zero`, `isNaturalState_oldCoupon`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {Bank St : Bool → Type} {Cat : Type} [∀ s, Fintype (Bank s)] [∀ s, Fintype (St s)] [Fintype Cat]

/-- **The word of an old label** (for Lemma 14.13): an old coupon is a state on
this word, `letter s M` the old letter of the current `M` of the bank of the shore `s`, `prod s M₁ M₂` the product
current, `word c` the word of a completed coupon; the current cup is on the letter of the current followed by its
flagged letter. Labels of other kinds get the empty word. -/
def oldWord (letter : (s : Bool) → Bank s → ℕ) (prod : ∀ s, Bank s → Bank s → Bank s) (word : Cat → Word) :
    TableLabel Bank St Cat → Word
  | .vacuum s M => [(letter s M, true)]
  | .product s M₁ M₂ => [(letter s M₁, false), (letter s M₂, false), (letter s (prod s M₁ M₂), true)]
  | .productAdjoint s M₁ M₂ => [(letter s (prod s M₁ M₂), false), (letter s M₂, true), (letter s M₁, true)]
  | .completed c => word c
  | .currentCup s M => [(letter s M, false), (letter s M, true)]
  | _ => []

open Classical in
/-- **The type of a label number** (Theorem 14.1): `([], oldWord x)` at the number of the old label `x`, and
`([], [])` at every other number. -/
def oldType (letter : (s : Bool) → Bank s → ℕ) (prod : ∀ s, Bank s → Bank s → Bank s) (word : Cat → Word)
    (l : ℕ) : Word × Word :=
  if h : ∃ x : TableLabel Bank St Cat, TableLabel.number x = l ∧ x.IsOld = true then
    ([], oldWord letter prod word h.choose) else ([], [])

open Classical in
/-- **The old coupons as a coupon table** (Theorem 14.1): at the number of an old label `x`, on its type
`([], oldWord x)`, the entry function `entry x`; zero everywhere else. -/
def oldCoupon {K : Type} [Zero K] (letter : (s : Bool) → Bank s → ℕ) (prod : ∀ s, Bank s → Bank s → Bank s)
    (word : Cat → Word) (entry : TableLabel Bank St Cat → List ℕ → K) (l : ℕ) (U V : Word) (o i : List ℕ) : K :=
  if h : ∃ x : TableLabel Bank St Cat, TableLabel.number x = l ∧ x.IsOld = true then
    (if U = [] ∧ V = oldWord letter prod word h.choose ∧ i = [] then entry h.choose o else 0) else 0

variable (letter : (s : Bool) → Bank s → ℕ) (prod : ∀ s, Bank s → Bank s → Bank s) (word : Cat → Word)

/-- The chosen label with the number of an old label is that label. -/
theorem choose_number {x : TableLabel Bank St Cat}
    (h : ∃ y : TableLabel Bank St Cat, TableLabel.number y = TableLabel.number x ∧ y.IsOld = true) :
    h.choose = x :=
  TableLabel.number_injective h.choose_spec.1

/-- The old type of an old label is the empty input with its old word. -/
theorem oldType_number {x : TableLabel Bank St Cat} (hx : x.IsOld = true) :
    oldType (St := St) letter prod word (TableLabel.number x) = ([], oldWord letter prod word x) := by
  unfold oldType
  split
  · rename_i h; rw [choose_number h]
  · rename_i h; exact absurd ⟨x, rfl, hx⟩ h

/-- The old coupon of an old label is its entry on its old word, and zero otherwise. -/
theorem oldCoupon_number {K : Type} [Zero K] (entry : TableLabel Bank St Cat → List ℕ → K)
    {x : TableLabel Bank St Cat} (hx : x.IsOld = true) (U V : Word) (o i : List ℕ) :
    oldCoupon letter prod word entry (TableLabel.number x) U V o i =
      if U = [] ∧ V = oldWord letter prod word x ∧ i = [] then entry x o else 0 := by
  unfold oldCoupon
  split
  · rename_i h; rw [choose_number h]
  · rename_i h; exact absurd ⟨x, rfl, hx⟩ h

/-- **Off its type an old coupon is zero** (the clause `offType` of `ReplayTable.ActualFor`). -/
theorem oldCoupon_offType {K : Type} [Zero K] (entry : TableLabel Bank St Cat → List ℕ → K) (l : ℕ)
    (U V : Word) (off : (U, V) ≠ oldType (St := St) letter prod word l) (o i : List ℕ) :
    oldCoupon letter prod word entry l U V o i = 0 := by
  by_cases h : ∃ x : TableLabel Bank St Cat, TableLabel.number x = l ∧ x.IsOld = true
  · obtain ⟨x, rfl, hx⟩ := h
    rw [oldCoupon_number letter prod word entry hx]
    rw [oldType_number letter prod word hx] at off
    split_ifs with e
    · obtain ⟨rfl, rfl, -⟩ := e
      exact absurd rfl off
    · rfl
  · unfold oldCoupon
    split
    · rename_i h'; exact absurd h' h
    · rfl

/-- **The zero state is natural** for every passage. -/
theorem IsNaturalState.zero {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} (W : Word) :
    IsNaturalState dim n h W (fun _ => 0) := by
  intro i j _ _ y' _
  have : sumOver dim W (fun y => wordBlock n h W j i y' y * (0 : K)) = sumOver dim W (fun _ => (0 : K) * 0) := by
    simp only [mul_zero]
  rw [this, sumOver_mul_left]
  simp

/-- **An old coupon is natural on every word when it is natural on its type** (for Lemma 14.13): off the type the
coupon is the zero state. -/
theorem isNaturalState_oldCoupon {K : Type} [CommRing K] (entry : TableLabel Bank St Cat → List ℕ → K)
    {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} {x : TableLabel Bank St Cat} (hx : x.IsOld = true)
    (nat : IsNaturalState dim n h (oldWord letter prod word x) (entry x)) (W : Word) :
    IsNaturalState dim n h W (fun y => oldCoupon letter prod word entry (TableLabel.number x) [] W y []) := by
  by_cases e : W = oldWord letter prod word x
  · subst e
    simp only [oldCoupon_number letter prod word entry hx, and_self, ite_true]
    exact nat
  · have z : (fun y => oldCoupon letter prod word entry (TableLabel.number x) [] W y []) = fun _ => 0 := by
      funext y
      rw [oldCoupon_number letter prod word entry hx]
      split_ifs with e'
      · exact absurd e'.2.1 e
      · rfl
    rw [z]
    exact IsNaturalState.zero W

end SymPlGH.Record.Direct
