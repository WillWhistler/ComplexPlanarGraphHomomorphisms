module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Abel
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Strand programs and their arc states

See Section 17.

A **strand program** acts on words of index values (one value in `Fin d` per slot) by four
moves: a matrix on one slot (`mat`), a cup creating two adjacent slots with a kernel (`cup`), a
cap removing two adjacent slots with a kernel (`cap`), and a crossing of two adjacent slots with
the sign `(-1)^{p(x)p(y)}` of their parities (`cross`). Its semantics is a function on words,
moved forward by each move (`step`, `run`).

An **arc state** describes the state after a prefix of a closed program: every current slot
carries the identifier of its arc (two slots per arc), every arc a matrix from its left to its
right end, every slot a linear sign coefficient, and there is a scalar factor (the closed curves
so far) and a constant sign. Its value at a word (`ArcState.eval`) is the factor, times the arc
matrices at the end values, times the sign of the constant plus the linear terms plus
`Σ_{j<k, id j < id k} p(w_j) p(w_k)`. The last sum is the bilinear form whose coefficient on two
arcs is the number of their ordered end pairs, which is the parity of their interleaving: this
is where the crossings of the program are counted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

/-- The sign `(-1)^a` of a bit. -/
def bitSign {K : Type} [CommRing K] (a : ZMod 2) : K := if a = 0 then 1 else -1

/-- The bit sign of a sum is the product of the bit signs. -/
theorem bitSign_add {K : Type} [CommRing K] (a b : ZMod 2) :
    bitSign (K := K) (a + b) = bitSign a * bitSign b := by
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl
  · simp [bitSign]
  · simp [bitSign]
  · simp [bitSign]
  · rw [h2]
    simp [bitSign]

/-- The bit sign of `0` is `1`. -/
theorem bitSign_zero {K : Type} [CommRing K] : bitSign (K := K) 0 = 1 := rfl

/-- A move of a strand program. -/
inductive Move (K : Type) (d : ℕ) where
  /-- A matrix on the slot `i` (new value `y` from old value `x` with weight `A y x`). -/
  | mat (i : ℕ) (A : Matrix (Fin d) (Fin d) K)
  /-- Two new slots at `i`, `i + 1` with weight `A y x` (`x` at `i`, `y` at `i + 1`). -/
  | cup (i : ℕ) (A : Matrix (Fin d) (Fin d) K)
  /-- The slots `i`, `i + 1` removed with weight `A y x` (`x` at `i`, `y` at `i + 1`). -/
  | cap (i : ℕ) (A : Matrix (Fin d) (Fin d) K)
  /-- The slots `i`, `i + 1` exchanged with the sign `(-1)^{p(x) p(y)}`. -/
  | cross (i : ℕ)

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- The value at a position of a word (`0` outside). -/
abbrev at' (w : List (Fin d)) (j : ℕ) : Fin d := w.getD j 0

/-- Exchange the entries at `i` and `i + 1`. -/
def swapAt {α : Type} [Inhabited α] (w : List α) (i : ℕ) : List α :=
  (w.set i (w.getD (i + 1) default)).set (i + 1) (w.getD i default)

/-- Remove the entries at `i` and `i + 1`. -/
def eraseTwo {α : Type} (w : List α) (i : ℕ) : List α := w.take i ++ w.drop (i + 2)

/-- Insert two entries at `i`. -/
def insertTwo {α : Type} (w : List α) (i : ℕ) (x y : α) : List α := w.take i ++ x :: y :: w.drop i

/-- **One move on a state** (a function on words). -/
def step : Move K d → (List (Fin d) → K) → List (Fin d) → K
  | .mat i A, ψ => fun w => if i < w.length then ∑ x, A (at' w i) x * ψ (w.set i x) else 0
  | .cup i A, ψ => fun w =>
      if i + 1 < w.length then A (at' w (i + 1)) (at' w i) * ψ (eraseTwo w i) else 0
  | .cap i A, ψ => fun w =>
      if i ≤ w.length then ∑ x, ∑ y, A y x * ψ (insertTwo w i x y) else 0
  | .cross i, ψ => fun w =>
      if i + 1 < w.length then bitSign (par (at' w i) * par (at' w (i + 1))) * ψ (swapAt w i) else 0

/-- Run a program on a state. -/
def run (moves : List (Move K d)) (ψ : List (Fin d) → K) : List (Fin d) → K :=
  moves.foldl (fun ψ m => step par m ψ) ψ

/-- The empty state. -/
def start : List (Fin d) → K := fun w => if w = [] then 1 else 0

/-- **The value of a closed strand program.** -/
def value (moves : List (Move K d)) : K := run par moves start []

/-- **An arc state** after a prefix of a closed program, on positions `0, …, len - 1`. -/
structure ArcState (K : Type) (d : ℕ) where
  /-- The number of current slots. -/
  len : ℕ
  /-- The arc of every slot. -/
  ids : ℕ → ℕ
  /-- The other slot of the same arc. -/
  partner : ℕ → ℕ
  /-- The linear sign coefficient of every slot. -/
  lin : ℕ → ZMod 2
  /-- The matrix of every arc, from its left end to its right end. -/
  mat : ℕ → Matrix (Fin d) (Fin d) K
  /-- The parity shift of every arc. -/
  shift : ℕ → ZMod 2
  /-- The product of the values of the closed curves so far. -/
  factor : K
  /-- The constant sign. -/
  const : ZMod 2
  /-- A fresh arc identifier, above all current ones. -/
  fresh : ℕ

namespace ArcState

variable {par} (σ : ArcState K d)

/-- Well-formedness: the partner is a fixed-point-free involution of the slots, two slots have
the same arc exactly when they are partners, and the identifiers are below `fresh`. -/
structure WF : Prop where
  partner_lt : ∀ j < σ.len, σ.partner j < σ.len
  partner_ne : ∀ j < σ.len, σ.partner j ≠ j
  partner_partner : ∀ j < σ.len, σ.partner (σ.partner j) = j
  ids_partner : ∀ j < σ.len, σ.ids (σ.partner j) = σ.ids j
  ids_eq : ∀ j < σ.len, ∀ k < σ.len, σ.ids k = σ.ids j → k = j ∨ k = σ.partner j
  ids_lt : ∀ j < σ.len, σ.ids j < σ.fresh

/-- Every arc matrix is homogeneous of the arc's shift. -/
def Homog (par : Fin d → ZMod 2) : Prop :=
  ∀ j < σ.len, ∀ x y, σ.mat (σ.ids j) y x ≠ 0 → par y = par x + σ.shift (σ.ids j)

/-- The product of the arc matrices at the end values of a word. -/
def arcProd (w : List (Fin d)) : K :=
  ∏ j ∈ Finset.range σ.len,
    if j < σ.partner j then σ.mat (σ.ids j) (at' w (σ.partner j)) (at' w j) else 1

/-- The linear sign terms. -/
def linSum (w : List (Fin d)) : ZMod 2 :=
  ∑ j ∈ Finset.range σ.len, σ.lin j * par (at' w j)

/-- The bilinear sign terms: ordered pairs of slots with increasing arc identifiers. -/
def pairSum (w : List (Fin d)) : ZMod 2 :=
  ∑ j ∈ Finset.range σ.len, ∑ k ∈ Finset.range σ.len,
    if j < k ∧ σ.ids j < σ.ids k then par (at' w j) * par (at' w k) else 0

/-- **The value of an arc state** at a word. -/
def eval (w : List (Fin d)) : K :=
  if w.length = σ.len then
    σ.factor * σ.arcProd w * bitSign (σ.const + σ.linSum (par := par) w + σ.pairSum (par := par) w)
  else 0

/-- The exchange of two adjacent slots of distinct arcs. -/
def crossNe (i : ℕ) : ArcState K d :=
  { σ with
    ids := σ.ids ∘ Equiv.swap i (i + 1)
    partner := Equiv.swap i (i + 1) ∘ σ.partner ∘ Equiv.swap i (i + 1)
    lin := σ.lin ∘ Equiv.swap i (i + 1) }

end ArcState

/-! ## Words -/

/-- Swapping two adjacent entries preserves the length. -/
theorem length_swapAt {α : Type} [Inhabited α] (w : List α) (i : ℕ) : (swapAt w i).length = w.length := by
  simp [swapAt]

omit [NeZero d] in
/-- The entries of a list after swapping positions `i` and `i + 1`. -/
theorem getD_swapAt {α : Type} [Inhabited α] (w : List α) (i : ℕ) (hi : i + 1 < w.length) (j : ℕ) :
    (swapAt w i).getD j default = w.getD (Equiv.swap i (i + 1) j) default := by
  simp only [swapAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  rcases eq_or_ne j (i + 1) with rfl | h1
  · simp [Equiv.swap_apply_right, show i < w.length by omega, hi]
  · rcases eq_or_ne j i with rfl | h2
    · simp [Equiv.swap_apply_left, show j < w.length by omega]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
      simp [Ne.symm h1, Ne.symm h2]

/-- The colours of a list after swapping positions `i` and `i + 1`. -/
theorem at'_swapAt (w : List (Fin d)) (i : ℕ) (hi : i + 1 < w.length) (j : ℕ) :
    at' (swapAt w i) j = at' w (Equiv.swap i (i + 1) j) :=
  getD_swapAt w i hi j

/-! ## A crossing of two distinct arcs -/

/-- Swapping two adjacent positions preserves the order of positions not swapped with each other. -/
theorem swap_lt_iff {i a b : ℕ} (hab : ¬ ((a = i ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i))) :
    Equiv.swap i (i + 1) a < Equiv.swap i (i + 1) b ↔ a < b := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The support of an adjacent swap lies below `n`. -/
theorem swap_support_subset {i n : ℕ} (hi : i + 1 < n) :
    {a | Equiv.swap i (i + 1) a ≠ a} ⊆ (Finset.range n : Set ℕ) := by
  intro a ha
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact ha (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))

/-! ## Inserting and removing two slots -/

/-- The position of an old slot after inserting two slots at `i`. -/
def ins2 (i j : ℕ) : ℕ := if j < i then j else j + 2

/-- Skipping two positions preserves order. -/
theorem ins2_lt_iff (i a b : ℕ) : ins2 i a < ins2 i b ↔ a < b := by
  simp only [ins2]; split_ifs <;> omega

/-- Skipping positions `i` and `i + 1` never lands on `i`. -/
theorem ins2_ne_left (i j : ℕ) : ins2 i j ≠ i := by simp only [ins2]; split_ifs <;> omega

/-- Skipping positions `i` and `i + 1` never lands on `i + 1`. -/
theorem ins2_ne_right (i j : ℕ) : ins2 i j ≠ i + 1 := by simp only [ins2]; split_ifs <;> omega

/-- A skipped position lies below `i` iff the original one does. -/
theorem ins2_lt_left_iff (i j : ℕ) : ins2 i j < i ↔ j < i := by simp only [ins2]; split_ifs <;> omega

/-- Erasing two adjacent entries reduces the length by two. -/
theorem length_eraseTwo {α : Type} (w : List α) {i : ℕ} (hi : i + 1 < w.length) :
    (eraseTwo w i).length = w.length - 2 := by
  simp [eraseTwo]; omega

/-- The colours after erasing two adjacent entries are read at the skipped positions. -/
theorem at'_eraseTwo (w : List (Fin d)) {i : ℕ} (hi : i + 1 < w.length) (j : ℕ) :
    at' (eraseTwo w i) j = at' w (ins2 i j) := by
  simp only [at', eraseTwo, ins2, List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 h2
  · simp [h2]
  · simp at h1; omega
  · simp at h1; omega
  · simp only [List.length_take, List.getElem?_drop]
    congr 2
    simp at h1; omega

/-- A sum over `n + 2` positions splits as the sum over the skipped positions and the two positions
    `i`, `i + 1`. -/
theorem sum_range_ins2 {M : Type} [AddCommMonoid M] (f : ℕ → M) {i n : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 2), f j = ∑ j ∈ Finset.range n, f (ins2 i j) + (f i + f (i + 1)) := by
  have h1 : Finset.range (n + 2) = Finset.Ico 0 (n + 2) := by simp
  have h2 : Finset.range n = Finset.Ico 0 n := by simp
  rw [h1, h2, ← Finset.sum_Ico_consecutive _ (Nat.zero_le i) (show i ≤ n + 2 by omega),
    ← Finset.sum_Ico_consecutive _ (show i ≤ i + 2 by omega) (show i + 2 ≤ n + 2 by omega),
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le i) hi]
  have hmid : ∑ j ∈ Finset.Ico i (i + 2), f j = f i + f (i + 1) := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), Finset.Ico_self,
      Finset.sum_empty, zero_add]
  have hleft : ∑ j ∈ Finset.Ico 0 i, f (ins2 i j) = ∑ j ∈ Finset.Ico 0 i, f j :=
    Finset.sum_congr rfl fun j hj => by
      simp only [ins2, (Finset.mem_Ico.mp hj).2, ↓reduceIte]
  have hright : ∑ j ∈ Finset.Ico i n, f (ins2 i j) = ∑ j ∈ Finset.Ico (i + 2) (n + 2), f j := by
    rw [← Finset.sum_Ico_add' f i n 2]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [ins2, show ¬ j < i by have := (Finset.mem_Ico.mp hj).1; omega, ↓reduceIte]
  rw [hmid, hleft, hright]
  abel

/-- A product over `n + 2` positions splits as the product over the skipped positions and the two
    positions `i`, `i + 1`. -/
theorem prod_range_ins2 {M : Type} [CommMonoid M] (f : ℕ → M) {i n : ℕ} (hi : i ≤ n) :
    ∏ j ∈ Finset.range (n + 2), f j = (∏ j ∈ Finset.range n, f (ins2 i j)) * (f i * f (i + 1)) := by
  have := sum_range_ins2 (M := Additive M) (fun j => Additive.ofMul (f j)) hi
  exact this

/-- The old position of a slot after removing the two slots at `i`. -/
def del2 (i j : ℕ) : ℕ := if j < i then j else j - 2

/-- Deleting two positions inverts skipping them. -/
theorem del2_ins2 (i k : ℕ) : del2 i (ins2 i k) = k := by
  simp only [del2, ins2]; split_ifs <;> omega

/-- Skipping two positions inverts deleting them, away from those positions. -/
theorem ins2_del2 {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) : ins2 i (del2 i j) = j := by
  simp only [del2, ins2]; split_ifs <;> omega

/-- Inserting two entries increases the length by two. -/
theorem length_insertTwo {α : Type} (w : List α) {i : ℕ} (hi : i ≤ w.length) (x y : α) :
    (insertTwo w i x y).length = w.length + 2 := by
  simp [insertTwo]; omega

/-- After inserting two entries, the old colours are read at the skipped positions. -/
theorem at'_insertTwo_ins2 (w : List (Fin d)) {i : ℕ} (hi : i ≤ w.length) (x y : Fin d) (k : ℕ) :
    at' (insertTwo w i x y) (ins2 i k) = at' w k := by
  simp only [at', insertTwo, ins2, List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 h2
  · simp [h1]
  · simp at h2; omega
  · simp at h2; omega
  · rw [List.length_take, min_eq_left hi]
    have : k + 2 - i = (k - i) + 2 := by omega
    rw [this]
    simp only [List.getElem?_cons_succ, List.getElem?_drop]
    congr 2
    omega

/-- The first inserted entry sits at position `i`. -/
theorem at'_insertTwo_left (w : List (Fin d)) {i : ℕ} (hi : i ≤ w.length) (x y : Fin d) :
    at' (insertTwo w i x y) i = x := by
  simp [at', insertTwo, hi]

/-- The second inserted entry sits at position `i + 1`. -/
theorem at'_insertTwo_right (w : List (Fin d)) {i : ℕ} (hi : i ≤ w.length) (x y : Fin d) :
    at' (insertTwo w i x y) (i + 1) = y := by
  simp [at', insertTwo, hi]

/-- The coefficient of the pair of an old slot `k` and a new slot `r`. -/
def edgeCoef (ids : ℕ → ℕ) (i r k : ℕ) : ZMod 2 :=
  (if ins2 i k < r ∧ ids (ins2 i k) < ids r then 1 else 0) +
    (if r < ins2 i k ∧ ids r < ids (ins2 i k) then 1 else 0)

/-- **The bilinear sum split at two inserted slots.** -/
theorem pairSum_split (ids : ℕ → ℕ) (v : ℕ → ZMod 2) {i n : ℕ} (hi : i ≤ n) :
    ∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2),
        (if a < b ∧ ids a < ids b then v a * v b else 0) =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          (if k < l ∧ ids (ins2 i k) < ids (ins2 i l) then v (ins2 i k) * v (ins2 i l) else 0) +
        ∑ k ∈ Finset.range n, (edgeCoef ids i i k * v (ins2 i k) * v i +
          edgeCoef ids i (i + 1) k * v (ins2 i k) * v (i + 1)) +
        (if ids i < ids (i + 1) then v i * v (i + 1) else 0) := by
  have hl : ∀ k, ins2 i k < i ↔ k < i := fun k => ins2_lt_left_iff i k
  have hl1 : ∀ k, ins2 i k < i + 1 ↔ k < i := fun k => by simp only [ins2]; split_ifs <;> omega
  have hr : ∀ k, i < ins2 i k ↔ i ≤ k := fun k => by simp only [ins2]; split_ifs <;> omega
  have hr1 : ∀ k, i + 1 < ins2 i k ↔ i ≤ k := fun k => by simp only [ins2]; split_ifs <;> omega
  simp only [sum_range_ins2 _ hi, ins2_lt_iff, hl, hl1, hr, hr1, lt_irrefl, false_and,
    lt_add_one, true_and, show ¬ i + 1 < i by omega, ↓reduceIte, add_zero, Finset.sum_add_distrib]
  simp only [edgeCoef, hl, hl1, hr, hr1, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  have e1 : ∀ k, (if i ≤ k ∧ ids i < ids (ins2 i k) then v i * v (ins2 i k) else 0) =
      (if i ≤ k ∧ ids i < ids (ins2 i k) then v (ins2 i k) * v i else 0) := fun k => by
    split_ifs <;> ring
  have e2 : ∀ k, (if i ≤ k ∧ ids (i + 1) < ids (ins2 i k) then v (i + 1) * v (ins2 i k) else 0) =
      (if i ≤ k ∧ ids (i + 1) < ids (ins2 i k) then v (ins2 i k) * v (i + 1) else 0) := fun k => by
    split_ifs <;> ring
  simp only [e1, e2]
  ring

/-- The coefficient of a pair of positions `X, x` with identifiers `idX, idx` in the bilinear
sum. -/
def posCoef (X idX x idx : ℕ) : ZMod 2 :=
  (if x < X ∧ idx < idX then 1 else 0) + (if X < x ∧ idX < idx then 1 else 0)

/-- The position coefficient away from the moved position. -/
theorem posCoef_eq {X idX x idx : ℕ} (h1 : x ≠ X) (h2 : idx ≠ idX) :
    posCoef X idX x idx = (if idx < idX then 1 else 0) + (if X < x then 1 else 0) := by
  have one_add : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [posCoef]
  rcases Nat.lt_or_gt_of_ne h1 with h | h <;> rcases Nat.lt_or_gt_of_ne h2 with h' | h'
  · simp [h, h', not_lt.mpr (le_of_lt h), not_lt.mpr (le_of_lt h')]
  · simp [h, h', not_lt.mpr (le_of_lt h), not_lt.mpr (le_of_lt h')]
  · simp [h, h', not_lt.mpr (le_of_lt h), not_lt.mpr (le_of_lt h'), one_add]
  · simp [h, h', not_lt.mpr (le_of_lt h), not_lt.mpr (le_of_lt h')]

/-- **The interleaving identity**: for a slot outside the two joined arcs, its pair coefficients
with the two capped slots equal the change of its pair coefficient with the far end of the second
arc when that end takes the identifier of the first arc. -/
theorem interleave_coef {i x b P Q idx : ℕ} (hxi : x ≠ i) (hxi1 : x ≠ i + 1) (hxb : x ≠ b)
    (hP : idx ≠ P) (hQ : idx ≠ Q) :
    posCoef i P x idx + posCoef (i + 1) Q x idx = posCoef b P x idx + posCoef b Q x idx := by
  rw [posCoef_eq hxi hP, posCoef_eq hxi1 hQ, posCoef_eq hxb hP, posCoef_eq hxb hQ]
  have h : (i < x) ↔ (i + 1 < x) := by omega
  simp only [h]
  have key : ∀ a b c d : ZMod 2, a + c + (b + c) = a + d + (b + d) := by decide
  exact key _ _ _ _

/-- `1 + 1 = 0` in `ZMod 2`. -/
theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- `a + a = 0` in `ZMod 2`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have key : ∀ b : ZMod 2, b + b = 0 := by decide
  exact key a

/-- The identity of the sign terms at a cap joining two arcs, in `ZMod 2`. -/
theorem merge_algebra : ∀ li li1 Si Si1 c pu sP sA sQ Da Db : ZMod 2,
    li * (pu + sP) + li1 * (pu + sP + sA) +
      ((pu + sP) * Si + (pu + sP + sA) * Si1 + c * ((pu + sP) * (pu + sP + sA))) =
    (li * sP + li1 * (sP + sA) + c * (sP + sP * sA)) +
      (sP * Si + (sP + sA) * Si1 + (sP + sA + sQ) * (Si + Si1 + Da * pu + Db * (pu + sP + sA + sQ)) +
        (Da + Db * (1 + (sP + sA + sQ)) + li + li1 + c * (1 + sA)) * pu) +
      (pu + sP + sA + sQ) * (Si + Si1 + Da * pu + Db * (pu + sP + sA + sQ)) := by
  decide

/-- The position coefficient is invariant under skipping two positions. -/
theorem posCoef_ins2 (i r Z k idk : ℕ) : posCoef (ins2 i r) Z (ins2 i k) idk = posCoef r Z k idk := by
  simp only [posCoef, ins2_lt_iff]

/-- **The bilinear sum after changing one identifier.** -/
theorem pf_update (ids : ℕ → ℕ) (v : ℕ → ZMod 2) {r n : ℕ} (hr : r < n) (Z : ℕ) :
    ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        (if k < l ∧ Function.update ids r Z k < Function.update ids r Z l then v k * v l else 0) =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          (if k < l ∧ ids k < ids l then v k * v l else 0) +
        v r * ∑ l ∈ Finset.range n, (posCoef r Z l (ids l) + posCoef r (ids r) l (ids l)) * v l := by
  have point : ∀ k l, (if k < l ∧ Function.update ids r Z k < Function.update ids r Z l then
        v k * v l else 0) = (if k < l ∧ ids k < ids l then v k * v l else 0) +
      ((if k = r then ((if r < l ∧ Z < ids l then 1 else 0) + (if r < l ∧ ids r < ids l then 1 else 0))
          * v r * v l else 0) +
        (if l = r then ((if k < r ∧ ids k < Z then 1 else 0) + (if k < r ∧ ids k < ids r then 1 else 0))
          * v k * v r else 0)) := by
    intro k l
    by_cases hk : k = r <;> by_cases hl : l = r
    · subst hk; subst hl; simp
    · subst hk
      simp only [Function.update_self, Function.update_of_ne hl, ↓reduceIte, hl]
      split_ifs <;> simp_all [zmod2_add_self]
    · subst hl
      simp only [Function.update_self, Function.update_of_ne hk, ↓reduceIte, hk]
      split_ifs <;> simp_all [zmod2_add_self]
    · simp only [Function.update_of_ne hk, Function.update_of_ne hl, hk, hl, ↓reduceIte, add_zero]
  simp only [point, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_range, hr, ↓reduceIte]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [posCoef]
  split_ifs <;> ring

namespace ArcState

variable {par} (σ : ArcState K d)

/-- A pair of legs not both moved is not swapped. -/
theorem pair_not_swap (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1) {j : ℕ}
    (hj : j < σ.len) : ¬ ((j = i ∧ σ.partner j = i + 1) ∨ (j = i + 1 ∧ σ.partner j = i)) := by
  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact hp h
  · apply hp
    have := hwf.partner_partner (i + 1) hi
    rw [h] at this
    exact this

/-- The arc product after crossing two non-partner legs. -/
theorem crossNe_arcProd (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (w : List (Fin d)) (hw : i + 1 < w.length) :
    (σ.crossNe i).arcProd w = σ.arcProd (swapAt w i) := by
  simp only [arcProd, crossNe]
  rw [← Equiv.Perm.prod_comp (Equiv.swap i (i + 1)) _ _ (swap_support_subset hi)]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : j < σ.len := Finset.mem_range.mp hj
  simp only [Function.comp, Equiv.swap_apply_self]
  have hc := swap_lt_iff (σ.pair_not_swap hwf hi hp hj')
  simp only [hc, at'_swapAt w i hw]

/-- The linear sum after crossing two non-partner legs. -/
theorem crossNe_linSum {i : ℕ} (hi : i + 1 < σ.len) (w : List (Fin d)) (hw : i + 1 < w.length) :
    (σ.crossNe i).linSum (par := par) w = σ.linSum (par := par) (swapAt w i) := by
  simp only [linSum, crossNe]
  rw [← Equiv.Perm.sum_comp (Equiv.swap i (i + 1)) _ _ (swap_support_subset hi)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, Equiv.swap_apply_self, at'_swapAt w i hw]

/-- In a well-formed arc state, adjacent legs that are not partners carry distinct arcs. -/
theorem ids_ne_of_partner_ne (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1) :
    σ.ids i ≠ σ.ids (i + 1) := by
  intro h
  rcases hwf.ids_eq i (by omega) (i + 1) hi h.symm with h1 | h1
  · omega
  · exact hp h1.symm

/-- Negation in `ZMod 2` is the identity. -/
alias zmod2_neg := ZMod.neg_eq_self_mod_two

/-- The pair sum after crossing two non-partner legs. -/
theorem crossNe_pairSum (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (w : List (Fin d)) (hw : i + 1 < w.length) :
    (σ.crossNe i).pairSum (par := par) w =
      σ.pairSum (par := par) (swapAt w i) + par (at' w i) * par (at' w (i + 1)) := by
  set τ := Equiv.swap i (i + 1) with hτ
  have hids := σ.ids_ne_of_partner_ne hwf hi hp
  show ∑ j ∈ Finset.range σ.len, ∑ k ∈ Finset.range σ.len,
      (if j < k ∧ σ.ids (τ j) < σ.ids (τ k) then par (at' w j) * par (at' w k) else 0) =
    ∑ j ∈ Finset.range σ.len, ∑ k ∈ Finset.range σ.len,
      (if j < k ∧ σ.ids j < σ.ids k then par (at' (swapAt w i) j) * par (at' (swapAt w i) k) else 0) +
    par (at' w i) * par (at' w (i + 1))
  simp only [at'_swapAt w i hw]
  rw [← Equiv.Perm.sum_comp τ _ _ (swap_support_subset hi)]
  have inner : ∀ j, (∑ k ∈ Finset.range σ.len,
      if τ j < k ∧ σ.ids (τ (τ j)) < σ.ids (τ k) then par (at' w (τ j)) * par (at' w k) else 0) =
      ∑ k ∈ Finset.range σ.len,
      if τ j < τ k ∧ σ.ids j < σ.ids k then par (at' w (τ j)) * par (at' w (τ k)) else 0 := by
    intro j
    rw [← Equiv.Perm.sum_comp τ _ _ (swap_support_subset hi)]
    simp only [hτ, Equiv.swap_apply_self]
  simp only [inner]
  -- the difference is supported at the two exchanged pairs
  set A : ℕ → ℕ → ZMod 2 := fun j k =>
    if τ j < τ k ∧ σ.ids j < σ.ids k then par (at' w (τ j)) * par (at' w (τ k)) else 0 with hA
  set B : ℕ → ℕ → ZMod 2 := fun j k =>
    if j < k ∧ σ.ids j < σ.ids k then par (at' w (τ j)) * par (at' w (τ k)) else 0 with hB
  change ∑ j ∈ Finset.range σ.len, ∑ k ∈ Finset.range σ.len, A j k =
    ∑ j ∈ Finset.range σ.len, ∑ k ∈ Finset.range σ.len, B j k + _
  have hsame : ∀ j k, ¬ ((j = i ∧ k = i + 1) ∨ (j = i + 1 ∧ k = i)) → A j k = B j k := by
    intro j k hjk
    have hlt := swap_lt_iff hjk
    rw [← hτ] at hlt
    simp only [hA, hB, hlt]
  have hdiff : ∑ j ∈ Finset.range σ.len, ∑ k ∈ Finset.range σ.len, (A j k - B j k) =
      (A i (i + 1) - B i (i + 1)) + (A (i + 1) i - B (i + 1) i) := by
    rw [Finset.sum_eq_add i (i + 1) (by omega)]
    · congr 1
      · rw [Finset.sum_eq_single (i + 1)]
        · intro k _ hk
          rw [hsame i k (by omega), sub_self]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [Finset.sum_eq_single i]
        · intro k _ hk
          rw [hsame (i + 1) k (by omega), sub_self]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hsame j k (by omega), sub_self]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  have hval : (A i (i + 1) - B i (i + 1)) + (A (i + 1) i - B (i + 1) i) =
      par (at' w i) * par (at' w (i + 1)) := by
    simp only [hA, hB, hτ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases lt_or_gt_of_ne hids with h | h
    · simp [h, not_lt.mpr (le_of_lt h), mul_comm]
    · simp [h, not_lt.mpr (le_of_lt h)]
  rw [← hval, ← hdiff]
  simp only [Finset.sum_sub_distrib]
  ring

/-- **A crossing of two distinct arcs** moves the arc state by exchanging the two slots. -/
theorem step_cross_ne (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1) :
    step par (.cross i) (σ.eval (par := par)) = (σ.crossNe i).eval (par := par) := by
  funext w
  simp only [step, eval]
  by_cases hw : w.length = σ.len
  · have hw' : i + 1 < w.length := hw ▸ hi
    have hlen : (σ.crossNe i).len = σ.len := rfl
    simp only [hw', ↓reduceIte, length_swapAt]
    simp only [hw, hlen, ↓reduceIte]
    rw [σ.crossNe_arcProd hwf hi hp w hw', σ.crossNe_linSum hi w hw', σ.crossNe_pairSum hwf hi hp w hw']
    change _ = σ.factor * _ * bitSign (σ.const + _ + _)
    simp only [bitSign_add]
    ring
  · have hlen : (σ.crossNe i).len = σ.len := rfl
    simp only [hw, hlen, length_swapAt, ↓reduceIte, mul_zero, ite_self]

/-! ## A crossing of the two ends of one arc -/

/-- The exchange of the two adjacent ends of one arc: the arc matrix is transposed and the sign
`(-1)^{p(x)p(y)} = (-1)^{p(x)(1 + s)}` becomes a linear term. -/
def crossSame (i : ℕ) : ArcState K d :=
  { σ with
    lin := fun j => σ.lin (Equiv.swap i (i + 1) j) + if j = i then 1 + σ.shift (σ.ids i) else 0
    mat := fun a => if a = σ.ids i then (σ.mat a)ᵀ else σ.mat a }

/-- Crossing two legs of the same arc preserves homogeneity. -/
theorem crossSame_homog (hh : σ.Homog par) (i : ℕ) : (σ.crossSame i).Homog par := by
  intro j hj x y hxy
  simp only [crossSame] at hxy ⊢
  split_ifs at hxy with ha
  · have := hh j hj y x hxy
    rw [this]
    have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
    exact (h2 _ _).symm
  · exact hh j hj x y hxy

/-- Swapping the entries at two partner legs leaves the pair sum unchanged. -/
theorem crossSame_pairSum (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i = i + 1)
    (w : List (Fin d)) (hw : i + 1 < w.length) :
    σ.pairSum (par := par) (swapAt w i) = σ.pairSum (par := par) w := by
  set τ := Equiv.swap i (i + 1) with hτ
  have hid : σ.ids (i + 1) = σ.ids i := by rw [← hp]; exact hwf.ids_partner i (by omega)
  have hidτ : ∀ j, σ.ids (τ j) = σ.ids j := by
    intro j
    rcases eq_or_ne j i with rfl | h1
    · rw [hτ, Equiv.swap_apply_left, hid]
    · rcases eq_or_ne j (i + 1) with rfl | h2
      · rw [hτ, Equiv.swap_apply_right, hid]
      · rw [hτ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [pairSum, at'_swapAt w i hw]
  rw [← Equiv.Perm.sum_comp τ _ _ (swap_support_subset hi)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.Perm.sum_comp τ _ _ (swap_support_subset hi)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hτ, Equiv.swap_apply_self] at hidτ ⊢
  rw [hidτ j, hidτ k]
  by_cases hjk : (j = i ∧ k = i + 1) ∨ (j = i + 1 ∧ k = i)
  · rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hid]
    · simp [hid]
  · simp only [swap_lt_iff hjk]

/-- The arc product after crossing two partner legs. -/
theorem crossSame_arcProd (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i = i + 1)
    (w : List (Fin d)) (hw : i + 1 < w.length) :
    (σ.crossSame i).arcProd w = σ.arcProd (swapAt w i) := by
  have hp' : σ.partner (i + 1) = i := by rw [← hp]; exact hwf.partner_partner i (by omega)
  simp only [arcProd, crossSame]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : j < σ.len := Finset.mem_range.mp hj
  rcases eq_or_ne j i with rfl | h1
  · simp only [hp, lt_add_one, ↓reduceIte, Matrix.transpose_apply, at'_swapAt w j hw,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  · rcases eq_or_ne j (i + 1) with rfl | h2
    · simp [hp']
    · have hk1 : σ.partner j ≠ i := fun h => h2 (by
        have := hwf.partner_partner j hj'; rw [h, hp] at this; exact this.symm)
      have hk2 : σ.partner j ≠ i + 1 := fun h => h1 (by
        have := hwf.partner_partner j hj'; rw [h, hp'] at this; exact this.symm)
      have hid : σ.ids j ≠ σ.ids i := fun h => by
        rcases hwf.ids_eq i (by omega) j hj' h with h' | h'
        · exact h1 h'
        · exact h2 (h'.trans hp)
      simp only [hid, ↓reduceIte, at'_swapAt w i hw, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- The linear sum after crossing two partner legs. -/
theorem crossSame_linSum {i : ℕ} (hi : i + 1 < σ.len) (w : List (Fin d)) (hw : i + 1 < w.length) :
    (σ.crossSame i).linSum (par := par) w =
      σ.linSum (par := par) (swapAt w i) + (1 + σ.shift (σ.ids i)) * par (at' w i) := by
  simp only [linSum, crossSame, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range, show i < σ.len by omega, ↓reduceIte]
  congr 1
  rw [← Equiv.Perm.sum_comp (Equiv.swap i (i + 1)) _ _ (swap_support_subset hi)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.swap_apply_self, at'_swapAt w i hw]

/-- **A crossing of the two ends of one arc** moves the arc state by `crossSame`. -/
theorem step_cross_same (hwf : σ.WF) (hh : σ.Homog par) {i : ℕ} (hi : i + 1 < σ.len)
    (hp : σ.partner i = i + 1) :
    step par (.cross i) (σ.eval (par := par)) = (σ.crossSame i).eval (par := par) := by
  funext w
  simp only [step, eval]
  by_cases hw : w.length = σ.len
  · have hw' : i + 1 < w.length := hw ▸ hi
    have hlen : (σ.crossSame i).len = σ.len := rfl
    simp only [hw', ↓reduceIte, length_swapAt]
    simp only [hw, hlen, ↓reduceIte]
    rw [σ.crossSame_arcProd hwf hi hp w hw', σ.crossSame_linSum hi w hw',
      σ.crossSame_pairSum hwf hi hp w hw']
    change _ = σ.factor * _ * bitSign (σ.const + _ + _)
    by_cases h0 : σ.mat (σ.ids i) (at' w i) (at' w (i + 1)) = 0
    · have hz : σ.arcProd (swapAt w i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (show i < σ.len by omega)) ?_
        simp only [hp, lt_add_one, ↓reduceIte, at'_swapAt w i hw', Equiv.swap_apply_left,
          Equiv.swap_apply_right, h0]
      rw [hz]
      ring
    · have hpar := hh i (by omega) (at' w (i + 1)) (at' w i) h0
      have hsq : par (at' w i) * par (at' w (i + 1)) = (1 + σ.shift (σ.ids i)) * par (at' w i) := by
        rw [hpar]
        have key : ∀ a b : ZMod 2, (a + b) * a = (1 + b) * (a + b) := by decide
        exact key _ _
      have hpairs : (σ.crossSame i).pairSum (par := par) w = σ.pairSum (par := par) w := rfl
      rw [hsq, hpairs]
      simp only [bitSign_add]
      ring
  · have hlen : (σ.crossSame i).len = σ.len := rfl
    simp only [hw, hlen, length_swapAt, ↓reduceIte, mul_zero, ite_self]

/-! ## A matrix on one slot -/

/-- The colours after setting an entry. -/
theorem at'_set (w : List (Fin d)) {i : ℕ} (hi : i < w.length) (x : Fin d) (j : ℕ) :
    at' (w.set i x) j = if j = i then x else at' w j := by
  simp only [at', List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The coefficient of the pair of slots `i, j` in `pairSum`. -/
def pairCoef (i j : ℕ) : ZMod 2 :=
  (if i < j ∧ σ.ids i < σ.ids j then 1 else 0) + (if j < i ∧ σ.ids j < σ.ids i then 1 else 0)

/-- The linear sum after setting an entry. -/
theorem linSum_set (w : List (Fin d)) {i : ℕ} (hi : i < σ.len) (hw : i < w.length) (x y : Fin d) :
    σ.linSum (par := par) (w.set i x) =
      σ.linSum (par := par) (w.set i y) + σ.lin i * (par x - par y) := by
  simp only [linSum, at'_set w hw]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi)]
  simp only [↓reduceIte]
  have hrest : ∀ v : Fin d, ∑ j ∈ (Finset.range σ.len).erase i,
      σ.lin j * par (if j = i then v else at' w j) =
      ∑ j ∈ (Finset.range σ.len).erase i, σ.lin j * par (at' w j) := fun v =>
    Finset.sum_congr rfl fun j hj => by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  rw [hrest x, hrest y]
  ring

/-- The pair sum after setting an entry. -/
theorem pairSum_set (w : List (Fin d)) {i : ℕ} (hi : i < σ.len) (hw : i < w.length) (x y : Fin d) :
    σ.pairSum (par := par) (w.set i x) = σ.pairSum (par := par) (w.set i y) +
      (par x - par y) * ∑ j ∈ Finset.range σ.len, σ.pairCoef i j * par (at' w j) := by
  have point : ∀ j k, (if j < k ∧ σ.ids j < σ.ids k then
        par (if j = i then x else at' w j) * par (if k = i then x else at' w k) else 0) =
      (if j < k ∧ σ.ids j < σ.ids k then
        par (if j = i then y else at' w j) * par (if k = i then y else at' w k) else 0) +
      (par x - par y) * ((if j = i then (if i < k ∧ σ.ids i < σ.ids k then par (at' w k) else 0) else 0) +
        (if k = i then (if j < i ∧ σ.ids j < σ.ids i then par (at' w j) else 0) else 0)) := by
    intro j k
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst hj; subst hk; simp
    · subst hj; simp only [hk, ↓reduceIte]; split_ifs <;> ring
    · subst hk; simp only [hj, ↓reduceIte]; split_ifs <;> ring
    · simp only [hj, hk, ↓reduceIte]; ring
  simp only [pairSum, at'_set w hw, point, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_ite_eq', Finset.mem_range, hi, ↓reduceIte]
  simp only [pairCoef, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp [hi])]
  simp only [↓reduceIte]

/-- The left end of the arc of the slot `i`. -/
def leftEnd (i : ℕ) : ℕ := if i < σ.partner i then i else σ.partner i

/-- The arc factors other than the one of the slot `i`, at a word. -/
def restProd (i : ℕ) (w : List (Fin d)) : K :=
  ∏ j ∈ (Finset.range σ.len).erase (σ.leftEnd i),
    if j < σ.partner j then σ.mat (σ.ids j) (at' w (σ.partner j)) (at' w j) else 1

/-- The factor of the arc of the slot `i`, as a function of the value `x` at `i`. -/
def arcAt (i : ℕ) (w : List (Fin d)) (x : Fin d) : K :=
  if i < σ.partner i then σ.mat (σ.ids i) (at' w (σ.partner i)) x
  else σ.mat (σ.ids i) x (at' w (σ.partner i))

/-- Setting entry `i` of `w` to `x` makes the arc product the arc factor `σ.arcAt i w x` of the arc
    through `i` times the product `σ.restProd i w` over the other arcs. -/
theorem arcProd_set (hwf : σ.WF) {i : ℕ} (hi : i < σ.len) (w : List (Fin d)) (hw : i < w.length)
    (x : Fin d) : σ.arcProd (w.set i x) = σ.arcAt i w x * σ.restProd i w := by
  have hc := hwf.partner_lt i hi
  have hne := hwf.partner_ne i hi
  have hcc := hwf.partner_partner i hi
  have hj0 : σ.leftEnd i ∈ Finset.range σ.len := by
    simp only [leftEnd]; split_ifs <;> simp [*]
  rw [arcProd, ← Finset.mul_prod_erase _ _ hj0]
  congr 1
  · simp only [leftEnd, arcAt]
    by_cases hic : i < σ.partner i
    · simp only [hic, ↓reduceIte, at'_set w hw, hne, ↓reduceIte]
    · have hci : σ.partner i < i := by omega
      simp only [hic, ↓reduceIte, hcc, hci, at'_set w hw, hne, hwf.ids_partner i hi]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjne := Finset.ne_of_mem_erase hj
    have hjr : j < σ.len := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    by_cases hjl : j < σ.partner j
    · have h1 : j ≠ i := by
        rintro rfl
        apply hjne
        simp [leftEnd, hjl]
      have h2 : σ.partner j ≠ i := by
        intro h
        apply hjne
        have : j = σ.partner i := by rw [← h, hwf.partner_partner j hjr]
        subst this
        have hlt : ¬ i < σ.partner i := by rw [hcc] at hjl; omega
        simp only [leftEnd, hlt, ↓reduceIte]
      simp only [hjl, ↓reduceIte, at'_set w hw, h1, h2]
    · simp only [hjl, ↓reduceIte]

/-- The state after a matrix `A` (homogeneous of shift `sA`) on the slot `i`. -/
def matState (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) : ArcState K d :=
  { σ with
    mat := Function.update σ.mat (σ.ids i)
      (if i < σ.partner i then σ.mat (σ.ids i) * Aᵀ else A * σ.mat (σ.ids i))
    shift := Function.update σ.shift (σ.ids i) (σ.shift (σ.ids i) + sA)
    lin := fun j => if j = i then σ.lin i else σ.lin j + sA * σ.pairCoef i j
    const := σ.const + σ.lin i * sA }

/-- The pair coefficient of a leg with itself is zero. -/
theorem pairCoef_self (i : ℕ) : σ.pairCoef i i = 0 := by simp [pairCoef]

/-- Setting an entry to its own colour leaves the list unchanged. -/
theorem set_at'_self (w : List (Fin d)) {i : ℕ} (hw : i < w.length) : w.set i (at' w i) = w := by
  simp only [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some,
    List.set_getElem_self]

/-- A matrix move at `i` does not change the rest product at `i`. -/
theorem matState_restProd (hwf : σ.WF) {i : ℕ} (hi : i < σ.len) (A : Matrix (Fin d) (Fin d) K)
    (sA : ZMod 2) (w : List (Fin d)) :
    (σ.matState i A sA).restProd i w = σ.restProd i w := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjne := Finset.ne_of_mem_erase hj
  have hjr : j < σ.len := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
  by_cases hjl : j < σ.partner j
  · have hid : σ.ids j ≠ σ.ids i := by
      intro h
      rcases hwf.ids_eq i hi j hjr h with h1 | h1
      · apply hjne
        subst h1
        simp [leftEnd, hjl]
      · apply hjne
        have hpj : σ.partner j = σ.partner (σ.partner i) := by rw [h1]
        rw [hwf.partner_partner i hi] at hpj
        rw [hpj] at hjl
        have hlt : ¬ i < σ.partner i := by rw [← h1]; omega
        simp only [leftEnd, hlt, ↓reduceIte, h1]
    simp only [matState, hjl, ↓reduceIte, Function.update_of_ne hid]
  · simp only [matState, hjl, ↓reduceIte]

/-- **A matrix on one slot** moves the arc state by `matState`. -/
theorem step_mat (hwf : σ.WF) {i : ℕ} (hi : i < σ.len) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2)
    (hA : ∀ x y, A y x ≠ 0 → par y = par x + sA) :
    step par (.mat i A) (σ.eval (par := par)) = (σ.matState i A sA).eval (par := par) := by
  funext w
  simp only [step, eval]
  have hlen : (σ.matState i A sA).len = σ.len := rfl
  by_cases hw : w.length = σ.len
  · have hw' : i < w.length := hw ▸ hi
    simp only [hw, hi, hlen, List.length_set, ↓reduceIte]
    set S := ∑ j ∈ Finset.range σ.len, σ.pairCoef i j * par (at' w j) with hS
    have hlin' : (σ.matState i A sA).linSum (par := par) w = σ.linSum (par := par) w + sA * S := by
      simp only [linSum, matState, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · subst h; rw [pairCoef_self]; ring
      · ring
    have hpair' : (σ.matState i A sA).pairSum (par := par) w = σ.pairSum (par := par) w := rfl
    have hsign : ∀ x, A (at' w i) x ≠ 0 →
        σ.const + σ.linSum (par := par) (w.set i x) + σ.pairSum (par := par) (w.set i x) =
          (σ.matState i A sA).const + (σ.matState i A sA).linSum (par := par) w +
            (σ.matState i A sA).pairSum (par := par) w := by
      intro x hx
      have hpar := hA x (at' w i) hx
      have hd : par x - par (at' w i) = sA := by
        rw [hpar]
        have key : ∀ a b : ZMod 2, a - (a + b) = b := by decide
        exact key _ _
      rw [σ.linSum_set w hi hw' x (at' w i), σ.pairSum_set w hi hw' x (at' w i), set_at'_self w hw',
        hd, hlin', hpair']
      change _ = σ.const + σ.lin i * sA + _ + _
      ring
    have hwf' : (σ.matState i A sA).WF :=
      ⟨hwf.partner_lt, hwf.partner_ne, hwf.partner_partner, hwf.ids_partner, hwf.ids_eq, hwf.ids_lt⟩
    have harc' : (σ.matState i A sA).arcProd w =
        (∑ x, A (at' w i) x * σ.arcAt i w x) * σ.restProd i w := by
      conv_lhs => rw [← set_at'_self w hw']
      rw [(σ.matState i A sA).arcProd_set hwf' hi w hw' (at' w i), σ.matState_restProd hwf hi A sA w]
      congr 1
      simp only [arcAt, matState, Function.update_self]
      split_ifs with hic
      · simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      · simp only [Matrix.mul_apply]
    rw [harc']
    have hterm : ∀ x, A (at' w i) x * (σ.factor * σ.arcProd (w.set i x) *
        bitSign (σ.const + σ.linSum (par := par) (w.set i x) + σ.pairSum (par := par) (w.set i x))) =
        A (at' w i) x * σ.arcAt i w x * (σ.factor * σ.restProd i w *
          bitSign ((σ.matState i A sA).const + (σ.matState i A sA).linSum (par := par) w +
            (σ.matState i A sA).pairSum (par := par) w)) := by
      intro x
      by_cases hx : A (at' w i) x = 0
      · rw [hx]; ring
      · rw [hsign x hx, σ.arcProd_set hwf hi w hw' x]
        ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_mul]
    change _ = σ.factor * _ * _
    ring
  · simp only [hw, hlen, List.length_set, ↓reduceIte, mul_zero, Finset.sum_const_zero, ite_self]

end ArcState

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
