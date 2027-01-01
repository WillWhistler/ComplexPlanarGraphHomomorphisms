module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Nat.Pairing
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Monotone bounds of codes by sizes

Theorem 45.2 (for a bound on the remaining shape, natural entries are enumerated up to the bound, with
products for tuples, disjoint unions for alternatives, and lists up to the bound of the preceding finite lists;
with the sizes of the component lists also bounded this includes every description in the bound, by induction on
its construction) and Theorem 42.2.

A code type carries a size of its values (`RawSize.size`: the largest length of a list and the largest natural
number or absolute value of an integer occurring in the value) and a monotone primitive recursive bound of the
code of a value by its size (`RawSize.bound`, `RawSize.le`). Instances: `ℕ`, `ℤ`, `Bool`, products, options and
lists, so every type built from these has one, with the bound computed by induction on the construction.

* `listBound e L`: the code of a list of length at most `L` whose entries have codes at most `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Bound

open Encodable

/-- **A size of the values of a code type with a monotone bound of their codes.** -/
class RawSize (α : Type) [Encodable α] where
  size : α → ℕ
  bound : ℕ → ℕ
  mono : Monotone bound
  primrec : Primrec bound
  le : ∀ x, encode x ≤ bound (size x)

namespace RawSize

/-- A value of raw size at most `m` has code at most `bound α m`. -/
theorem le_of_size {α : Type} [Encodable α] [RawSize α] {x : α} {m : ℕ} (h : size x ≤ m) :
    encode x ≤ bound α m :=
  (le x).trans (mono h)

/-- The raw size of a natural number. -/
instance nat : RawSize ℕ where
  size := id
  bound := id
  mono := monotone_id
  primrec := Primrec.id
  le _ := le_rfl

/-- The code of an integer `z` is at most `2 |z| + 1`. -/
theorem encode_int_le (z : ℤ) : encode z ≤ 2 * z.natAbs + 1 := by
  rcases z with n | n
  · have h : encode (Int.ofNat n) = 2 * n := rfl
    have h' : (Int.ofNat n).natAbs = n := rfl
    rw [h, h']
    omega
  · have h : encode (Int.negSucc n) = 2 * n + 1 := rfl
    have h' : (Int.negSucc n).natAbs = n + 1 := rfl
    rw [h, h']
    omega

/-- The raw size of an integer. -/
instance int : RawSize ℤ where
  size z := z.natAbs
  bound m := 2 * m + 1
  mono _ _ h := by simp only; omega
  primrec := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  le z := encode_int_le z

/-- The raw size of a boolean. -/
instance bool : RawSize Bool where
  size _ := 0
  bound _ := 1
  mono _ _ _ := le_rfl
  primrec := Primrec.const 1
  le b := by cases b <;> decide

section Constructions

variable {α β : Type} [Encodable α] [Encodable β] [RawSize α] [RawSize β]

/-- `x ↦ (x + 1)²` as a product. -/
def sqSucc (x : ℕ) : ℕ := (x + 1) * (x + 1)

/-- The bound `sqSucc` is monotone. -/
theorem sqSucc_mono {x y : ℕ} (h : x ≤ y) : sqSucc x ≤ sqSucc y :=
  Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 1)

/-- The function `sqSucc` is primitive recursive. -/
theorem sqSucc_primrec : Primrec sqSucc :=
  Primrec.nat_mul.comp Primrec.succ Primrec.succ

/-- The pairing of `a` and `b` is below `sqSucc (max a b)`. -/
theorem pair_lt_sqSucc (a b : ℕ) : Nat.pair a b < sqSucc (max a b) := by
  have h := Nat.pair_lt_max_add_one_sq a b
  rwa [pow_two] at h

/-- Every number is at most its `sqSucc`. -/
theorem le_sqSucc (y : ℕ) : y ≤ sqSucc y :=
  (Nat.le_succ y).trans (Nat.le_mul_self (y + 1))

/-- The raw size of a pair. -/
instance prod : RawSize (α × β) where
  size p := max (size p.1) (size p.2)
  bound m := sqSucc (max (bound α m) (bound β m))
  mono a b h := sqSucc_mono (max_le_max (mono h) (mono h))
  primrec := sqSucc_primrec.comp (Primrec.nat_max.comp RawSize.primrec RawSize.primrec)
  le p := by
    obtain ⟨a, b⟩ := p
    show encode (a, b) ≤ sqSucc (max (bound α (max (size a) (size b))) (bound β (max (size a) (size b))))
    rw [encode_prod_val]
    refine (pair_lt_sqSucc _ _).le.trans (sqSucc_mono (max_le_max ?_ ?_))
    · exact le_of_size (le_max_left _ _)
    · exact le_of_size (le_max_right _ _)

/-- The raw size of an optional value. -/
instance option : RawSize (Option α) where
  size o := o.elim 0 size
  bound m := bound α m + 1
  mono a b h := Nat.add_le_add_right (mono h) 1
  primrec := Primrec.succ.comp RawSize.primrec
  le o := by
    cases o with
    | none => rw [encode_none]; exact Nat.zero_le _
    | some a => rw [encode_some]; exact Nat.succ_le_succ (le a)

/-- The step of the list bound: `y ↦ (max e y + 1)²`. -/
def listStep (e y : ℕ) : ℕ := sqSucc (max e y)

/-- **The code of a list of length at most `L` with entries of code at most `e`.** -/
def listBound (e L : ℕ) : ℕ := (listStep e)^[L] 0

/-- Every number is at most its list step. -/
theorem le_listStep (e y : ℕ) : y ≤ listStep e y :=
  (le_max_right e y).trans (le_sqSucc _)

/-- The list step is monotone in both arguments. -/
theorem listStep_mono {e e' y y' : ℕ} (he : e ≤ e') (hy : y ≤ y') : listStep e y ≤ listStep e' y' :=
  sqSucc_mono (max_le_max he hy)

/-- The list bound is monotone in both arguments. -/
theorem listBound_mono {e e' L L' : ℕ} (he : e ≤ e') (hL : L ≤ L') : listBound e L ≤ listBound e' L' := by
  unfold listBound
  have h1 : ∀ k, (listStep e)^[k] 0 ≤ (listStep e')^[k] 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact listStep_mono he ih
  have h2 : ∀ k j, (listStep e')^[k] 0 ≤ (listStep e')^[k + j] 0 := by
    intro k j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (le_listStep _ _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hL
  exact (h1 L).trans (h2 L j)

/-- The function `listBound` is primitive recursive. -/
theorem listBound_primrec : Primrec₂ listBound :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 0)
    (sqSucc_primrec.comp (Primrec.nat_max.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to₂

/-- The code of a list with entries of code at most `e` is at most the list bound. -/
theorem encode_list_le {e : ℕ} : ∀ l : List α, (∀ a ∈ l, encode a ≤ e) → encode l ≤ listBound e l.length
  | [], _ => by simp [listBound]
  | a :: l, h => by
    rw [encode_list_cons, List.length_cons, listBound, Function.iterate_succ_apply']
    have ha := h a List.mem_cons_self
    have hl := encode_list_le l fun b hb => h b (List.mem_cons_of_mem a hb)
    exact Nat.succ_le_of_lt ((pair_lt_sqSucc _ _).trans_le (sqSucc_mono (max_le_max ha hl)))

/-- The largest size of the entries of a list. -/
def maxSize (l : List α) : ℕ := l.foldr (fun a m => max (size a) m) 0

/-- Every member of a list has size at most the largest size. -/
theorem size_le_maxSize {l : List α} {a : α} (h : a ∈ l) : size a ≤ maxSize l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The largest size of a list is at most `m` when every member has size at most `m`. -/
theorem maxSize_le {l : List α} {m : ℕ} (h : ∀ a ∈ l, size a ≤ m) : maxSize l ≤ m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem b ha))

/-- The raw size of a list. -/
instance list : RawSize (List α) where
  size l := max l.length (maxSize l)
  bound m := listBound (bound α m) m
  mono a b h := listBound_mono (mono h) h
  primrec := listBound_primrec.comp RawSize.primrec Primrec.id
  le l := by
    show encode l ≤ listBound (bound α (max l.length (maxSize l))) (max l.length (maxSize l))
    have hsz : ∀ a ∈ l, size a ≤ max l.length (maxSize l) := fun a ha =>
      (size_le_maxSize ha).trans (le_max_right _ _)
    have h1 := encode_list_le (e := bound α (max l.length (maxSize l))) l fun a ha => le_of_size (hsz a ha)
    exact h1.trans (listBound_mono le_rfl (le_max_left _ _))

/-! ### Reading sizes -/

/-- A pair of values of raw size at most `m` has raw size at most `m`. -/
theorem size_prod_le {a : α} {b : β} {m : ℕ} (ha : size a ≤ m) (hb : size b ≤ m) : size (a, b) ≤ m :=
  max_le ha hb

/-- An optional value whose content has raw size at most `m` has raw size at most `m`. -/
theorem size_option_le {o : Option α} {m : ℕ} (h : ∀ a ∈ o, size a ≤ m) : size o ≤ m := by
  cases o with
  | none => exact Nat.zero_le _
  | some a => exact h a rfl

/-- **The size of a list** is at most `m` when its length and the sizes of its entries are. -/
theorem size_list_le {l : List α} {m : ℕ} (hlen : l.length ≤ m) (h : ∀ a ∈ l, size a ≤ m) : size l ≤ m :=
  max_le hlen (maxSize_le h)

end Constructions

end RawSize

end SymPlGH.Decision.Even.Bound
