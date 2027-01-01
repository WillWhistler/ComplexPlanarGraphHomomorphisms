module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-!
# Maps commuting with matrix units on index slots

See Lemma 17.19.

An **index slot** of a finite set of coordinates (`IdxShift`) marks the coordinates it acts on (its live coordinates),
reads off every coordinate a block and an index below `B`, and moves the index of a live coordinate to any other value
keeping the block; the other coordinates stay put (Lemma 17.27: a letter read on its read
projection). Its matrix units (`IdxShift.op`) send a live coordinate of the block with index `s` to the
coordinate with index `r`. For a matrix `K`, at live coordinates:

* if the units of a slot of the rows and of a slot of the columns commute with `K` (`OpCommute`), a nonzero entry has
  equal blocks and indices in the two slots (`OpCommute.support`), and moving both indices to one value keeps the entry
  (`OpCommute.shift`);
* if the units of two independent slots of the rows act alike on `K`, the first reversed (`OpBalancedOut`, a balanced
  product), a nonzero entry has equal blocks and indices in them (`OpBalancedOut.support`) and moving both indices to
  one value keeps the entry (`OpBalancedOut.shift`);
* likewise for two independent slots of the columns acting alike after `K`, the second reversed (`OpPairedIn`, a
  pairing).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

/-- **An index slot of a set of coordinates**: the live coordinates, a block and an index below `B` of every
coordinate, and the move of the index of a live coordinate to any value keeping the block and keeping it live; a
coordinate that is not live stays put. -/
structure IdxShift (O Blk : Type) (B : ℕ) where
  live : O → Bool
  blk : O → Blk
  idx : O → Fin B
  set : O → Fin B → O
  live_set : ∀ o r, live (set o r) = live o
  set_dead : ∀ o r, live o = false → set o r = o
  idx_set : ∀ o r, live o = true → idx (set o r) = r
  set_idx : ∀ o, set o (idx o) = o
  set_set : ∀ o r r', set (set o r) r' = set o r'
  blk_set : ∀ o r, blk (set o r) = blk o

namespace IdxShift

variable {O I Blk : Type} {B : ℕ} [DecidableEq O] [DecidableEq I] [DecidableEq Blk]

/-- **The matrix unit of a slot**: a live coordinate of the block `i` with index `s` goes to the coordinate with index
`r`. -/
def op (S : IdxShift O Blk B) (i : Blk) (r s : Fin B) : Matrix O O ℂ :=
  Matrix.of fun o' o => if S.live o = true ∧ S.blk o = i ∧ S.idx o = s ∧ o' = S.set o r then 1 else 0

/-- **Two independent slots**: moving the index of one keeps the liveness, the block and the index of the other, and
the moves commute. -/
structure Indep (S T : IdxShift O Blk B) : Prop where
  live_set : ∀ o r, S.live (T.set o r) = S.live o
  live_set' : ∀ o r, T.live (S.set o r) = T.live o
  blk_set : ∀ o r, S.blk (T.set o r) = S.blk o
  idx_set : ∀ o r, S.idx (T.set o r) = S.idx o
  blk_set' : ∀ o r, T.blk (S.set o r) = T.blk o
  idx_set' : ∀ o r, T.idx (S.set o r) = T.idx o
  comm : ∀ o r r', S.set (T.set o r') r = T.set (S.set o r) r'

omit [DecidableEq I] in
/-- The matrix unit of a slot before a matrix: the entry at the coordinate moved back. -/
theorem op_mul_apply [Fintype O] (S : IdxShift O Blk B) (i : Blk) (r s : Fin B) (K : Matrix O I ℂ) (o' : O)
    (x : I) : (S.op i r s * K) o' x =
      if S.live o' = true ∧ S.blk o' = i ∧ S.idx o' = r then K (S.set o' s) x else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : S.live o' = true ∧ S.blk o' = i ∧ S.idx o' = r
  · rw [ite_eq_left h, Finset.sum_eq_single (S.set o' s)]
    · have e : o' = S.set (S.set o' s) r := by rw [S.set_set, ← h.2.2, S.set_idx]
      have hl : S.live (S.set o' s) = true := by rw [S.live_set]; exact h.1
      simp only [op, of_apply, hl, S.blk_set, h.2.1, S.idx_set o' s h.1, ← e, and_self, ↓reduceIte, one_mul]
    · intro o _ ho
      simp only [op, of_apply]
      rw [ite_eq_right, zero_mul]
      rintro ⟨-, -, hs, rfl⟩
      exact ho (by rw [S.set_set, ← hs, S.set_idx])
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun o _ => ?_
    simp only [op, of_apply]
    rw [ite_eq_right, zero_mul]
    rintro ⟨hl, hb, -, rfl⟩
    exact h ⟨by rw [S.live_set]; exact hl, by rw [S.blk_set, hb], S.idx_set o r hl⟩

omit [DecidableEq O] in
/-- The matrix unit of a slot after a matrix: the entry at the coordinate moved forward. -/
theorem mul_op_apply [Fintype I] (S : IdxShift I Blk B) (i : Blk) (r s : Fin B) (K : Matrix O I ℂ) (o : O)
    (x' : I) : (K * S.op i r s) o x' =
      if S.live x' = true ∧ S.blk x' = i ∧ S.idx x' = s then K o (S.set x' r) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : S.live x' = true ∧ S.blk x' = i ∧ S.idx x' = s
  · rw [ite_eq_left h, Finset.sum_eq_single (S.set x' r)]
    · simp only [op, of_apply, h.1, h.2.1, h.2.2, and_self, ↓reduceIte, mul_one]
    · intro x _ hx
      simp only [op, of_apply]
      rw [ite_eq_right, mul_zero]
      rintro ⟨-, -, -, rfl⟩
      exact hx rfl
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [op, of_apply]
    rw [ite_eq_right, mul_zero]
    rintro ⟨hl, hb, hs, -⟩
    exact h ⟨hl, hb, hs⟩

end IdxShift

section Relations

variable {O I Blk : Type} {B : ℕ} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] [DecidableEq Blk]

/-- **The units of a slot of the rows and of a slot of the columns commute with a matrix.** -/
def OpCommute (SO : IdxShift O Blk B) (SI : IdxShift I Blk B) (K : Matrix O I ℂ) : Prop :=
  ∀ i r s, SO.op i r s * K = K * SI.op i r s

/-- **The units of two slots of the rows act alike on a matrix**, the first reversed (a balanced product). -/
def OpBalancedOut (S T : IdxShift O Blk B) (K : Matrix O I ℂ) : Prop :=
  ∀ i r s, S.op i s r * K = T.op i r s * K

/-- **The units of two slots of the columns act alike after a matrix**, the second reversed (a pairing). -/
def OpPairedIn (S T : IdxShift I Blk B) (K : Matrix O I ℂ) : Prop :=
  ∀ i r s, K * S.op i r s = K * T.op i s r

variable {SO : IdxShift O Blk B} {SI : IdxShift I Blk B} {K : Matrix O I ℂ}

/-- **A nonzero entry of a matrix commuting with the units at a live coordinate of the rows has equal blocks and
indices in the two slots.** -/
theorem OpCommute.support (h : OpCommute SO SI K) {o : O} {x : I} (hne : K o x ≠ 0) (hl : SO.live o = true) :
    SO.blk o = SI.blk x ∧ SO.idx o = SI.idx x := by
  have e := congrFun (congrFun (h (SO.blk o) (SO.idx o) (SO.idx o)) o) x
  rw [IdxShift.op_mul_apply, IdxShift.mul_op_apply, ite_eq_left ⟨hl, rfl, rfl⟩, SO.set_idx] at e
  by_contra hc
  rw [ite_eq_right (fun h' => hc ⟨h'.2.1.symm, h'.2.2.symm⟩)] at e
  exact hne e

/-- **A nonzero entry of a matrix commuting with the units at a live coordinate of the rows has a live coordinate of
the columns.** -/
theorem OpCommute.live (h : OpCommute SO SI K) {o : O} {x : I} (hne : K o x ≠ 0) (hl : SO.live o = true) :
    SI.live x = true := by
  have e := congrFun (congrFun (h (SO.blk o) (SO.idx o) (SO.idx o)) o) x
  rw [IdxShift.op_mul_apply, IdxShift.mul_op_apply, ite_eq_left ⟨hl, rfl, rfl⟩, SO.set_idx] at e
  by_contra hc
  rw [ite_eq_right (fun h' => hc h'.1)] at e
  exact hne e

/-- **Moving the indices of the two slots of a matrix commuting with the units to one value keeps an entry with equal
blocks and indices at live coordinates.** -/
theorem OpCommute.shift (h : OpCommute SO SI K) {o : O} {x : I} (hb : SO.blk o = SI.blk x)
    (hx : SO.idx o = SI.idx x) (r : Fin B) (hlo : SO.live o = true) (hlx : SI.live x = true) :
    K (SO.set o r) (SI.set x r) = K o x := by
  have e := congrFun (congrFun (h (SO.blk o) r (SO.idx o)) (SO.set o r)) x
  rw [IdxShift.op_mul_apply, IdxShift.mul_op_apply,
    ite_eq_left ⟨(SO.live_set o r).trans hlo, SO.blk_set o r, SO.idx_set o r hlo⟩,
    ite_eq_left ⟨hlx, hb.symm, hx.symm⟩, SO.set_set, SO.set_idx] at e
  exact e.symm

variable {S T : IdxShift O Blk B}

omit [Fintype I] [DecidableEq I] in
/-- **A nonzero entry of a balanced product at a coordinate live in its first slot of the rows has equal blocks and
indices in its two slots of the rows.** -/
theorem OpBalancedOut.support (h : OpBalancedOut S T K) {o : O} {x : I} (hne : K o x ≠ 0) (hl : S.live o = true) :
    S.blk o = T.blk o ∧ S.idx o = T.idx o := by
  have e := congrFun (congrFun (h (S.blk o) (S.idx o) (S.idx o)) o) x
  rw [IdxShift.op_mul_apply, IdxShift.op_mul_apply, ite_eq_left ⟨hl, rfl, rfl⟩, S.set_idx] at e
  by_contra hc
  rw [ite_eq_right (fun h' => hc ⟨h'.2.1.symm, h'.2.2.symm⟩)] at e
  exact hne e

omit [Fintype I] [DecidableEq I] in
/-- **Moving both indices of the two slots of the rows of a balanced product to one value keeps an entry with equal
blocks and indices.** -/
theorem OpBalancedOut.shift (h : OpBalancedOut S T K) (hST : IdxShift.Indep S T) {o : O} {x : I}
    (hb : S.blk o = T.blk o) (hx : S.idx o = T.idx o) (r : Fin B) (hlS : S.live o = true) (hlT : T.live o = true) :
    K (S.set (T.set o r) r) x = K o x := by
  have e := congrFun (congrFun (h (S.blk o) r (S.idx o)) (S.set (T.set o r) (S.idx o))) x
  have hl' : S.live (T.set o r) = true := (hST.live_set o r).trans hlS
  have h0 : S.live (S.set (T.set o r) (S.idx o)) = true := (S.live_set _ _).trans hl'
  have h1 : S.blk (S.set (T.set o r) (S.idx o)) = S.blk o := by rw [S.blk_set, hST.blk_set]
  have h2 : S.idx (S.set (T.set o r) (S.idx o)) = S.idx o := S.idx_set _ _ hl'
  have h0' : T.live (S.set (T.set o r) (S.idx o)) = true := by rw [hST.live_set', T.live_set]; exact hlT
  have h3 : T.blk (S.set (T.set o r) (S.idx o)) = S.blk o := by rw [hST.blk_set', T.blk_set, hb]
  have h4 : T.idx (S.set (T.set o r) (S.idx o)) = r := by rw [hST.idx_set', T.idx_set _ _ hlT]
  rw [IdxShift.op_mul_apply, IdxShift.op_mul_apply, ite_eq_left ⟨h0, h1, h2⟩, ite_eq_left ⟨h0', h3, h4⟩, S.set_set,
    ← hST.comm, T.set_set, hx, T.set_idx, ← hx, S.set_idx] at e
  exact e

variable {S' T' : IdxShift I Blk B}

omit [Fintype O] [DecidableEq O] in
/-- **A nonzero entry of a pairing at a coordinate live in its first slot of the columns has equal blocks and indices
in its two slots of the columns.** -/
theorem OpPairedIn.support (h : OpPairedIn S' T' K) {o : O} {x : I} (hne : K o x ≠ 0) (hl : S'.live x = true) :
    S'.blk x = T'.blk x ∧ S'.idx x = T'.idx x := by
  have e := congrFun (congrFun (h (S'.blk x) (S'.idx x) (S'.idx x)) o) x
  rw [IdxShift.mul_op_apply, IdxShift.mul_op_apply, ite_eq_left ⟨hl, rfl, rfl⟩, S'.set_idx] at e
  by_contra hc
  rw [ite_eq_right (fun h' => hc ⟨h'.2.1.symm, h'.2.2.symm⟩)] at e
  exact hne e

omit [Fintype O] [DecidableEq O] in
/-- **Moving both indices of the two slots of the columns of a pairing to one value keeps an entry with equal blocks
and indices.** -/
theorem OpPairedIn.shift (h : OpPairedIn S' T' K) (hST : IdxShift.Indep S' T') {o : O} {x : I}
    (hb : S'.blk x = T'.blk x) (hx : S'.idx x = T'.idx x) (r : Fin B) (hlS : S'.live x = true)
    (hlT : T'.live x = true) : K o (S'.set (T'.set x r) r) = K o x := by
  have e := congrFun (congrFun (h (S'.blk x) r (S'.idx x)) o) (S'.set (T'.set x r) (S'.idx x))
  have hl' : S'.live (T'.set x r) = true := (hST.live_set x r).trans hlS
  have h0 : S'.live (S'.set (T'.set x r) (S'.idx x)) = true := (S'.live_set _ _).trans hl'
  have h1 : S'.blk (S'.set (T'.set x r) (S'.idx x)) = S'.blk x := by rw [S'.blk_set, hST.blk_set]
  have h2 : S'.idx (S'.set (T'.set x r) (S'.idx x)) = S'.idx x := S'.idx_set _ _ hl'
  have h0' : T'.live (S'.set (T'.set x r) (S'.idx x)) = true := by rw [hST.live_set', T'.live_set]; exact hlT
  have h3 : T'.blk (S'.set (T'.set x r) (S'.idx x)) = S'.blk x := by rw [hST.blk_set', T'.blk_set, hb]
  have h4 : T'.idx (S'.set (T'.set x r) (S'.idx x)) = r := by rw [hST.idx_set', T'.idx_set _ _ hlT]
  rw [IdxShift.mul_op_apply, IdxShift.mul_op_apply, ite_eq_left ⟨h0, h1, h2⟩, ite_eq_left ⟨h0', h3, h4⟩, S'.set_set,
    ← hST.comm, T'.set_set, hx, T'.set_idx, ← hx, S'.set_idx] at e
  exact e

/-- **Projectors commuting with the units keep the commutation**: a matrix commuting with the units of two slots,
between projectors commuting with them, still commutes with them. -/
theorem OpCommute.sandwich (h : OpCommute SO SI K) (PO : Matrix O O ℂ) (PI : Matrix I I ℂ)
    (hPO : ∀ i r s, SO.op i r s * PO = PO * SO.op i r s) (hPI : ∀ i r s, SI.op i r s * PI = PI * SI.op i r s) :
    OpCommute SO SI (PO * K * PI) := fun i r s => by
  calc SO.op i r s * (PO * K * PI) = SO.op i r s * PO * K * PI := by simp only [Matrix.mul_assoc]
    _ = PO * (SO.op i r s * K) * PI := by rw [hPO]; simp only [Matrix.mul_assoc]
    _ = PO * (K * SI.op i r s) * PI := by rw [h]
    _ = PO * K * (SI.op i r s * PI) := by simp only [Matrix.mul_assoc]
    _ = PO * K * PI * SI.op i r s := by rw [hPI]; simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
/-- **Projectors commuting with the units keep the balanced product.** -/
theorem OpBalancedOut.sandwich (h : OpBalancedOut S T K) (PO : Matrix O O ℂ) (PI : Matrix I I ℂ)
    (hS : ∀ i r s, S.op i r s * PO = PO * S.op i r s) (hT : ∀ i r s, T.op i r s * PO = PO * T.op i r s) :
    OpBalancedOut S T (PO * K * PI) := fun i r s => by
  calc S.op i s r * (PO * K * PI) = S.op i s r * PO * K * PI := by simp only [Matrix.mul_assoc]
    _ = PO * (S.op i s r * K) * PI := by rw [hS]; simp only [Matrix.mul_assoc]
    _ = PO * (T.op i r s * K) * PI := by rw [h]
    _ = PO * T.op i r s * K * PI := by simp only [Matrix.mul_assoc]
    _ = T.op i r s * (PO * K * PI) := by rw [← hT]; simp only [Matrix.mul_assoc]

omit [DecidableEq O] in
/-- **Projectors commuting with the units keep the pairing.** -/
theorem OpPairedIn.sandwich (h : OpPairedIn S' T' K) (PO : Matrix O O ℂ) (PI : Matrix I I ℂ)
    (hS : ∀ i r s, PI * S'.op i r s = S'.op i r s * PI) (hT : ∀ i r s, PI * T'.op i r s = T'.op i r s * PI) :
    OpPairedIn S' T' (PO * K * PI) := fun i r s => by
  calc PO * K * PI * S'.op i r s = PO * K * (PI * S'.op i r s) := by simp only [Matrix.mul_assoc]
    _ = PO * (K * S'.op i r s) * PI := by rw [hS]; simp only [Matrix.mul_assoc]
    _ = PO * (K * T'.op i s r) * PI := by rw [h]
    _ = PO * K * (T'.op i s r * PI) := by simp only [Matrix.mul_assoc]
    _ = PO * K * PI * T'.op i s r := by rw [← hT]; simp only [Matrix.mul_assoc]

end Relations

end SymPlGH.Evaluation.Ordinary.TypedRecord
