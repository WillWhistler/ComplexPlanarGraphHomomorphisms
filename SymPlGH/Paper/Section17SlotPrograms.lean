module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 17: slots, moves, the slot form and programs on slots

The definitions of the paragraph "Slots, moves and the slot form" of Section 17.

* `Slot`: a slot, with its dimension and its parity; a row of slots is a list of slots, with the
  coordinates `RowIdx ρ`, the product of the coordinates of its slots.
* `Move ρ ρ'`: a move on a row of slots: a fixed matrix applied to one slot, which may change the slot
  (`mat`); a fixed vector that creates a slot (`vec`); a fixed number (`num`); a cup, which creates two
  neighbouring slots (`cup`); a cap, which closes two neighbouring slots (`cap`); and the exchange of two
  neighbouring slots, with the sign `(-1)^{pp'}` of their parities (`exch`). `Move.eval` is its matrix.
* `Moves ρ ρ'`: a composite of moves, with its matrix `Moves.eval`, its number of moves `Moves.length` and
  the fixed data it uses `Moves.data` (the matrices, vectors and numbers of its moves).
* `SumRow`: a sum of rows of slots, with coordinates `SumRowIdx`, the coordinate space of a wire between two
  face labels being a sum of products of slots.
* `SlotForm B T A`: an array `A` between two sums of rows of slots has slot form with at most `B` moves and
  fixed data from the table `T`: each of its blocks between two summands is a composite of at most `B`
  moves whose fixed data lie in `T`.
* `SlotProgram`: a program on slots, a composite of moves from the empty row to the empty row; its value is
  the single entry of its matrix (`SlotProgram.value`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17Slots

open Matrix
open scoped Kronecker

/-- **A slot**: its dimension and its parity. -/
structure Slot where
  dim : ℕ
  par : Bool
  deriving DecidableEq

/-- **The coordinates of a row of slots**: the product of the coordinates of its slots. -/
def RowIdx : List Slot → Type
  | [] => Unit
  | s :: ρ => Fin s.dim × RowIdx ρ

instance rowIdxFintype : (ρ : List Slot) → Fintype (RowIdx ρ)
  | [] => inferInstanceAs (Fintype Unit)
  | s :: ρ => by
    letI := rowIdxFintype ρ
    exact inferInstanceAs (Fintype (Fin s.dim × RowIdx ρ))

instance rowIdxDecEq : (ρ : List Slot) → DecidableEq (RowIdx ρ)
  | [] => inferInstanceAs (DecidableEq Unit)
  | s :: ρ => by
    letI := rowIdxDecEq ρ
    exact inferInstanceAs (DecidableEq (Fin s.dim × RowIdx ρ))

/-- The coordinates of two rows side by side. -/
def rowAppend : (l r : List Slot) → RowIdx (l ++ r) ≃ RowIdx l × RowIdx r
  | [], r => (Equiv.uniqueProd (RowIdx r) Unit).symm
  | _ :: l, r => (Equiv.prodCongr (Equiv.refl _) (rowAppend l r)).trans (Equiv.prodAssoc _ _ _).symm

variable {K : Type} [CommRing K]

/-- The sign `(-1)^{pp'}` of the exchange of two slots of parities `p`, `p'`. -/
def exchSign (p p' : Bool) : K := if p && p' then -1 else 1

/-- **The moves on a row of slots.** -/
inductive Move (K : Type) : List Slot → List Slot → Type
  /-- A fixed matrix applied to one slot, which may change the slot. -/
  | mat (l r : List Slot) {s s' : Slot} (A : Matrix (Fin s'.dim) (Fin s.dim) K) : Move K (l ++ s :: r) (l ++ s' :: r)
  /-- A fixed vector that creates a slot. -/
  | vec (l r : List Slot) {s : Slot} (v : Fin s.dim → K) : Move K (l ++ r) (l ++ s :: r)
  /-- A fixed number. -/
  | num (ρ : List Slot) (c : K) : Move K ρ ρ
  /-- A cup, which creates two neighbouring slots. -/
  | cup (l r : List Slot) (s : Slot) : Move K (l ++ r) (l ++ s :: s :: r)
  /-- A cap, which closes two neighbouring slots. -/
  | cap (l r : List Slot) (s : Slot) : Move K (l ++ s :: s :: r) (l ++ r)
  /-- The exchange of two neighbouring slots, with the sign of their parities. -/
  | exch (l r : List Slot) (s s' : Slot) : Move K (l ++ s :: s' :: r) (l ++ s' :: s :: r)

/-- A matrix on the middle of a row, beside identities. -/
def onMiddle (l r : List Slot) {μ μ' : List Slot} (M : Matrix (RowIdx μ') (RowIdx μ) K) :
    Matrix (RowIdx l × (RowIdx μ' × RowIdx r)) (RowIdx l × (RowIdx μ × RowIdx r)) K :=
  (1 : Matrix (RowIdx l) (RowIdx l) K) ⊗ₖ (M ⊗ₖ (1 : Matrix (RowIdx r) (RowIdx r) K))

/-- The coordinates of `l ++ μ ++ r` as a product. -/
def rowSplit (l μ r : List Slot) : RowIdx (l ++ μ ++ r) ≃ RowIdx l × (RowIdx μ × RowIdx r) :=
  (rowAppend (l ++ μ) r).trans ((Equiv.prodCongr (rowAppend l μ) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The matrix of one slot, a row of length one. -/
def oneSlot (s : Slot) : RowIdx [s] ≃ Fin s.dim := Equiv.prodUnique (Fin s.dim) Unit

/-- The matrix of a move applied in the middle of a row, transported to the coordinates of the rows. -/
def atMiddle (l r μ μ' : List Slot) (M : Matrix (RowIdx μ') (RowIdx μ) K) :
    Matrix (RowIdx (l ++ μ' ++ r)) (RowIdx (l ++ μ ++ r)) K :=
  (onMiddle l r M).submatrix (rowSplit l μ' r) (rowSplit l μ r)

/-- The cup on two slots `s, s`: `Σ_i e_i ⊗ e_i`. -/
def cupVec (s : Slot) : Matrix (RowIdx [s, s]) (RowIdx []) K :=
  fun p _ => if p.1 = p.2.1 then 1 else 0

/-- The exchange of two slots, with the sign of their parities. -/
def exchMat (s s' : Slot) : Matrix (RowIdx [s', s]) (RowIdx [s, s']) K :=
  fun q p => if q.1 = p.2.1 ∧ q.2.1 = p.1 then exchSign s.par s'.par else 0

/-- The matrix of a fixed matrix on one slot, as a matrix of rows of length one. -/
def moveSlotMat {s s' : Slot} (A : Matrix (Fin s'.dim) (Fin s.dim) K) : Matrix (RowIdx [s']) (RowIdx [s]) K :=
  A.submatrix (oneSlot s') (oneSlot s)

/-- The matrix of a fixed vector creating one slot. -/
def moveSlotVec {s : Slot} (v : Fin s.dim → K) : Matrix (RowIdx [s]) (RowIdx []) K :=
  fun p _ => v (oneSlot s p)

theorem append_cons (l r : List Slot) (s : Slot) : l ++ s :: r = l ++ [s] ++ r := by simp

theorem append_cons₂ (l r : List Slot) (s s' : Slot) : l ++ s :: s' :: r = l ++ [s, s'] ++ r := by simp

theorem append_nil_mid (l r : List Slot) : l ++ r = l ++ [] ++ r := by simp

/-- **The matrix of a move.** -/
def Move.eval : {ρ ρ' : List Slot} → Move K ρ ρ' → Matrix (RowIdx ρ') (RowIdx ρ) K
  | _, _, .mat l r A => (atMiddle l r _ _ (moveSlotMat A)).submatrix
      (Equiv.cast (congrArg RowIdx (append_cons l r _))) (Equiv.cast (congrArg RowIdx (append_cons l r _)))
  | _, _, .vec l r v => (atMiddle l r _ _ (moveSlotVec v)).submatrix
      (Equiv.cast (congrArg RowIdx (append_cons l r _))) (Equiv.cast (congrArg RowIdx (append_nil_mid l r)))
  | _, _, .num _ c => c • 1
  | _, _, .cup l r s => (atMiddle l r _ _ (cupVec s)).submatrix
      (Equiv.cast (congrArg RowIdx (append_cons₂ l r s s))) (Equiv.cast (congrArg RowIdx (append_nil_mid l r)))
  | _, _, .cap l r s => ((atMiddle l r _ _ (cupVec s))ᵀ).submatrix
      (Equiv.cast (congrArg RowIdx (append_nil_mid l r))) (Equiv.cast (congrArg RowIdx (append_cons₂ l r s s)))
  | _, _, .exch l r s s' => (atMiddle l r _ _ (exchMat s s')).submatrix
      (Equiv.cast (congrArg RowIdx (append_cons₂ l r s' s))) (Equiv.cast (congrArg RowIdx (append_cons₂ l r s s')))

/-- **The fixed data of a move**: its matrix, vector or number, as a matrix between rows of slots, or nothing
for a cup, a cap and an exchange. -/
def Move.data : {ρ ρ' : List Slot} → Move K ρ ρ' → Option (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K)
  | _, _, .mat _ _ A => some ⟨_, _, moveSlotMat A⟩
  | _, _, .vec _ _ v => some ⟨_, _, moveSlotVec v⟩
  | _, _, .num _ c => some ⟨[], [], fun _ _ => c⟩
  | _, _, .cup _ _ _ => none
  | _, _, .cap _ _ _ => none
  | _, _, .exch _ _ _ _ => none

/-- **A composite of moves.** -/
inductive Moves (K : Type) : List Slot → List Slot → Type
  | nil (ρ : List Slot) : Moves K ρ ρ
  | cons {ρ ρ' ρ'' : List Slot} (m : Move K ρ ρ') (ms : Moves K ρ' ρ'') : Moves K ρ ρ''

/-- The matrix of a composite of moves, the first move first. -/
def Moves.eval : {ρ ρ' : List Slot} → Moves K ρ ρ' → Matrix (RowIdx ρ') (RowIdx ρ) K
  | _, _, .nil _ => 1
  | _, _, .cons m ms => ms.eval * m.eval

/-- The number of moves of a composite. -/
def Moves.length : {ρ ρ' : List Slot} → Moves K ρ ρ' → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ ms => ms.length + 1

/-- The fixed data used by a composite of moves. -/
def Moves.data : {ρ ρ' : List Slot} → Moves K ρ ρ' → List (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K)
  | _, _, .nil _ => []
  | _, _, .cons m ms => m.data.toList ++ ms.data

/-- **A sum of rows of slots**: the coordinate space of a wire, or a row of wires, between face labels. -/
structure SumRow where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  row : ι → List Slot

attribute [instance] SumRow.fintype SumRow.decEq

/-- The coordinates of a sum of rows of slots. -/
abbrev SumRowIdx (S : SumRow) : Type := Σ k : S.ι, RowIdx (S.row k)

/-- **Slot form**: an array `A`, read on the coordinates of two sums of rows of slots through the
bijections `e`, `e'`, has slot form with at most `B` moves and fixed data from the table `T` when each of its
blocks between two summands is a composite of at most `B` moves whose fixed data lie in `T`. -/
def SlotForm {α β : Type} (B : ℕ) (T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K))
    (S S' : SumRow) (e : α ≃ SumRowIdx S) (e' : β ≃ SumRowIdx S') (A : Matrix β α K) : Prop :=
  ∀ (k : S.ι) (k' : S'.ι), ∃ p : Moves K (S.row k) (S'.row k'),
    p.length ≤ B ∧ (∀ d ∈ p.data, d ∈ T) ∧
      ∀ i i', p.eval i' i = A (e'.symm ⟨k', i'⟩) (e.symm ⟨k, i⟩)

/-- **A program on slots**: a composite of moves from the empty row to the empty row. -/
abbrev SlotProgram (K : Type) : Type := Moves K [] []

/-- The value of a program on slots, the single entry of its matrix. -/
def SlotProgram.value (p : SlotProgram K) : K := p.eval () ()

end SymPlGH.Paper.Section17Slots
