module

public import SymPlGH.Source.CanonicalRotation
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.DSimpPercent

/-!
# Make a shape from ordered rows that cover its flags

The slot-to-flag equivalence gives each numbered flag its unique
attachment. Ordered rows determine the arities and the canonical
rotation, with empty sites retained as empty internal rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Source

variable {flags vertices : ℕ}
variable (inner : Fin vertices → List (Fin flags)) (outer : List (Fin flags))

/-- The slots of the ordered rows: a position in a vertex row or in the outer row. -/
abbrev OrderedRowSlot :=
  (Σ v : Fin vertices, Fin (inner v).length) ⊕ Fin outer.length

/-- The flag named by either an internal port or a boundary slot. -/
def orderedRowFlag : OrderedRowSlot inner outer → Fin flags
  | .inl ⟨v,p⟩ => (inner v).get p
  | .inr b => outer.get b

variable (coverage : Function.Bijective (orderedRowFlag inner outer))

def ShapeOrderedFlagRows.rowsEquiv : OrderedRowSlot inner outer ≃ Fin flags :=
  Equiv.ofBijective (orderedRowFlag inner outer) coverage
open ShapeOrderedFlagRows

def ShapeOrderedFlagRows.owner : OrderedRowSlot inner outer → Fin vertices ⊕ Fin outer.length
  | .inl ⟨v,_⟩ => .inl v
  | .inr b => .inr b

variable (pair : Equiv.Perm (Fin flags))

/-- Numbered shape with the given literal rows and no free wires. -/
@[reducible]
def ofOrderedRows : ShapeCode where
  flag_count := flags
  vertexCount := vertices
  boundaryCount := outer.length
  attach n := owner inner outer ((rowsEquiv inner outer coverage).symm n)
  pairing := pair
  arity v := (inner v).length
  portFlag v p := (inner v).get p
  boundaryFlag b := outer.get b
  circles := 0

private theorem attach_ofRowSlot (s : OrderedRowSlot inner outer) :
    (ofOrderedRows inner outer coverage pair).attach (orderedRowFlag inner outer s) = owner inner outer s :=
  congrArg (owner inner outer) ((rowsEquiv inner outer coverage).symm_apply_apply s)

/-- Literal row coverage and an actual fixed-point-free pairing
give the full dependent shape invariant. -/
theorem ofOrderedRows_wellFormed (involutive : Function.Involutive pair) (free : ∀ f, pair f ≠ f) :
    (ofOrderedRows inner outer coverage pair).WellFormed where
  pairing_involutive := involutive
  pairing_fixedPointFree := free
  attach_portFlag v p := attach_ofRowSlot inner outer coverage pair (.inl ⟨v,p⟩)
  portFlag_injective v p q equal := by
    have slots : (Sum.inl ⟨v,p⟩ : OrderedRowSlot inner outer) = .inl ⟨v,q⟩ := coverage.1 equal
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj slots)).2
  portFlag_complete v f belongs := by
    obtain ⟨s,rfl⟩ := coverage.2 f
    have located := (attach_ofRowSlot inner outer coverage pair s).symm.trans belongs
    rcases s with ⟨w,u⟩ | b
    · have equal : w = v := Sum.inl.inj located
      subst w
      exact ⟨u,rfl⟩
    · exact (Sum.inr_ne_inl located).elim
  attach_boundaryFlag b := attach_ofRowSlot inner outer coverage pair (.inr b)
  boundaryFlag_complete b f belongs := by
    obtain ⟨s,rfl⟩ := coverage.2 f
    have located := (attach_ofRowSlot inner outer coverage pair s).symm.trans belongs
    rcases s with ⟨v,p⟩ | boundary
    · exact (Sum.inl_ne_inr located).elim
    · have equal : boundary = b := Sum.inr.inj located
      subst boundary
      rfl

private theorem rotationValue {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    split
    · rename_i last
      simp [last]
    · rename_i notLast
      symm
      apply Nat.mod_eq_of_lt
      have bound := i.isLt
      have different : i.val ≠ n := fun same => notLast (Fin.ext same)
      omega

private theorem rowSuccessor {A : Type} [DecidableEq A] (row : List A)
    (distinct : row.Nodup) (i : Fin row.length) :
    row.formPerm (row.get i) = row.get (finRotate row.length i) := by
  have step := List.formPerm_apply_getElem row distinct i.val i.isLt
  refine step.trans ?_
  exact congrArg row.get (Fin.ext (rotationValue i).symm)

/-- A geometric inverse successor matching every ordered row
forces the shape's canonical rotation to be exactly that map. -/
theorem ofOrderedRows_canonicalRotation
    (well : (ofOrderedRows inner outer coverage pair).WellFormed)
    (rotate : Equiv.Perm (Fin flags))
    (inside : ∀ v (i : Fin (inner v).length), rotate.symm ((inner v).get i) = (inner v).formPerm ((inner v).get i))
    (outside : ∀ i : Fin outer.length, rotate.symm (outer.get i) = outer.formPerm (outer.get i)) :
    canonicalRotation (ofOrderedRows inner outer coverage pair) well = rotate := by
  let code := ofOrderedRows inner outer coverage pair
  have distinctInner (v : Fin vertices) : (inner v).Nodup := by
    rw [← List.ofFn_get (inner v),List.nodup_ofFn]
    exact well.portFlag_injective v
  have distinctOuter : outer.Nodup := by
    rw [← List.ofFn_get outer,List.nodup_ofFn]
    intro i j equal
    have slots : (Sum.inr i : OrderedRowSlot inner outer) = .inr j := coverage.1 equal
    exact Sum.inr.inj slots
  apply Equiv.ext
  intro f
  obtain ⟨s,rfl⟩ := coverage.2 f
  rcases s with ⟨v,i⟩ | i
  · change canonicalRotation code well (code.portFlag v i) = rotate (code.portFlag v i)
    rw [canonicalRotation_port]
    apply rotate.symm.injective
    rw [Equiv.symm_apply_apply]
    let prev := (finRotate (inner v).length).symm i
    change rotate.symm ((inner v).get prev) = (inner v).get i
    rw [inside, rowSuccessor _ (distinctInner v),Equiv.apply_symm_apply]
  · change canonicalRotation code well (code.boundaryFlag i) = rotate (code.boundaryFlag i)
    rw [canonicalRotation_boundary]
    apply rotate.symm.injective
    rw [Equiv.symm_apply_apply]
    let prev := (finRotate outer.length).symm i
    change rotate.symm (outer.get prev) = outer.get i
    rw [outside,rowSuccessor _ distinctOuter,Equiv.apply_symm_apply]

end SymPlGH.Diagram.ShapeCode
