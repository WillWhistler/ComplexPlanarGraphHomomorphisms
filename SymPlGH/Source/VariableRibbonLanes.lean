module

public import Mathlib.GroupTheory.Perm.Fin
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
public import Mathlib.Algebra.Module.Submodule.EqLocus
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
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar
/-!
# Parallel ribbons with separate widths

The original occurrence names the width at both ends. A rotation
visits each local lane before continuing to the next original dart.
The first lane inherits its old face; the other lanes bound bigons.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

variable {E : Type*}

/-- The darts of parallel ribbons with `extra e + 1` lanes along each edge `e`. -/
abbrev VariableRibbonDart (extra : E → ℕ) := Σ d : E × Bool, Fin (extra d.1 + 1)

/-- The boundary lane of each edge dart. -/
def variableRibbonBoundary (extra : E → ℕ) : E × Bool ↪ VariableRibbonDart extra :=
  ⟨fun d => ⟨d,0⟩,fun _ _ eq => congrArg Sigma.fst eq⟩

def VariableRibbonLanes.lastDart (extra : E → ℕ) (d : E × Bool) : VariableRibbonDart extra := ⟨d,Fin.last _⟩
open VariableRibbonLanes

def ribbonNext (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ)
    (p : VariableRibbonDart extra) : VariableRibbonDart extra :=
  if next : p.2.val < extra p.1.1 then ⟨p.1,⟨p.2.val+1,by omega⟩⟩ else ⟨turn p.1,0⟩

def ribbonPrevious (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ)
    (p : VariableRibbonDart extra) : VariableRibbonDart extra :=
  if previous : 0 < p.2.val then ⟨p.1,⟨p.2.val-1,by omega⟩⟩ else ⟨turn.symm p.1,Fin.last _⟩

/-- The rotation of the ribbon darts induced by the turn. -/
def variableRibbonRotation (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ) :
    Equiv.Perm (VariableRibbonDart extra) where
  toFun := ribbonNext turn extra
  invFun := ribbonPrevious turn extra
  left_inv := by
    rintro ⟨d,i⟩
    unfold ribbonNext
    dsimp only
    by_cases next : i.val < extra d.1
    · rw [dite_eq_left next]
      simp only [ribbonPrevious,Nat.zero_lt_succ,dite_true,Nat.add_sub_cancel]
    · rw [dite_eq_right next]
      have prev : ribbonPrevious turn extra (variableRibbonBoundary extra (turn d)) =
          lastDart extra (turn.symm (turn d)) := rfl
      have top : Fin.last (extra d.1) = i := by
        apply Fin.ext
        rw [Fin.val_last]
        have hi := i.isLt
        omega
      exact prev.trans ((congrArg (lastDart extra) (turn.symm_apply_apply d)).trans
        (congrArg (fun lane : Fin (extra d.1+1) => (⟨d,lane⟩ : VariableRibbonDart extra)) top))
  right_inv := by
    rintro ⟨d,i⟩
    unfold ribbonPrevious
    dsimp only
    by_cases positive : 0 < i.val
    · rw [dite_eq_left positive]
      have below : i.val-1 < extra d.1 := by have hi := i.isLt; omega
      simp only [ribbonNext,below,dite_true]
      apply congrArg (fun lane : Fin (extra d.1+1) => (⟨d,lane⟩ : VariableRibbonDart extra))
      apply Fin.ext
      exact Nat.sub_add_cancel positive
    · rw [dite_eq_right positive]
      have advance : ribbonNext turn extra (lastDart extra (turn.symm d)) =
          variableRibbonBoundary extra (turn (turn.symm d)) :=
        dite_eq_right (Nat.lt_irrefl (extra (turn.symm d).1))
      exact advance.trans ((congrArg (variableRibbonBoundary extra) (turn.apply_symm_apply d)).trans
        (congrArg (fun lane : Fin (extra d.1+1) => (⟨d,lane⟩ : VariableRibbonDart extra))
          (Fin.ext (Nat.eq_zero_of_not_pos positive).symm)))

private theorem variableRibbonRotation_pow_first (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ)
    (d : E × Bool) (k : ℕ) (bound : k ≤ extra d.1) :
    (variableRibbonRotation turn extra ^ k) ⟨d,0⟩ = ⟨d,⟨k,Nat.lt_succ_of_le bound⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have next : k < extra d.1 := Nat.lt_of_succ_le bound
    rw [pow_succ',Equiv.Perm.mul_apply,ih (Nat.le_of_lt next)]
    change ribbonNext turn extra ⟨d,⟨k,Nat.lt_succ_of_le (Nat.le_of_lt next)⟩⟩ = _
    unfold ribbonNext
    exact dite_eq_left next

private theorem variableRibbonRotation_next (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ) (d : E × Bool) :
    (variableRibbonRotation turn extra ^ (extra d.1+1)) ⟨d,0⟩ = ⟨turn d,0⟩ := by
  rw [pow_succ',Equiv.Perm.mul_apply,variableRibbonRotation_pow_first turn extra d _ le_rfl]
  change ribbonNext turn extra ⟨d,Fin.last (extra d.1)⟩ = _
  unfold ribbonNext
  exact dite_eq_right (Nat.lt_irrefl (extra d.1))

/-- Each rotation has exactly the original vertex cycles. -/
theorem variableRibbonRotation_sameCycle [Finite E] (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ)
    (a b : VariableRibbonDart extra) :
    (variableRibbonRotation turn extra).SameCycle a b ↔ turn.SameCycle a.1 b.1 := by
  let R := variableRibbonRotation turn extra
  constructor
  · intro same
    have step (c : VariableRibbonDart extra) : turn.SameCycle c.1 (R c).1 := by
      rcases c with ⟨d,i⟩
      change turn.SameCycle d (ribbonNext turn extra ⟨d,i⟩).1
      unfold ribbonNext
      by_cases next : i.val < extra d.1
      · rw [dite_eq_left next]
      · rw [dite_eq_right next]
        exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    have projects (n : ℕ) : turn.SameCycle a.1 ((R^n) a).1 := by
      induction n with
      | zero => rw [pow_zero]; exact Equiv.Perm.SameCycle.refl _ _
      | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (step _)
    obtain ⟨n,reach⟩ := same.exists_nat_pow_eq
    exact reach ▸ projects n
  · intro same
    have first (p : VariableRibbonDart extra) : R.SameCycle ⟨p.1,0⟩ p := by
      refine ⟨(p.2.val : ℤ),?_⟩
      rw [zpow_natCast]
      exact variableRibbonRotation_pow_first turn extra p.1 _ (Nat.le_of_lt_succ p.2.isLt)
    have lift (n : ℕ) : R.SameCycle ⟨a.1,0⟩ ⟨(turn^n) a.1,0⟩ := by
      induction n with
      | zero => rw [pow_zero]; exact Equiv.Perm.SameCycle.refl _ _
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        apply ih.trans
        exact ⟨(extra ((turn^n) a.1).1 + 1 : ℕ), by
          rw [zpow_natCast]
          exact variableRibbonRotation_next turn extra _⟩
    obtain ⟨n,reach⟩ := same.exists_nat_pow_eq
    exact (first a).symm.trans ((reach ▸ lift n).trans (first b))

/-- The pairing of the ribbon darts: reverse the edge dart and the lane. -/
def variableRibbonPairing (extra : E → ℕ) : Equiv.Perm (VariableRibbonDart extra) where
  toFun p := ⟨(p.1.1,!p.1.2),p.2.rev⟩
  invFun p := ⟨(p.1.1,!p.1.2),p.2.rev⟩
  left_inv := by rintro ⟨⟨e,b⟩,i⟩; cases b <;> simp [Fin.rev_rev]
  right_inv := by rintro ⟨⟨e,b⟩,i⟩; cases b <;> simp [Fin.rev_rev]

/-- The face permutation of the ribbon system. -/
def variableRibbonFace (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ) :
    Equiv.Perm (VariableRibbonDart extra) :=
  (variableRibbonPairing extra).trans (variableRibbonRotation turn extra)

/-- On the outer lane, the ribbon face follows the turn of the reversed dart. -/
theorem variableRibbonFace_boundary (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ) (e : E) (side : Bool) :
    variableRibbonFace turn extra ⟨(e,side),0⟩ = ⟨turn (e,!side),0⟩ := by
  unfold variableRibbonFace
  simp only [Equiv.trans_apply,variableRibbonPairing,Equiv.coe_fn_mk,Fin.rev_zero,variableRibbonRotation,ribbonNext,
    Fin.val_last,Nat.lt_irrefl,dite_false]

/-- On an interior lane, the ribbon face crosses to the opposite side at the mirrored lane. -/
theorem variableRibbonFace_interior (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ) (e : E) (side : Bool)
    (i : Fin (extra e+1)) (interior : 0 < i.val) :
    variableRibbonFace turn extra ⟨(e,side),i⟩ =
      ⟨(e,!side),⟨extra e - i.val + 1,by change _ < extra e + 1; omega⟩⟩ := by
  have rev : i.rev.val = extra e - i.val := by simp [Fin.rev]
  have below : i.rev.val < extra e := by omega
  change variableRibbonRotation turn extra ⟨(e,!side),i.rev⟩ = _
  simp only [variableRibbonRotation,Equiv.coe_fn_mk,ribbonNext,below,dite_true]
  exact congrArg (Sigma.mk (e,!side)) (Fin.ext (by simp only [rev]))

/-- The local route reads the same physical copy at both ends. -/
def variableRibbonOccurrence (extra : E → ℕ) :
    VariableRibbonDart extra ≃ (Σ e : E, Fin (extra e+1)) × Bool where
  toFun p := (⟨p.1.1,if p.1.2 then p.2.rev else p.2⟩,p.1.2)
  invFun p := ⟨(p.1.1,p.2),if p.2 then p.1.2.rev else p.1.2⟩
  left_inv := by rintro ⟨⟨e,b⟩,i⟩; cases b <;> simp
  right_inv := by rintro ⟨⟨e,i⟩,b⟩; cases b <;> simp

/-- Pairing reverses the dart of a ribbon occurrence. -/
theorem variableRibbonOccurrence_pairing (extra : E → ℕ) (d : VariableRibbonDart extra) :
    variableRibbonOccurrence extra (variableRibbonPairing extra d) =
      ((variableRibbonOccurrence extra d).1,!(variableRibbonOccurrence extra d).2) := by
  rcases d with ⟨⟨e,b⟩,i⟩
  cases b <;> simp [variableRibbonOccurrence,variableRibbonPairing]

end SymPlGH.Source.Permutation
