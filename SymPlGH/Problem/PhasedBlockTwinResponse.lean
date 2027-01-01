module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeMoments
public import Mathlib.GroupTheory.OrderOfElement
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
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Twin responses of the original phased block

The class map remembers the shore. Within each class the primitive
interaction acquires the same finite-order factor at either incidence
of an edge.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

variable {K : Type} [Field K] {l r c d : ℕ}

private theorem finiteOrder_ratio {x y : K} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    IsOfFinOrder (x / y) := by
  obtain ⟨m, hm, xp⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  obtain ⟨n, hn, yp⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  have xpn : x ^ (m * n) = 1 := by rw [pow_mul, xp, one_pow]
  have ypm : y ^ (m * n) = 1 := by rw [Nat.mul_comm m n, pow_mul, yp, one_pow]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m * n, Nat.mul_pos hm hn, by
    rw [div_pow, xpn, ypm, div_one]⟩

/-- The two class maps on the disjoint physical colour domain. -/
def phasedBlockClass (leftClass : Fin l → Fin c) (rightClass : Fin r → Fin d)
    (x : Fin (l + r)) : Fin c ⊕ Fin d :=
  Sum.map leftClass rightClass (finSumFinEquiv.symm x)

/-- The original phased block has a uniform finite-order row and column
ratio whenever two physical colours have the same shore and class. -/
theorem symmetricPhasedBlock_twinResponse
    (leftClass : Fin l → Fin c) (rightClass : Fin r → Fin d)
    (core : Fin c → Fin d → K) (leftPhase : Fin l → K) (rightPhase : Fin r → K)
    (leftOrder : ∀ x, IsOfFinOrder (leftPhase x))
    (rightOrder : ∀ y, IsOfFinOrder (rightPhase y))
    (x y : Fin (l + r))
    (same : phasedBlockClass leftClass rightClass x = phasedBlockClass leftClass rightClass y) :
    let A := symmetricBlock (phasedBlock leftClass rightClass core leftPhase rightPhase)
    ∃ ζ : K, IsOfFinOrder ζ ∧
      (∀ z, A x z = ζ * A y z) ∧ (∀ z, A z x = ζ * A z y) := by
  let B := phasedBlock leftClass rightClass core leftPhase rightPhase
  suffices rows : ∃ ζ : K, IsOfFinOrder ζ ∧
      ∀ z, symmetricBlock B x z = ζ * symmetricBlock B y z by
    obtain ⟨ζ, torsion, row⟩ := rows
    exact ⟨ζ, torsion, row, fun z =>
      (symmetricBlock_symmetric B z x).trans ((row z).trans
        (congrArg (ζ * ·) (symmetricBlock_symmetric B y z)))⟩
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  simp only [phasedBlockClass, Equiv.symm_apply_apply] at same
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have cls : leftClass x = leftClass y := Sum.inl.inj same
      let ζ := leftPhase x / leftPhase y
      have ratio : ζ * leftPhase y = leftPhase x :=
        div_mul_cancel₀ _ (leftOrder y).isUnit.ne_zero
      refine ⟨ζ, finiteOrder_ratio (leftOrder x) (leftOrder y), ?_⟩
      refine Fin.addCases (fun a => ?_) (fun b => ?_)
      · change symmetricBlock B (Fin.castAdd r x) (Fin.castAdd r a) =
          ζ * symmetricBlock B (Fin.castAdd r y) (Fin.castAdd r a)
        simp
      · change symmetricBlock B (Fin.castAdd r x) (Fin.natAdd l b) =
          ζ * symmetricBlock B (Fin.castAdd r y) (Fin.natAdd l b)
        simp only [symmetricBlock_left_right, B, phasedBlock, cls]
        rw [← mul_assoc, ← mul_assoc, ratio]
    | inr y => cases same
  | inr x =>
    cases y with
    | inl y => cases same
    | inr y =>
      have cls : rightClass x = rightClass y := Sum.inr.inj same
      let ζ := rightPhase x / rightPhase y
      have ratio : ζ * rightPhase y = rightPhase x :=
        div_mul_cancel₀ _ (rightOrder y).isUnit.ne_zero
      refine ⟨ζ, finiteOrder_ratio (rightOrder x) (rightOrder y), ?_⟩
      refine Fin.addCases (fun a => ?_) (fun b => ?_)
      · change symmetricBlock B (Fin.natAdd l x) (Fin.castAdd r a) =
          ζ * symmetricBlock B (Fin.natAdd l y) (Fin.castAdd r a)
        simp only [symmetricBlock_right_left, B, phasedBlock, cls]
        rw [mul_left_comm ζ, ratio]
      · change symmetricBlock B (Fin.natAdd l x) (Fin.natAdd l b) =
          ζ * symmetricBlock B (Fin.natAdd l y) (Fin.natAdd l b)
        simp

end SymPlGH.TwoSorted
