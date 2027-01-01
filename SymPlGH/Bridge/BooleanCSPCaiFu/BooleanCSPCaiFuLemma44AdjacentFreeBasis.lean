module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma43AffineChartMerge
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# An adjacent pair in a coordinate basis

The coordinate linear forms of an affine support span the dual of its
free-parameter space. If every physical port is nonconstant and the
support has dimension at least two, two neighboring coordinate forms
are independent. They extend inside the finite coordinate family to
a basis, so both ports may be chosen as free variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open Submodule

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- When nonzero coordinate forms span a space of dimension at least
two, a consecutive physical pair has distinct forms. -/
theorem caiFuLemma44_exists_adjacent_distinct
    {n : ℕ} (coord : Fin (n + 1) → W)
    (hnonzero : ∀ i, coord i ≠ 0)
    (hspan : span (ZMod 2) (Set.range coord) = ⊤)
    (hdim : 2 ≤ Module.finrank (ZMod 2) W) :
    ∃ i : Fin n, coord (Fin.castSucc i) ≠ coord i.succ := by
  classical
  by_contra absent
  have sameAdjacent : ∀ i : Fin n, coord (Fin.castSucc i) = coord i.succ := by
    intro i
    exact of_not_not (not_exists.mp absent i)
  have sameAll : ∀ i : Fin (n + 1), coord i = coord 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      calc
        coord i.succ = coord (Fin.castSucc i) := (sameAdjacent i).symm
        _ = coord 0 := ih
  have subset : Set.range coord ⊆ ({coord 0} : Set W) := by
    rintro x ⟨i, rfl⟩
    simp [sameAll i]
  have top_le : (⊤ : Submodule (ZMod 2) W) ≤
      span (ZMod 2) ({coord 0} : Set W) := by
    rw [← hspan]
    exact span_mono subset
  have rank_le : Module.finrank (ZMod 2) W ≤ 1 := by
    have mono := Submodule.finrank_mono top_le
    rw [finrank_top, finrank_span_singleton (hnonzero 0)] at mono
    exact mono
  omega

/-- The varying part of one physical port of an affine parametrization
is a linear form on the free-parameter space. -/
noncomputable def caiFuLemma44CoordinateForm {n k : ℕ}
    (linear : (Fin k → ZMod 2) →ₗ[ZMod 2]
      (Fin (n + 1) → ZMod 2))
    (port : Fin (n + 1)) :
    Module.Dual (ZMod 2) (Fin k → ZMod 2) :=
  linear.dualMap ((Pi.basisFun (ZMod 2) (Fin (n + 1))).dualBasis port)

/-- The coordinate form of a linear map at a port is the port coordinate of its value. -/
@[simp] theorem caiFuLemma44CoordinateForm_apply {n k : ℕ}
    (linear : (Fin k → ZMod 2) →ₗ[ZMod 2]
      (Fin (n + 1) → ZMod 2))
    (port : Fin (n + 1)) (free : Fin k → ZMod 2) :
    caiFuLemma44CoordinateForm linear port free = linear free port := by
  simp [caiFuLemma44CoordinateForm, Pi.basisFun_repr]

/-- A concrete dimension-`k` affine parametrization of a Boolean
support. Every parameter word is supported, and injectivity makes
the dimension exact. -/
structure CaiFuLemma44AffineSupportChart
    {K : Type} [Field K] (n k : ℕ)
    (f : (Fin (n + 1) → ZMod 2) → K) where
  offset : Fin (n + 1) → ZMod 2
  linear : (Fin k → ZMod 2) →ₗ[ZMod 2]
    (Fin (n + 1) → ZMod 2)
  injective : Function.Injective linear
  support : ∀ x, f x ≠ 0 ↔ ∃ free, offset + linear free = x

end SymPlGH.Bridge
