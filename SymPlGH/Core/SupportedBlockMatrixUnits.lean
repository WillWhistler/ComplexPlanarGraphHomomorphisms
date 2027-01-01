module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Pi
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
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Supported matrix units and their commuting product

The diagonal units resolve the specified physical support.
Commuting families jointly act on the ordered pairs of their
matrix indices. The right action is numbered with its indices
reversed when it represents opposite multiplication.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {K X B : Type*} [Field K] [Fintype X] [DecidableEq X] [Fintype B]
variable (I : B → Type*) [∀ b, Fintype (I b)]

/-- Finite literal matrix units on a fixed supported carrier. -/
structure SupportedBlockMatrixUnits (embed : K →+* ℂ) (P : Matrix X X K) where
  matrixUnit : (b : B) → I b → I b → Matrix X X K
  same : ∀ b (i j u v : I b), matrixUnit b i j * matrixUnit b u v =
    if j=u then matrixUnit b i v else 0
  different : ∀ b c, b ≠ c → ∀ (i j : I b) (u v : I c), matrixUnit b i j * matrixUnit c u v = 0
  adjoint : ∀ b (i j : I b), ((matrixUnit b i j).map embed)ᴴ = (matrixUnit b j i).map embed
  resolves : (∑ b, ∑ i, matrixUnit b i i) = P

namespace SupportedBlockMatrixUnits

variable {I} {embed : K →+* ℂ} {P : Matrix X X K}
variable (U : SupportedBlockMatrixUnits I embed P)

local notation "u[" b "," i "," j "]" => U.matrixUnit b i j

omit [DecidableEq X] in
/-- Every unit has the given support on its left. -/
theorem left_support (b : B) (i j : I b) : P * u[b,i,j] = u[b,i,j] := by
  calc
    _ = (∑ c, ∑ k, u[c,k,k]) * u[b,i,j] := congrArg (· * u[b,i,j]) U.resolves.symm
    _ = _ := by
      simp only [Matrix.sum_mul]
      rw [Finset.sum_eq_single b]
      · simp only [U.same,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      · intro c _ off
        simp only [U.different c b off,Finset.sum_const_zero]
      · simp

omit [DecidableEq X] in
include U in
/-- The sum of the diagonal units is an idempotent. -/
theorem support_idempotent : P*P=P := by
  calc
    _ = P * (∑ c, ∑ k, u[c,k,k]) := congrArg (P * ·) U.resolves.symm
    _ = _ := by
      simp only [Matrix.mul_sum,U.left_support]
      exact U.resolves

/-- Extend the coefficients of all literal units at once. -/
def coefficientExtend {L : Type*} [Field L] (map : K →+* L) (read : L →+* ℂ)
    (preserve : read.comp map = embed) :
    SupportedBlockMatrixUnits I read (P.map map) where
  matrixUnit b i j := (u[b,i,j]).map map
  same := by
    intro b i j v w
    rw [← Matrix.map_mul,U.same]
    split
    · rfl
    · exact Matrix.map_zero _ (map_zero _)
  different := by
    intro b c off i j v w
    rw [← Matrix.map_mul,U.different b c off]
    exact Matrix.map_zero _ (map_zero _)
  adjoint := by
    intro b i j
    simp only [Matrix.map_map,← RingHom.coe_comp,preserve]
    exact U.adjoint b i j
  resolves := by
    change (∑ b, ∑ i, map.mapMatrix u[b,i,i]) = map.mapMatrix P
    simpa only [map_sum] using congrArg map.mapMatrix U.resolves

/-- A forward map intertwines every literal unit of a common split. -/
def Intertwines {Y : Type*} [Fintype Y] {Q : Matrix Y Y K}
    (T : SupportedBlockMatrixUnits I embed Q) (A : Matrix Y X K) : Prop :=
  ∀ b i j, A * u[b,i,j] = T.matrixUnit b i j * A

section Joint

variable {C : Type*} [Fintype C] {J : C → Type*} [∀ c, Fintype (J c)]
variable (V : SupportedBlockMatrixUnits J embed P)
variable (commutes : ∀ (b : B) (i j : I b) (c : C) (k l : J c),
  Commute (U.matrixUnit b i j) (V.matrixUnit c k l))

include commutes in
/-- Multiplying the commuting left and right units gives the
matrix-unit action of each ordered pair of simple blocks. -/
def joint : SupportedBlockMatrixUnits (fun b : B × C => I b.1 × J b.2) embed P where
  matrixUnit b i j := u[b.1,i.1,j.1] * V.matrixUnit b.2 i.2 j.2
  same := by
    rintro ⟨b,c⟩ ⟨i,k⟩ ⟨j,l⟩ ⟨v,x⟩ ⟨w,y⟩
    rw [(commutes b v w c k l).symm.mul_mul_mul_comm,U.same,V.same]
    by_cases hi : j=v <;> by_cases hk : l=x <;> simp [hi,hk]
  different := by
    rintro ⟨b,c⟩ ⟨v,w⟩ unequal ⟨i,k⟩ ⟨j,l⟩ ⟨p,q⟩ ⟨s,t⟩
    change (u[b,i,j] * V.matrixUnit c k l) * (u[v,p,s] * V.matrixUnit w q t) = 0
    rw [(commutes v p s c k l).symm.mul_mul_mul_comm]
    by_cases left : b=v
    · subst v
      have right : c ≠ w := fun eq => unequal (congrArg (b, ·) eq)
      rw [V.different c w right,Matrix.mul_zero]
    · rw [U.different b v left,Matrix.zero_mul]
  adjoint := by
    rintro ⟨b,c⟩ ⟨i,k⟩ ⟨j,l⟩
    change ((u[b,i,j] * V.matrixUnit c k l).map embed)ᴴ =
      (u[b,j,i] * V.matrixUnit c l k).map embed
    rw [Matrix.map_mul,Matrix.conjTranspose_mul,U.adjoint,V.adjoint,← Matrix.map_mul,
      (commutes b j i c l k).symm.eq]
  resolves := by
    change (∑ a : B × C, ∑ p : I a.1 × J a.2, u[a.1,p.1,p.1] * V.matrixUnit a.2 p.2 p.2) = P
    calc
      _ = ∑ b, ∑ i, ∑ c, ∑ j, u[b,i,i] * V.matrixUnit c j j := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
      _ = _ := by
        simp only [← Matrix.mul_sum,← Matrix.sum_mul,U.resolves,V.resolves,U.support_idempotent]

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {Q : Matrix Y Y K}
variable (U' : SupportedBlockMatrixUnits I embed Q) (V' : SupportedBlockMatrixUnits J embed Q)
variable (commutes' : ∀ b i j c k l, Commute (U'.matrixUnit b i j) (V'.matrixUnit c k l))

end Joint

end SupportedBlockMatrixUnits

end SymPlGH.CopyPartition
