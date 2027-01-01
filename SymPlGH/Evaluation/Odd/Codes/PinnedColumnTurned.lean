module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# A pinned column read through a scaled action is the scaled combination of the turned action (Lemma 15.17)

See Lemma 15.17.

`Codes.pinnedColumn_eq_turned`: let `SR` (the left action of the host on the letter, at the pins) be `c` times `HT`
(the turned action) on the columns split into host and letter, and let the combination `Σ_v emb(v) A_v` of the
coordinate actions be `a` times the same combination of the pin slices of `HT`, with `emb(v) = r(kp v)`. Then the
pinned column `P_s (ζ ⊗ 1)` (`P_s` the reading of `SR` at the pin `s`, renumbered on record words, `ζ` the column
`r`) is `c a⁻¹` times the combination, renumbered on the letter.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

/-- **A pinned column through a scaled action is the scaled turned combination** (Lemma 15.17). -/
theorem pinnedColumn_eq_turned {Pt Wr Wr' Lb Wap Zr Zs Zt Hr Hb Vk Fq Cc Tp : Type} [Fintype Wr] [DecidableEq Wr]
    [Fintype Wap] [Fintype Hr] [Fintype Hb] [Fintype Vk]
    (SR : Matrix (Pt × Lb) (Pt × Zs) ℂ) (HT : Matrix (Pt × Lb) (Pt × Zt) ℂ) (apS : Zs ≃ Hb × Lb) (apT : Zt ≃ Hb × Lb)
    (cS : ℂ) (hSR : ∀ p y' x b, SR (p, y') (p, apS.symm (x, b)) = cS * HT (p, y') (p, apT.symm (x, b)))
    (f2 : Wr ≃ Wr') (f1 : Wr' ≃ Lb) (g2 : Wap ≃ Zr) (g1 : Zr ≃ Zs) (app : Wap ≃ Hr × Wr) (eH : Hr ≃ Hb)
    (hZ : ∀ x, g1 (g2 x) = apS.symm (eH (app x).1, f1 (f2 (app x).2)))
    (Wle : Lb ≃ Fq) (pe : Pt → Tp) (rI : Matrix (Tp × Hb) Cc ℂ) (kp : Vk ≃ Hb) (embR : Matrix (Pt × Vk) Cc ℂ)
    (hemb : ∀ p v c, embR (p, v) c = rI (pe p, kp v) c)
    (A : Pt × Vk → Matrix Fq Fq ℂ) (a : ℂ) (ha : a ≠ 0) (s : Pt) (h : Cc)
    (hA : ∑ v, embR (s, v) h • A (s, v) =
      a • ∑ v, embR (s, v) h • (Matrix.of fun y' y => HT (s, Wle.symm y') (s, apT.symm (kp v, Wle.symm y)))) :
    ((Matrix.of fun z y => SR (s, z) (s, y)).submatrix f1 g1).submatrix f2 g2 *
        Matrix.of (fun x j => (Matrix.of fun z (_ : Unit) => rI (pe s, eH z) h) (app x).1 () *
          if (app x).2 = j then 1 else 0) =
      (cS * a⁻¹) • (∑ v, embR (s, v) h • A (s, v)).submatrix (f2.trans (f1.trans Wle))
        (f2.trans (f1.trans Wle)) := by
  ext i j
  rw [hA]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Equiv.trans_apply, Equiv.symm_apply_apply, hZ, hSR, hemb]
  rw [← Equiv.sum_comp app.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Equiv.sum_comp kp.symm, ← Equiv.sum_comp eH.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [← mul_assoc, inv_mul_cancel_right₀ ha]
  ring

/-- **A reading after two renumbered identities, at an entry**: the second renumbering through an equivalence. -/
theorem mul_reindex_two_apply {I Pt T3 Za Zt Zs : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Za] [DecidableEq Za]
    [Fintype Zt] [DecidableEq Zt] [Fintype T3] [DecidableEq T3] (HT : Matrix I (Pt × Zt) ℂ)
    (r1 : Pt × Za → Pt × T3) (E1 : Pt × Za ≃ Pt × T3) (hr : r1 = E1) (c1 : Pt × Zs → Pt × T3)
    (f : Pt × Za → Pt × Zt) (i : I) (j : Pt × Zs) :
    (HT * (1 : Matrix (Pt × Zt) (Pt × Zt) ℂ).submatrix id f * (1 : Matrix (Pt × T3) (Pt × T3) ℂ).submatrix r1 c1) i j =
      HT i (f (E1.symm (c1 j))) := by
  subst hr
  rw [Matrix.mul_submatrix_one, Matrix.submatrix_apply, id]
  rw [show (id : Pt × Zt → Pt × Zt) = Equiv.refl (Pt × Zt) from rfl, Matrix.mul_submatrix_one, Matrix.submatrix_apply]
  rfl

/-- **A reading through a chain of renumberings, at an entry**: `P₀ = P₁ S₁`, `P₁ = P₂ S₂`, `P₂ = R T`, `R = 1`. -/
theorem read_chain_apply {I Pt T3 Za Zt Zs : Type} [Fintype I] [DecidableEq I] [Fintype Pt] [DecidableEq Pt]
    [Fintype Za] [DecidableEq Za] [Fintype Zt] [DecidableEq Zt] [Fintype T3] [DecidableEq T3]
    (P₀ : Matrix I (Pt × Zs) ℂ) (P₁ : Matrix I (Pt × Za) ℂ) (P₂ : Matrix I (Pt × Zt) ℂ) (R : Matrix I I ℂ)
    (HT : Matrix I (Pt × Zt) ℂ)
    (r1 : Pt × Za → Pt × T3) (E1 : Pt × Za ≃ Pt × T3) (hr : r1 = E1) (c1 : Pt × Zs → Pt × T3)
    (f : Pt × Za → Pt × Zt)
    (m1 : P₀ = P₁ * (1 : Matrix (Pt × T3) (Pt × T3) ℂ).submatrix r1 c1)
    (m2 : P₁ = P₂ * (1 : Matrix (Pt × Zt) (Pt × Zt) ℂ).submatrix id f) (m3 : P₂ = R * HT)
    (m4 : R = 1) (i : I) (j : Pt × Zs) :
    P₀ i j = HT i (f (E1.symm (c1 j))) := by
  subst m4 m3 m2 m1
  rw [Matrix.one_mul]
  exact mul_reindex_two_apply HT r1 E1 hr c1 f i j

end SymPlGH.Evaluation.Odd.Codes
