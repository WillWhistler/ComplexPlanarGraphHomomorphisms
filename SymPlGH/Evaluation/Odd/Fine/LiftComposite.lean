module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
# The cable of a lift through a juxtaposition, through a presentation (Section 15)

Lemma 15.17 (in the proof, the passage of `X^c` through this object uses its passage through `A` and
then through `T`; the passage through a juxtaposition is the cable of the passages).

Coordinates: `K` the frame with the pairs, `T` the first word, `W` the second word, `X` the lift, `A` the presented
frame, `i : K × T ← A` the presentation, `ι = i ⊗ 1_W` (`presentW`).

* `cableBesideW_present`: the presentation carries the cable through the first word beside `W`;
* `liftCable_present`: **when the cable through the juxtaposition is a map `Pre` fixing the presentation, after the
  passage `Lc` through the second word and the cable through the first word beside `W`, and the presentation carries
  `Lc` to `RG` and the cable through the first word to `EF`, then the cable carries `1 ⊗ ι` to `ι ⊗ 1` followed by
  `RG` after `EF ⊗ 1_W`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {K T W X A : Type} [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- **The presentation beside the second word**, `ι = i ⊗ 1_W`, on the coordinates `K × (T × W)`. -/
def presentW (i : Matrix (K × T) A ℂ) : Matrix (K × (T × W)) (A × W) ℂ :=
  (i ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc K T W).symm id

/-- **The cable through the first word beside the second word**, `C ⊗ 1_W`, on the coordinates of the passage of the
second word. -/
def cableBesideW {P Q : Type} (C : Matrix (P × X) (X × Q) ℂ) : Matrix (P × (X × W)) (X × (Q × W)) ℂ :=
  (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (fun p => ((p.1, p.2.1), p.2.2)) (fun q => ((q.1, q.2.1), q.2.2))

omit [DecidableEq K] [DecidableEq T] [DecidableEq A] in
/-- **The presentation carries the cable through the first word beside `W`.** -/
theorem cableBesideW_present (i : Matrix (K × T) A ℂ) {OldA : Matrix ((K × T) × X) (X × (K × T)) ℂ}
    {EF : Matrix (A × X) (X × A) ℂ}
    (hC : OldA * ((1 : Matrix X X ℂ) ⊗ₖ i) = (i ⊗ₖ (1 : Matrix X X ℂ)) * EF) :
    cableBesideW (W := W) OldA *
        (((1 : Matrix X X ℂ) ⊗ₖ presentW (W := W) i).submatrix
          ((Equiv.refl X).prodCongr (Equiv.prodAssoc K T W)) id) =
      (i ⊗ₖ (1 : Matrix (X × W) (X × W) ℂ)) * cableBesideW (W := W) EF := by
  ext ⟨⟨k, t⟩, x, w⟩ ⟨x', a, w'⟩
  have h := congrFun (congrFun hC ((k, t), x)) (x', a)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
  simp only [cableBesideW, presentW, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply]
  by_cases hw : w = w'
  · subst hw
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at h ⊢
    rw [h]
    simp [Prod.ext_iff]
  · simp [hw]

/-- **The cable of a lift through a juxtaposition, through a presentation** (Section 15): if the cable
`OldU` is `Pre Lc (OldA ⊗ 1_W)`, the presentation carries `Lc` to `RG` and `OldA` to `EF`, and `Pre` fixes the
presentation, then `OldU (1 ⊗ ι) = (ι ⊗ 1) (RG (EF ⊗ 1_W))`. -/
theorem liftCable_present (i : Matrix (K × T) A ℂ) {OldU : Matrix ((K × (T × W)) × X) (X × (K × (T × W))) ℂ}
    {Pre : Matrix ((K × (T × W)) × X) ((K × (T × W)) × X) ℂ}
    {Lc : Matrix ((K × (T × W)) × X) ((K × T) × (X × W)) ℂ}
    {OldA : Matrix ((K × T) × X) (X × (K × T)) ℂ} {RG : Matrix ((A × W) × X) (A × (X × W)) ℂ}
    {EF : Matrix (A × X) (X × A) ℂ}
    (hfac : OldU = Pre * Lc * (cableBesideW (W := W) OldA).submatrix id
      ((Equiv.refl X).prodCongr (Equiv.prodAssoc K T W)).symm)
    (hL : Lc * (i ⊗ₖ (1 : Matrix (X × W) (X × W) ℂ)) = (presentW (W := W) i ⊗ₖ (1 : Matrix X X ℂ)) * RG)
    (hC : OldA * ((1 : Matrix X X ℂ) ⊗ₖ i) = (i ⊗ₖ (1 : Matrix X X ℂ)) * EF)
    (hPre : Pre * (presentW (W := W) i ⊗ₖ (1 : Matrix X X ℂ)) = presentW (W := W) i ⊗ₖ (1 : Matrix X X ℂ)) :
    OldU * ((1 : Matrix X X ℂ) ⊗ₖ presentW (W := W) i) =
      (presentW (W := W) i ⊗ₖ (1 : Matrix X X ℂ)) * (RG * cableBesideW (W := W) EF) := by
  have e : (cableBesideW (W := W) OldA).submatrix id ((Equiv.refl X).prodCongr (Equiv.prodAssoc K T W)).symm *
      ((1 : Matrix X X ℂ) ⊗ₖ presentW (W := W) i) =
      cableBesideW (W := W) OldA * (((1 : Matrix X X ℂ) ⊗ₖ presentW (W := W) i).submatrix
        ((Equiv.refl X).prodCongr (Equiv.prodAssoc K T W)) id) := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact (Fintype.sum_equiv ((Equiv.refl X).prodCongr (Equiv.prodAssoc K T W)) _ _ fun _ => by
      rw [Equiv.symm_apply_apply]).symm
  rw [hfac]
  simp only [Matrix.mul_assoc]
  rw [e, cableBesideW_present i hC, ← Matrix.mul_assoc Lc, hL]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pre, hPre]

end SymPlGH.Evaluation.Odd.Fine
