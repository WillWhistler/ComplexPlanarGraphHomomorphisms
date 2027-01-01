module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Pi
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

/-!
# Local operators on finite ordered ports

Placing an operator on selected ports acts as the identity on
the other ports. Placement respects products and successive
embeddings. Operators placed on disjoint ports commute.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {I J L C K : Type*}

def splitPortAssignments (f : I ↪ J) :
    (J → C) ≃ (I → C) × ({j // j ∉ Set.range f} → C) :=
  let ports := ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl {j // j ∉ Set.range f})).trans
    (Equiv.sumCompl (· ∈ Set.range f))
  (Equiv.arrowCongr ports.symm (Equiv.refl C)).trans
    (Equiv.sumArrowEquivProdArrow I _ C)

/-- Operators agree with the identity on the omitted ports exactly
when the displayed equality holds. -/
def EqualOffPorts (f : I ↪ J) (a b : J → C) : Prop :=
  ∀ j ∉ Set.range f, a j = b j

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [CommSemiring K]

/-- Place a local operator on a set of distinct ports. -/
def localizeMatrix (f : I ↪ J) :
    Matrix (I → C) (I → C) K →+* Matrix (J → C) (J → C) K where
  toFun M := Matrix.reindexRingEquiv K (splitPortAssignments (C := C) f).symm (M ⊗ₖ 1)
  map_one' := by rw [one_kronecker_one, map_one]
  map_mul' M N := by rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := by rw [zero_kronecker, map_zero]
  map_add' M N := by rw [add_kronecker, map_add]

/-- A localized operator acts as `M` on the selected ports and as the identity elsewhere. -/
theorem localizeMatrix_apply (f : I ↪ J) (M : Matrix (I → C) (I → C) K) (a b : J → C) :
    localizeMatrix f M a b = if EqualOffPorts f a b then M (a ∘ f) (b ∘ f) else 0 := by
  change M (a ∘ f) (b ∘ f) * (1 : Matrix ({j // j ∉ Set.range f} → C)
    ({j // j ∉ Set.range f} → C) K) (fun j => a j.val) (fun j => b j.val) = _
  rw [Matrix.one_apply]
  have eq : (fun j : {j // j ∉ Set.range f} => a j.val) = (fun j => b j.val) ↔
      EqualOffPorts f a b :=
    ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h j.val j.property⟩
  simp only [eq]
  split <;> simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] in
/-- Two assignments are equal off the ports of `f.trans g` exactly when they are equal off the
    ports of `g` and their restrictions along `g` are equal off the ports of `f`. -/
theorem equalOffPorts_trans_iff (f : I ↪ J) (g : J ↪ L) (a b : L → C) :
    EqualOffPorts (f.trans g) a b ↔
      EqualOffPorts g a b ∧ EqualOffPorts f (a ∘ g) (b ∘ g) := by
  constructor
  · intro h
    constructor
    · intro z hz
      exact h z (fun ⟨i, hi⟩ => hz ⟨f i, hi⟩)
    · intro j hj
      exact h (g j) (fun ⟨i, hi⟩ => hj ⟨i, g.injective hi⟩)
  · rintro ⟨hg, hf⟩ z hz
    by_cases hm : z ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hm
      exact hf j (fun ⟨i, hi⟩ => hz ⟨i, congrArg g hi⟩)
    · exact hg z hm

/-- Successive placements act on the composite port embedding. -/
theorem localizeMatrix_trans [Fintype L] [DecidableEq L] (f : I ↪ J) (g : J ↪ L)
    (M : Matrix (I → C) (I → C) K) :
    localizeMatrix g (localizeMatrix f M) = localizeMatrix (f.trans g) M := by
  ext a b
  rw [localizeMatrix_apply, localizeMatrix_apply, localizeMatrix_apply, equalOffPorts_trans_iff]
  by_cases hg : EqualOffPorts g a b <;> by_cases hf : EqualOffPorts f (a ∘ g) (b ∘ g) <;>
    simp [hg, hf, Function.comp_assoc]

/-- Localizing an adjoint takes the adjoint of the local operator. -/
theorem localizeMatrix_conjTranspose {S : Type*} [CommSemiring S] [StarRing S]
    (f : I ↪ J) (M : Matrix (I → C) (I → C) S) :
    localizeMatrix f Mᴴ = (localizeMatrix f M)ᴴ := by
  ext a b
  rw [Matrix.conjTranspose_apply, localizeMatrix_apply, localizeMatrix_apply, Matrix.conjTranspose_apply]
  have eq : EqualOffPorts f a b ↔ EqualOffPorts f b a :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp only [eq]
  split <;> simp

private theorem localizeMatrix_inl (M : Matrix (I → C) (I → C) K) :
    localizeMatrix (Function.Embedding.inl : I ↪ I ⊕ J) M =
      Matrix.reindexRingEquiv K (Equiv.sumArrowEquivProdArrow I J C).symm (M ⊗ₖ 1) := by
  ext a b
  rw [localizeMatrix_apply]
  change (if EqualOffPorts Function.Embedding.inl a b then M (a ∘ Sum.inl) (b ∘ Sum.inl) else 0) =
    M (a ∘ Sum.inl) (b ∘ Sum.inl) * (1 : Matrix (J → C) (J → C) K) (a ∘ Sum.inr) (b ∘ Sum.inr)
  rw [Matrix.one_apply]
  have eq : EqualOffPorts Function.Embedding.inl a b ↔ a ∘ Sum.inr = b ∘ Sum.inr := by
    constructor
    · intro h
      exact funext fun j => h (.inr j) (by simp)
    · intro h x hx
      cases x with
      | inl i => exact (hx ⟨i, rfl⟩).elim
      | inr j => exact congrFun h j
  simp only [eq]
  split <;> simp

private theorem localizeMatrix_inr (N : Matrix (J → C) (J → C) K) :
    localizeMatrix (Function.Embedding.inr : J ↪ I ⊕ J) N =
      Matrix.reindexRingEquiv K (Equiv.sumArrowEquivProdArrow I J C).symm (1 ⊗ₖ N) := by
  ext a b
  rw [localizeMatrix_apply]
  change (if EqualOffPorts Function.Embedding.inr a b then N (a ∘ Sum.inr) (b ∘ Sum.inr) else 0) =
    (1 : Matrix (I → C) (I → C) K) (a ∘ Sum.inl) (b ∘ Sum.inl) * N (a ∘ Sum.inr) (b ∘ Sum.inr)
  rw [Matrix.one_apply]
  have eq : EqualOffPorts Function.Embedding.inr a b ↔ a ∘ Sum.inl = b ∘ Sum.inl := by
    constructor
    · intro h
      exact funext fun i => h (.inl i) (by simp)
    · intro h x hx
      cases x with
      | inl i => exact congrFun h i
      | inr j => exact (hx ⟨j, rfl⟩).elim
  simp only [eq]
  split <;> simp

private theorem localizeMatrix_commute_sum (M : Matrix (I → C) (I → C) K)
    (N : Matrix (J → C) (J → C) K) :
    Commute (localizeMatrix (Function.Embedding.inl : I ↪ I ⊕ J) M)
      (localizeMatrix (Function.Embedding.inr : J ↪ I ⊕ J) N) := by
  rw [localizeMatrix_inl, localizeMatrix_inr]
  apply Commute.map _ (Matrix.reindexRingEquiv K (Equiv.sumArrowEquivProdArrow I J C).symm)
  change (M ⊗ₖ 1) * (1 ⊗ₖ N) = (1 ⊗ₖ N) * (M ⊗ₖ 1)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]

/-- Local operators on disjoint port sets commute. -/
theorem localizeMatrix_commute [Fintype L] [DecidableEq L] (f : I ↪ L) (g : J ↪ L)
    (disjoint : ∀ i j, f i ≠ g j)
    (M : Matrix (I → C) (I → C) K) (N : Matrix (J → C) (J → C) K) :
    Commute (localizeMatrix f M) (localizeMatrix g N) := by
  let h : I ⊕ J ↪ L :=
    ⟨Sum.elim f g, by
      rintro (a|b) (c|d) eq
      · exact congrArg Sum.inl (f.injective eq)
      · exact (disjoint a d eq).elim
      · exact (disjoint c b eq.symm).elim
      · exact congrArg Sum.inr (g.injective eq)⟩
  have hleft : Function.Embedding.inl.trans h = f := Function.Embedding.ext fun _ => rfl
  have hright : Function.Embedding.inr.trans h = g := Function.Embedding.ext fun _ => rfl
  have hcomm := (localizeMatrix_commute_sum M N).map (localizeMatrix (C := C) (K := K) h).toMonoidHom
  change Commute (localizeMatrix h (localizeMatrix Function.Embedding.inl M))
    (localizeMatrix h (localizeMatrix Function.Embedding.inr N)) at hcomm
  rwa [localizeMatrix_trans, localizeMatrix_trans, hleft, hright] at hcomm

/-- A placed operator acts on the tensor on its selected ports
and leaves the tensor on the complement unchanged. -/
theorem localizeMatrix_mulVec_factor (f : I ↪ J) (M : Matrix (I → C) (I → C) K)
    (u : (I → C) → K) (v : ({j // j ∉ Set.range f} → C) → K) (a : J → C) :
    (localizeMatrix f M *ᵥ (fun b => u (b ∘ f) * v (fun j => b j.val))) a =
      (M *ᵥ u) (a ∘ f) * v (fun j => a j.val) := by
  let split := splitPortAssignments (C := C) f
  calc
    _ = ∑ b : (I → C) × ({j // j ∉ Set.range f} → C),
          (M (a ∘ f) b.1 * (1 : Matrix ({j // j ∉ Set.range f} → C)
            ({j // j ∉ Set.range f} → C) K) (split a).2 b.2) * (u b.1 * v b.2) :=
      Fintype.sum_equiv split _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp [Matrix.one_apply, mul_ite, ite_mul, mul_assoc]
      rfl

/-- The identity factors outside the selected ports do not change
the row sum of the active operator. -/
theorem localizeMatrix_sum_row (f : I ↪ J) (M : Matrix (I → C) (I → C) K) (a : J → C) :
    ∑ b, localizeMatrix f M a b = ∑ b, M (a ∘ f) b := by
  simpa only [Matrix.mulVec, dotProduct, mul_one] using
    localizeMatrix_mulVec_factor f M (fun _ => 1) (fun _ => 1) a

end SymPlGH.CopyPartition
