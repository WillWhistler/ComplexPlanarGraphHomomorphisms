module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.BigOperators.Ring.Finset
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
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
# Grid presentations and absorption of the Hadamard bits

Theorem 22.8, Section 40 and Lemma 25.1.

A presentation of a zero-free rectangular table `A` labels every row by a
core label and a word, and every column likewise, all labels occurring, and
writes
`A x y = λ θ_x θ'_y H(a, b) ∏_j κ_j^{s_j ⊕ u_j}`
with root-of-unity gauges, a root-of-unity complex Hadamard core `H`,
parameters `κ_j ∉ {0, 1, -1}`, and the moment law on both shores: at
every degree one sign character of the words, independent of the core label.
Core labels and word axes are finite types, so that moving axes into the
core needs no renumbering.

A presentation is ordinary when both shores carry the same labels and gauges
and the core is symmetric. It is reduced when no parameter is `±i`.

`GridPresentation.absorb` moves every `±i` axis into the core
(Lemma 25.1). The result is reduced, and ordinary when the input is.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators ComplexConjugate Matrix

section Words

variable {E : Type} [Fintype E]

/-- The word factor `∏_j κ_j^{s_j ⊕ u_j}` of `W(κ_1) ⊗ ⋯ ⊗ W(κ_e)`. -/
def wordFactor (κ : E → ℂ) (s u : E → Bool) : ℂ :=
  ∏ j, if s j = u j then 1 else κ j

/-- The sign character `(-1)^{b · s}` of the words. -/
def wordSign (b s : E → Bool) : ℂ :=
  ∏ j, if b j = true ∧ s j = true then -1 else 1

end Words

section Moments

variable {n : ℕ} {C E : Type}

/-- The moment `∑_{x ∈ (a, s)} θ_x^d` of Theorem 23.3, over the physical
colours with core label `a` and word `s`. -/
noncomputable def labelMoment (core : Fin n → C) (word : Fin n → E → Bool) (θ : Fin n → ℂ)
    (a : C) (s : E → Bool) (d : ℕ) : ℂ := by
  classical
  exact ∑ x, if core x = a ∧ word x = s then θ x ^ d else 0

/-- The moment law of Theorem 24.2 on one shore: at every degree a single
sign character, independent of the core label. Both sides may vanish. -/
def MomentLaw [Fintype E] (core : Fin n → C) (word : Fin n → E → Bool) (θ : Fin n → ℂ) :
    Prop :=
  ∀ d : ℕ, ∃ b : E → Bool, ∀ a s,
    labelMoment core word θ a s d = labelMoment core word θ a (fun _ => false) d * wordSign b s

end Moments

variable {l r : ℕ}

/-- A presentation of a rectangular table: Theorem 22.8 in sorted mode,
the input of Section 40. -/
structure GridPresentation (A : Fin l → Fin r → ℂ) where
  Core : Type
  [coreFintype : Fintype Core]
  [coreDecEq : DecidableEq Core]
  Axis : Type
  [axisFintype : Fintype Axis]
  [axisDecEq : DecidableEq Axis]
  leftCore : Fin l → Core
  leftWord : Fin l → Axis → Bool
  rightCore : Fin r → Core
  rightWord : Fin r → Axis → Bool
  left_onto : ∀ a s, ∃ x, leftCore x = a ∧ leftWord x = s
  right_onto : ∀ b u, ∃ y, rightCore y = b ∧ rightWord y = u
  scale : ℂ
  scale_ne_zero : scale ≠ 0
  leftPhase : Fin l → ℂ
  rightPhase : Fin r → ℂ
  leftPhase_torsion : ∀ x, IsOfFinOrder (leftPhase x)
  rightPhase_torsion : ∀ y, IsOfFinOrder (rightPhase y)
  core : Matrix Core Core ℂ
  core_torsion : ∀ a b, IsOfFinOrder (core a b)
  hadamard : core * coreᴴ = (Fintype.card Core : ℂ) • (1 : Matrix Core Core ℂ)
  axis : Axis → ℂ
  axis_ne_zero : ∀ j, axis j ≠ 0
  axis_ne_one : ∀ j, axis j ≠ 1
  axis_ne_neg_one : ∀ j, axis j ≠ -1
  entry : ∀ x y, A x y = scale * leftPhase x * rightPhase y *
    core (leftCore x) (rightCore y) * wordFactor axis (leftWord x) (rightWord y)
  leftMoment : MomentLaw leftCore leftWord leftPhase
  rightMoment : MomentLaw rightCore rightWord rightPhase

namespace GridPresentation

attribute [instance] coreFintype coreDecEq axisFintype axisDecEq

variable {A : Fin l → Fin r → ℂ} (P : GridPresentation A)

/-- Section 40: a reduced presentation has no parameter equal to `±i`. -/
def Reduced : Prop := ∀ j, P.axis j ≠ Complex.I ∧ P.axis j ≠ -Complex.I

/-- The axes moved into the core by Lemma 25.1. -/
def Moved (j : P.Axis) : Prop := P.axis j = Complex.I ∨ P.axis j = -Complex.I

/-- Whether a point is moved by the presentation is decidable. -/
noncomputable instance movedDecidable : DecidablePred P.Moved := Classical.decPred _

/-- Assemble a word from its kept and moved coordinates. -/
noncomputable def merge (s : {j // ¬ P.Moved j} → Bool) (t : {j // P.Moved j} → Bool) :
    P.Axis → Bool := by
  classical
  exact fun j => if h : P.Moved j then t ⟨j, h⟩ else s ⟨j, h⟩

/-- A word is a merge exactly when its two parts are the given words. -/
theorem eq_merge_iff (w : P.Axis → Bool) (s : {j // ¬ P.Moved j} → Bool)
    (t : {j // P.Moved j} → Bool) :
    w = P.merge s t ↔ (fun j : {j // ¬ P.Moved j} => w j.1) = s ∧
      (fun j : {j // P.Moved j} => w j.1) = t := by
  classical
  constructor
  · rintro rfl
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · simp [merge, j.2]
    · simp [merge, j.2]
  · rintro ⟨rfl, rfl⟩
    funext j
    by_cases h : P.Moved j <;> simp [merge, h]

/-- The factor on the moved axes, a Kronecker product of `W(±i)`. -/
def movedFactor (t t' : {j // P.Moved j} → Bool) : ℂ :=
  ∏ j, if t j = t' j then 1 else P.axis j.1

/-- The word factor splits into moved and unmoved parts. -/
theorem wordFactor_split (s u : P.Axis → Bool) :
    wordFactor P.axis s u =
      P.movedFactor (fun j => s j.1) (fun j => u j.1) *
        wordFactor (fun j : {j // ¬ P.Moved j} => P.axis j.1)
          (fun j => s j.1) (fun j => u j.1) := by
  classical
  unfold wordFactor movedFactor
  exact (Fintype.prod_subtype_mul_prod_subtype P.Moved
    (fun j => if s j = u j then 1 else P.axis j)).symm

/-- The sign of a merge splits into the signs of the parts. -/
theorem wordSign_merge (b : P.Axis → Bool) (s : {j // ¬ P.Moved j} → Bool)
    (t : {j // P.Moved j} → Bool) :
    wordSign b (P.merge s t) =
      wordSign (fun j : {j // ¬ P.Moved j} => b j.1) s *
        wordSign b (P.merge (fun _ => false) t) := by
  classical
  unfold wordSign
  rw [← Fintype.prod_subtype_mul_prod_subtype P.Moved
      (fun j => if b j = true ∧ P.merge s t j = true then (-1 : ℂ) else 1),
    ← Fintype.prod_subtype_mul_prod_subtype P.Moved
      (fun j => if b j = true ∧ P.merge (fun _ => false) t j = true then (-1 : ℂ) else 1)]
  have moved : ∀ j : {j // P.Moved j}, P.merge s t j.1 = t j := fun j => by
    simp [merge, j.2]
  have moved' : ∀ j : {j // P.Moved j}, P.merge (fun _ => false) t j.1 = t j := fun j => by
    simp [merge, j.2]
  have kept : ∀ j : {j // ¬ P.Moved j}, P.merge s t j.1 = s j := fun j => by
    simp [merge, j.2]
  have kept' : ∀ j : {j // ¬ P.Moved j}, P.merge (fun _ => false) t j.1 = false := fun j => by
    simp [merge, j.2]
  simp only [moved, moved', kept, kept', Bool.false_eq_true, and_false, ite_false,
    Finset.prod_const_one, mul_one]
  ring

/-- The rows of `W(±i)` are orthogonal of squared norm two. -/
theorem movedFactor_gram (t t' : {j // P.Moved j} → Bool) :
    ∑ t'', P.movedFactor t t'' * conj (P.movedFactor t' t'') =
      if t = t' then (2 : ℂ) ^ Fintype.card {j // P.Moved j} else 0 := by
  classical
  have expand : ∑ t'', P.movedFactor t t'' * conj (P.movedFactor t' t'') =
      ∏ j : {j // P.Moved j}, ∑ v : Bool,
        (if t j = v then 1 else P.axis j.1) * conj (if t' j = v then 1 else P.axis j.1) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro t'' _
    unfold movedFactor
    rw [map_prod, ← Finset.prod_mul_distrib]
  rw [expand]
  have factor : ∀ j : {j // P.Moved j}, ∑ v : Bool,
      (if t j = v then 1 else P.axis j.1) * conj (if t' j = v then 1 else P.axis j.1) =
        if t j = t' j then 2 else 0 := by
    intro j
    have unit : P.axis j.1 * conj (P.axis j.1) = 1 := by
      rcases j.2 with h | h <;> rw [h] <;> simp
    have real : conj (P.axis j.1) + P.axis j.1 = 0 := by
      rcases j.2 with h | h <;> rw [h] <;> simp
    rw [Fintype.sum_bool]
    have real' : P.axis j.1 + conj (P.axis j.1) = 0 := by rw [add_comm]; exact real
    cases ht : t j <;> cases ht' : t' j <;> simp [unit, real, real'] <;> norm_num
  simp only [factor]
  by_cases same : t = t'
  · subst same
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h same)]
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ t' j := Function.ne_iff.mp same
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The core after absorption: `H ⊗ W(±i) ⊗ ⋯`. -/
def absorbedCore : Matrix (P.Core × ({j // P.Moved j} → Bool))
    (P.Core × ({j // P.Moved j} → Bool)) ℂ :=
  fun a b => P.core a.1 b.1 * P.movedFactor a.2 b.2

/-- The absorbed core is Hadamard. -/
theorem absorbedCore_hadamard :
    P.absorbedCore * P.absorbedCoreᴴ =
      (Fintype.card (P.Core × ({j // P.Moved j} → Bool)) : ℂ) • (1 : Matrix _ _ ℂ) := by
  classical
  ext ⟨a, t⟩ ⟨a', t'⟩
  have core := congrFun (congrFun P.hadamard a) a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at core
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, absorbedCore, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, star_mul']
  have regroup : ∑ b, ∑ t'', P.core a b * P.movedFactor t t'' *
      (star (P.core a' b) * star (P.movedFactor t' t'')) =
      (∑ b, P.core a b * star (P.core a' b)) *
        ∑ t'', P.movedFactor t t'' * conj (P.movedFactor t' t'') := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t'' _
    simp only [Complex.star_def]
    ring
  rw [regroup, core, P.movedFactor_gram]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  by_cases ha : a = a' <;> by_cases ht : t = t' <;> simp [ha, ht]

/-- The phase of a product of moved parameters is a root of unity. -/
theorem movedFactor_torsion (t t' : {j // P.Moved j} → Bool) :
    IsOfFinOrder (P.movedFactor t t') := by
  classical
  unfold movedFactor
  have each : ∀ j : {j // P.Moved j}, IsOfFinOrder
      (if t j = t' j then (1 : ℂ) else P.axis j.1) := by
    intro j
    split_ifs
    · exact IsOfFinOrder.one
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, ?_⟩
      rcases j.2 with h | h <;> rw [h]
      · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
      · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  induction (Finset.univ : Finset {j // P.Moved j}) using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact IsOfFinOrder.one
  | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact (each j).mul ih

/-- Label moments of the absorbed presentation are moments of the merged words. -/
theorem labelMoment_merge {n : ℕ} (core : Fin n → P.Core) (word : Fin n → P.Axis → Bool)
    (θ : Fin n → ℂ) (a : P.Core) (s : {j // ¬ P.Moved j} → Bool) (t : {j // P.Moved j} → Bool)
    (d : ℕ) :
    labelMoment (fun x => (core x, fun j : {j // P.Moved j} => word x j.1))
        (fun x (j : {j // ¬ P.Moved j}) => word x j.1) θ (a, t) s d =
      labelMoment core word θ a (P.merge s t) d := by
  classical
  unfold labelMoment
  apply Finset.sum_congr rfl
  intro x _
  have same : ((core x, fun j : {j // P.Moved j} => word x j.1) = (a, t) ∧
      (fun j : {j // ¬ P.Moved j} => word x j.1) = s) ↔
      (core x = a ∧ word x = P.merge s t) := by
    rw [P.eq_merge_iff, Prod.mk.injEq]
    tauto
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (same.mp h1) h2
  · exact absurd (same.mpr h2) h1
  · rfl

/-- The absorbed presentation satisfies the moment law. -/
theorem momentLaw_absorb {n : ℕ} (core : Fin n → P.Core) (word : Fin n → P.Axis → Bool)
    (θ : Fin n → ℂ) (law : MomentLaw core word θ) :
    MomentLaw (fun x => (core x, fun j : {j // P.Moved j} => word x j.1))
      (fun x (j : {j // ¬ P.Moved j}) => word x j.1) θ := by
  intro d
  obtain ⟨b, hb⟩ := law d
  refine ⟨fun j => b j.1, ?_⟩
  rintro ⟨a, t⟩ s
  rw [P.labelMoment_merge, P.labelMoment_merge, hb a (P.merge s t),
    hb a (P.merge (fun _ => false) t), P.wordSign_merge b s t]
  ring

/-- Lemma 25.1: move every `±i` axis into the core. -/
noncomputable def absorb : GridPresentation A where
  Core := P.Core × ({j // P.Moved j} → Bool)
  Axis := {j // ¬ P.Moved j}
  coreDecEq := inferInstance
  axisDecEq := inferInstance
  leftCore x := (P.leftCore x, fun j => P.leftWord x j.1)
  leftWord x j := P.leftWord x j.1
  rightCore y := (P.rightCore y, fun j => P.rightWord y j.1)
  rightWord y j := P.rightWord y j.1
  left_onto := by
    rintro ⟨a, t⟩ s
    obtain ⟨x, hx, hw⟩ := P.left_onto a (P.merge s t)
    obtain ⟨hs, ht⟩ := (P.eq_merge_iff _ s t).mp hw
    exact ⟨x, by rw [hx, ht], hs⟩
  right_onto := by
    rintro ⟨b, t⟩ u
    obtain ⟨y, hy, hw⟩ := P.right_onto b (P.merge u t)
    obtain ⟨hs, ht⟩ := (P.eq_merge_iff _ u t).mp hw
    exact ⟨y, by rw [hy, ht], hs⟩
  scale := P.scale
  scale_ne_zero := P.scale_ne_zero
  leftPhase := P.leftPhase
  rightPhase := P.rightPhase
  leftPhase_torsion := P.leftPhase_torsion
  rightPhase_torsion := P.rightPhase_torsion
  core := P.absorbedCore
  core_torsion := fun a b =>
    (P.core_torsion a.1 b.1).mul (P.movedFactor_torsion a.2 b.2)
  hadamard := P.absorbedCore_hadamard
  axis j := P.axis j.1
  axis_ne_zero j := P.axis_ne_zero j.1
  axis_ne_one j := P.axis_ne_one j.1
  axis_ne_neg_one j := P.axis_ne_neg_one j.1
  entry := by
    intro x y
    rw [P.entry, P.wordFactor_split]
    simp only [absorbedCore]
    ring
  leftMoment := P.momentLaw_absorb P.leftCore P.leftWord P.leftPhase P.leftMoment
  rightMoment := P.momentLaw_absorb P.rightCore P.rightWord P.rightPhase P.rightMoment

/-- Lemma 25.1: after absorption no parameter is `±i`. -/
theorem absorb_reduced : P.absorb.Reduced := by
  intro j
  have h := j.2
  simp only [Moved, not_or] at h
  exact h

end GridPresentation

/-- A presentation of a square table is ordinary when both shores carry the
same labels and gauges and the core is symmetric (Theorem 24.2). -/
def GridPresentation.IsOrdinary {q : ℕ} {A : Fin q → Fin q → ℂ} (P : GridPresentation A) :
    Prop :=
  P.rightCore = P.leftCore ∧ P.rightWord = P.leftWord ∧ P.rightPhase = P.leftPhase ∧
    P.coreᵀ = P.core

/-- Absorption keeps ordinary presentations ordinary (Lemma 25.1). -/
theorem GridPresentation.absorb_isOrdinary {q : ℕ} {A : Fin q → Fin q → ℂ}
    (P : GridPresentation A) (ordinary : P.IsOrdinary) : P.absorb.IsOrdinary := by
  obtain ⟨hc, hw, hp, hs⟩ := ordinary
  refine ⟨?_, ?_, hp, ?_⟩
  · change (fun y => (P.rightCore y, fun j : {j // P.Moved j} => P.rightWord y j.1)) =
      fun x => (P.leftCore x, fun j : {j // P.Moved j} => P.leftWord x j.1)
    rw [hc, hw]
  · change (fun y (j : {j // ¬ P.Moved j}) => P.rightWord y j.1) =
      fun x (j : {j // ¬ P.Moved j}) => P.leftWord x j.1
    rw [hw]
  · ext a b
    change P.core b.1 a.1 * P.movedFactor b.2 a.2 = P.core a.1 b.1 * P.movedFactor a.2 b.2
    have core := congrFun (congrFun hs a.1) b.1
    simp only [Matrix.transpose_apply] at core
    rw [core]
    congr 1
    unfold GridPresentation.movedFactor
    apply Finset.prod_congr rfl
    intro j _
    simp only [eq_comm]

end SymPlGH.Structure

end
