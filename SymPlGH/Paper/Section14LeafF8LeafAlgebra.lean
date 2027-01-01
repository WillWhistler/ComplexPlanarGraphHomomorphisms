module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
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
# The lists of a leaf through three letters, read on tuples

Tuples `s` pass a word of three letters by blocks along their slots: at a slot `i` the block of a letter from `s` to
`s'` acts on the coordinates of the letter, the blocks of a letter are commuting hermitian matrices, and the passage of
the word from `s` to `q` is the sum over the intermediate tuples of the products of the blocks of the three letters
(`wordW`). On the slots of a set `DS` the blocks follow the laws of the copies `D_{c₁}`, `D_{c₃}` of the readout of
`F₈` (`LeafLaws`): through the first letter a label is kept on `t_false` and displaced by `2` on `t_true`, through the
second it is reflected at the class of the colour `y` on `λ_y`, and through the third it is kept on `e_y`.

For the vector `f = Σ_(y, σ) t_σ ⊗ λ_y ⊗ e_y`:

* `wordW_kill`: the adjoint passage from `s` to `q` kills `t_σ ⊗ λ_y ⊗ e_y` unless on every slot of `DS` the label of
  `q` is `2 cls y + 2σ` minus that of `s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Leaf

open Matrix
open scoped Kronecker BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
  {Y₁ Y₂ Col : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Col] [DecidableEq Col]

/-- The passage of one letter: the product of its blocks along the slots. -/
def letterProd {Y : Type} [Fintype Y] [DecidableEq Y] (B : ι → ι → Fin N → Matrix Y Y ℂ) (s' s : ι) : Matrix Y Y ℂ :=
  (List.ofFn fun i => B s' s i).prod

/-- **The passage of the word of three letters** from `s` to `q`, in the nested coordinates of the word. -/
def wordW (B₁ : ι → ι → Fin N → Matrix Y₁ Y₁ ℂ) (B₂ : ι → ι → Fin N → Matrix Y₂ Y₂ ℂ)
    (B₃ : ι → ι → Fin N → Matrix Col Col ℂ) (q s : ι) :
    Matrix (Y₁ × (Y₂ × (Col × Unit))) (Y₁ × (Y₂ × (Col × Unit))) ℂ :=
  ∑ s₁, letterProd B₁ s₁ s ⊗ₖ (∑ s₂, letterProd B₂ s₂ s₁ ⊗ₖ
    (∑ s₃, letterProd B₃ s₃ s₂ ⊗ₖ (if q = s₃ then (1 : Matrix Unit Unit ℂ) else 0)))

/-- The tensor product of two vectors. -/
def tens {A B : Type} (u : A → ℂ) (w : B → ℂ) : A × B → ℂ := fun p => u p.1 * w p.2

/-- The component `t_σ ⊗ λ_y ⊗ e_y` of the readout. -/
def comp (t : Bool → Y₁ → ℂ) (lam : Col → Y₂ → ℂ) (σ : Bool) (y : Col) : Y₁ × (Y₂ × (Col × Unit)) → ℂ :=
  tens (t σ) (tens (lam y) (tens (Pi.single y (1 : ℂ)) (1 : Unit → ℂ)))

/-- **The laws of the blocks**: hermitian, commuting along the slots, and on the slots of `DS` the laws of the copies.
-/
structure LeafLaws (B₁ : ι → ι → Fin N → Matrix Y₁ Y₁ ℂ) (B₂ : ι → ι → Fin N → Matrix Y₂ Y₂ ℂ)
    (B₃ : ι → ι → Fin N → Matrix Col Col ℂ) (DS : Finset (Fin N)) (lab : ι → Fin N → ZMod 4) (cls : Col → ZMod 4)
    (t : Bool → Y₁ → ℂ) (lam : Col → Y₂ → ℂ) : Prop where
  herm₁ : ∀ s' s i, (B₁ s' s i)ᴴ = B₁ s' s i
  herm₂ : ∀ s' s i, (B₂ s' s i)ᴴ = B₂ s' s i
  herm₃ : ∀ s' s i, (B₃ s' s i)ᴴ = B₃ s' s i
  comm₁ : ∀ s' s, (List.ofFn fun i => B₁ s' s i).Pairwise Commute
  comm₂ : ∀ s' s, (List.ofFn fun i => B₂ s' s i).Pairwise Commute
  comm₃ : ∀ s' s, (List.ofFn fun i => B₃ s' s i).Pairwise Commute
  law₁ : ∀ s' s, ∀ i ∈ DS, ∀ σ, B₁ s' s i *ᵥ t σ = if lab s i = lab s' i + (if σ then 2 else 0) then t σ else 0
  law₂ : ∀ s' s, ∀ i ∈ DS, ∀ y, B₂ s' s i *ᵥ lam y = if lab s i = 2 * cls y - lab s' i then lam y else 0
  law₃ : ∀ s' s, ∀ i ∈ DS, ∀ y, B₃ s' s i *ᵥ Pi.single y 1 = if lab s' i = lab s i then Pi.single y 1 else 0

variable {B₁ : ι → ι → Fin N → Matrix Y₁ Y₁ ℂ} {B₂ : ι → ι → Fin N → Matrix Y₂ Y₂ ℂ}
  {B₃ : ι → ι → Fin N → Matrix Col Col ℂ} {DS : Finset (Fin N)} {lab : ι → Fin N → ZMod 4} {cls : Col → ZMod 4}
  {t : Bool → Y₁ → ℂ} {lam : Col → Y₂ → ℂ}

/-- A product of commuting matrices with a member killing a vector under the adjoint kills it under the adjoint. -/
theorem prod_conjTranspose_mulVec_eq_zero {Y : Type} [Fintype Y] [DecidableEq Y] (l : List (Matrix Y Y ℂ))
    (hc : l.Pairwise Commute) {M : Matrix Y Y ℂ} (hM : M ∈ l) {x : Y → ℂ} (hx : Mᴴ *ᵥ x = 0) :
    (l.prod)ᴴ *ᵥ x = 0 := by
  rw [(List.perm_cons_erase hM).prod_eq' hc, List.prod_cons, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero]

theorem letterProd_kill {Y : Type} [Fintype Y] [DecidableEq Y] (B : ι → ι → Fin N → Matrix Y Y ℂ)
    (herm : ∀ s' s i, (B s' s i)ᴴ = B s' s i) (comm : ∀ s' s, (List.ofFn fun i => B s' s i).Pairwise Commute)
    (s' s : ι) (i : Fin N) {x : Y → ℂ} (hx : B s' s i *ᵥ x = 0) : (letterProd B s' s)ᴴ *ᵥ x = 0 :=
  prod_conjTranspose_mulVec_eq_zero _ (comm s' s) (List.mem_ofFn.mpr ⟨i, rfl⟩) (by rw [herm]; exact hx)

theorem kron_mulVec_vec {A B : Type} [Fintype A] [Fintype B] (M : Matrix A A ℂ) (M' : Matrix B B ℂ) (u : A → ℂ)
    (w : B → ℂ) : (M ⊗ₖ M') *ᵥ tens u w = tens (M *ᵥ u) (M' *ᵥ w) := by
  funext ⟨a, b⟩
  unfold tens
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem zero_tensor_left {A B : Type} (w : B → ℂ) : tens (0 : A → ℂ) w = 0 := by
  funext p; simp [tens]

theorem zero_tensor_right {A B : Type} (u : A → ℂ) : tens u (0 : B → ℂ) = 0 := by
  funext p; simp [tens]

/-- **The key law**: the adjoint passage from `s` to `q` kills the component `t_σ ⊗ λ_y ⊗ e_y` unless on every slot of
`DS` the label of `q` is `2 cls y + 2σ` minus that of `s`. -/
theorem wordW_kill (h : LeafLaws B₁ B₂ B₃ DS lab cls t lam) (q s : ι) (σ : Bool) (y : Col) (i : Fin N) (hi : i ∈ DS)
    (hne : lab q i ≠ (2 * cls y + (if σ then 2 else 0)) - lab s i) :
    (wordW B₁ B₂ B₃ q s)ᴴ *ᵥ comp t lam σ y = 0 := by
  unfold wordW comp
  rw [Matrix.conjTranspose_sum, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun s₁ _ => ?_
  rw [Matrix.conjTranspose_kronecker, kron_mulVec_vec]
  by_cases h1 : lab s i = lab s₁ i + (if σ then 2 else 0)
  · rw [Matrix.conjTranspose_sum, Matrix.sum_mulVec, Finset.sum_eq_zero fun s₂ _ => ?_, zero_tensor_right]
    rw [Matrix.conjTranspose_kronecker, kron_mulVec_vec]
    by_cases h2 : lab s₁ i = 2 * cls y - lab s₂ i
    · rw [Matrix.conjTranspose_sum, Matrix.sum_mulVec, Finset.sum_eq_zero fun s₃ _ => ?_, zero_tensor_right]
      rw [Matrix.conjTranspose_kronecker, kron_mulVec_vec]
      by_cases hq : q = s₃
      · subst hq
        have hk : (letterProd B₃ q s₂)ᴴ *ᵥ Pi.single y 1 = 0 := by
          refine letterProd_kill B₃ h.herm₃ h.comm₃ q s₂ i ?_
          rw [h.law₃ q s₂ i hi y, if_neg]
          intro e
          apply hne
          rw [e]
          linear_combination h1 + h2
        rw [hk, zero_tensor_left]
      · rw [if_neg hq, Matrix.conjTranspose_zero, Matrix.zero_mulVec, zero_tensor_right]
    · have hk : (letterProd B₂ s₂ s₁)ᴴ *ᵥ lam y = 0 := by
        refine letterProd_kill B₂ h.herm₂ h.comm₂ s₂ s₁ i ?_
        rw [h.law₂ s₂ s₁ i hi y, if_neg h2]
      rw [hk, zero_tensor_left]
  · have hk : (letterProd B₁ s₁ s)ᴴ *ᵥ t σ = 0 := by
      refine letterProd_kill B₁ h.herm₁ h.comm₁ s₁ s i ?_
      rw [h.law₁ s₁ s i hi σ, if_neg h1]
    rw [hk, zero_tensor_left]

/-- The readout `f = Σ_(y, σ) t_σ ⊗ λ_y ⊗ e_y`. -/
def readout (t : Bool → Y₁ → ℂ) (lam : Col → Y₂ → ℂ) : Y₁ × (Y₂ × (Col × Unit)) → ℂ :=
  ∑ y, ∑ σ, comp t lam σ y

/-- The centre of a component: `2 cls y + 2σ`. -/
def centre (cls : Col → ZMod 4) (σ : Bool) (y : Col) : ZMod 4 := 2 * cls y + (if σ then 2 else 0)

theorem centre_mem (cls : Col → ZMod 4) (σ : Bool) (y : Col) : centre cls σ y = 0 ∨ centre cls σ y = 2 := by
  unfold centre
  generalize cls y = a
  cases σ <;> revert a <;> decide

/-- **The upper bound**: a tuple whose adjoint passage to `q` does not kill the readout has, on the slots of `DS`, the
labels `r` minus those of `q` for one `r ∈ {0, 2}`. -/
theorem leaf_consistent (h : LeafLaws B₁ B₂ B₃ DS lab cls t lam) (q s : ι)
    (hne : (wordW B₁ B₂ B₃ q s)ᴴ *ᵥ readout t lam ≠ 0) :
    ∃ r : ZMod 4, (r = 0 ∨ r = 2) ∧ ∀ i ∈ DS, lab q i = r - lab s i := by
  unfold readout at hne
  rw [Matrix.mulVec_sum] at hne
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.mulVec_sum] at hy
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  refine ⟨centre cls σ y, centre_mem cls σ y, fun i hi => ?_⟩
  by_contra hc
  exact hσ (wordW_kill h q s σ y i hi hc)

/-- The part of the readout of centre `r`. -/
def readoutAt (t : Bool → Y₁ → ℂ) (lam : Col → Y₂ → ℂ) (cls : Col → ZMod 4) (r : ZMod 4) :
    Y₁ × (Y₂ × (Col × Unit)) → ℂ :=
  ∑ y, ∑ σ, if centre cls σ y = r then comp t lam σ y else 0

theorem readout_eq_add (r : ZMod 4) :
    readout t lam = readoutAt t lam cls r + ∑ y, ∑ σ, if centre cls σ y = r then 0 else comp t lam σ y := by
  unfold readout readoutAt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

theorem two_mul_bool_injective {σ σ' : Bool} (h : ((if σ then 2 else 0 : ZMod 4)) = (if σ' then 2 else 0)) :
    σ = σ' := by
  cases σ <;> cases σ' <;> simp_all <;> exact absurd h (by decide)

theorem readoutAt_ne_zero (r : ZMod 4) (hr : r = 0 ∨ r = 2) (hlam : ∃ y, lam y ≠ 0) (ht : ∀ σ, t σ ≠ 0) :
    readoutAt t lam cls r ≠ 0 := by
  obtain ⟨y₀, hy₀⟩ := hlam
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Bool, centre cls σ₀ y₀ = r := by
    unfold centre
    generalize cls y₀ = a
    rcases hr with rfl | rfl <;> revert a <;> decide
  obtain ⟨a, ha⟩ : ∃ a, t σ₀ a ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact ht σ₀ (funext hcon)
  obtain ⟨b, hb⟩ : ∃ b, lam y₀ b ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact hy₀ (funext hcon)
  intro h0
  have := congrFun h0 (a, (b, (y₀, ())))
  unfold readoutAt at this
  simp only [Finset.sum_apply, Pi.zero_apply] at this
  rw [Finset.sum_eq_single y₀] at this
  · rw [Fintype.sum_eq_single σ₀] at this
    · rw [if_pos hσ₀] at this
      simp [comp, tens] at this
      tauto
    · intro σ hσ
      rw [if_neg]
      · rfl
      · intro e
        apply hσ
        apply two_mul_bool_injective
        have : centre cls σ y₀ = centre cls σ₀ y₀ := e.trans hσ₀.symm
        unfold centre at this
        exact add_left_cancel this
  · intro y _ hy
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs
    · simp [comp, tens, Pi.single_apply, Ne.symm hy]
    · rfl
  · simp

/-- **The lower bound**: when the passages from all tuples to `q` sum to the identity, some `λ_y` and both `t_σ` are
nonzero and `DS` is not empty, for each `r ∈ {0, 2}` some tuple with the labels `r` minus those of `q` on `DS` has an
adjoint passage to `q` that does not kill the readout. -/
theorem leaf_exists (h : LeafLaws B₁ B₂ B₃ DS lab cls t lam) (hDS : DS.Nonempty) (q : ι)
    (hunit : ∑ s, wordW B₁ B₂ B₃ q s = 1) (hlam : ∃ y, lam y ≠ 0) (ht : ∀ σ, t σ ≠ 0) (r : ZMod 4)
    (hr : r = 0 ∨ r = 2) :
    ∃ s, (wordW B₁ B₂ B₃ q s)ᴴ *ᵥ readout t lam ≠ 0 ∧ ∀ i ∈ DS, lab q i = r - lab s i := by
  have hsum : ∑ s, (wordW B₁ B₂ B₃ q s)ᴴ *ᵥ readoutAt t lam cls r = readoutAt t lam cls r := by
    rw [← Matrix.sum_mulVec, ← Matrix.conjTranspose_sum, hunit, Matrix.conjTranspose_one, Matrix.one_mulVec]
  have hne := readoutAt_ne_zero (cls := cls) r hr hlam ht
  rw [← hsum] at hne
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  -- the tuple has the labels of the centre `r`
  have hcons : ∀ i ∈ DS, lab q i = r - lab s i := by
    unfold readoutAt at hs
    rw [Matrix.mulVec_sum] at hs
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [Matrix.mulVec_sum] at hy
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    split_ifs at hσ with hc
    · intro i hi
      by_contra hne'
      rw [← hc] at hne'
      exact hσ (wordW_kill h q s σ y i hi hne')
    · simp at hσ
  refine ⟨s, ?_, hcons⟩
  rw [readout_eq_add (cls := cls) r, Matrix.mulVec_add]
  have hrest : (wordW B₁ B₂ B₃ q s)ᴴ *ᵥ (∑ y, ∑ σ, if centre cls σ y = r then 0 else comp t lam σ y) = 0 := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hc
    · exact Matrix.mulVec_zero _
    · obtain ⟨i, hi⟩ := hDS
      refine wordW_kill h q s σ y i hi ?_
      intro e
      apply hc
      have := hcons i hi
      rw [this] at e
      have : r = centre cls σ y := by unfold centre; linear_combination e
      exact this.symm
  rw [hrest, add_zero]
  exact hs

end SymPlGH.Paper.LeafF8.Leaf
