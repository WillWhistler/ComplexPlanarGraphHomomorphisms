module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecificLimits.Normed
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
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Counting colourings fixed by permutations

Theorem 13.32 and Section 44, the size in a concrete realization: the denominator of the Gram bound.
Permutations of `m` points act on the colourings of the points with `L` colours. The number of
pairs `(σ, τ, g)` with `g ∘ σ⁻¹ = g ∘ τ⁻¹` is `m!` times Burnside's count `m! · #orbits`, and an
orbit is determined by the number of points of each colour (`card_orbits_le`), so it is at most
`(m!)² (m+1)^{#L}` (`sum_card_eq_le`). Squares of the counts for `K` colours are counts for
`K × K` colours (`sum_sq_card_eq_le`). An exponential bound against a polynomial factor forces
the bases to compare (`le_of_pow_le_pow_mul`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open Equiv Finset MulAction

/-- Colourings of `m` points, permuted by relabelling the points. -/
abbrev Colouring (m : ℕ) (L : Type*) := Fin m → L

variable {m : ℕ} {L : Type*}

instance : MulAction (Perm (Fin m)) (Colouring m L) where
  smul π g := fun i => g (π.symm i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A permutation acts on colourings by precomposition with its inverse. -/
theorem colouring_smul_apply (π : Perm (Fin m)) (g : Colouring m L) (i : Fin m) :
    (π • g) i = g (π.symm i) := rfl

variable [Fintype L] [DecidableEq L]

/-- The number of points of each colour. -/
def colourCount (g : Colouring m L) (c : L) : Fin (m + 1) :=
  ⟨(univ.filter fun i => g i = c).card, Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

omit [Fintype L] in
/-- Permuting a colouring keeps its colour counts. -/
theorem colourCount_smul (π : Perm (Fin m)) (g : Colouring m L) :
    colourCount (π • g) = colourCount g := by
  funext c
  apply Fin.ext
  simp only [colourCount, colouring_smul_apply]
  exact card_equiv π.symm (fun i => by simp)

open scoped Classical in
/-- **An orbit of colourings is determined by its colour counts.** -/
theorem card_orbits_le :
    Fintype.card (Quotient (orbitRel (Perm (Fin m)) (Colouring m L))) ≤ (m + 1) ^ Fintype.card L := by
  classical
  let f : Quotient (orbitRel (Perm (Fin m)) (Colouring m L)) → (L → Fin (m + 1)) :=
    Quotient.lift colourCount (fun a b hab => by
      obtain ⟨π, rfl⟩ := hab
      exact colourCount_smul π b)
  have hf : Function.Injective f := by
    intro x y hxy
    induction x using Quotient.inductionOn with | h g =>
    induction y using Quotient.inductionOn with | h g' =>
    change colourCount g = colourCount g' at hxy
    apply Quotient.sound
    have fib : ∀ c, {i // g i = c} ≃ {i // g' i = c} := fun c =>
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact congrArg Fin.val (congrFun hxy c))
    let e := Equiv.ofFiberEquiv (f := g) (g := g') fib
    refine ⟨e.symm, ?_⟩
    funext i
    change g' (e.symm.symm i) = g i
    exact Equiv.ofFiberEquiv_map fib i
  calc _ ≤ Fintype.card (L → Fin (m + 1)) := Fintype.card_le_of_injective f hf
    _ = _ := by rw [Fintype.card_fun, Fintype.card_fin]

/-- **Burnside's count**: pairs of permutations agreeing on a colouring. -/
theorem sum_card_eq_le :
    ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin m),
        (univ.filter fun g : Fin m → L => ∀ i, g (σ.symm i) = g (τ.symm i)).card ≤
      m.factorial * (m.factorial * (m + 1) ^ Fintype.card L) := by
  classical
  have hfix : ∀ σ τ : Perm (Fin m),
      (univ.filter fun g : Fin m → L => ∀ i, g (σ.symm i) = g (τ.symm i)).card =
        Fintype.card (fixedBy (Colouring m L) (σ⁻¹ * τ)) := by
    intro σ τ
    have hsymm : ∀ j, (σ⁻¹ * τ).symm j = τ.symm (σ j) := fun _ => rfl
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun g => ⟨g.1, ?_⟩
        invFun := fun g => ⟨g.1, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have h := (mem_filter.mp g.2).2
      change (σ⁻¹ * τ) • (g.1 : Colouring m L) = g.1
      funext j
      rw [colouring_smul_apply, hsymm]
      have := h (σ j)
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    · refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      have h : (σ⁻¹ * τ) • (g.1 : Colouring m L) = g.1 := g.2
      have := congrFun h (σ.symm i)
      rw [colouring_smul_apply, hsymm, Equiv.apply_symm_apply] at this
      exact this.symm
  simp only [hfix]
  have hsum : ∀ σ : Perm (Fin m), ∑ τ : Perm (Fin m), Fintype.card (fixedBy (Colouring m L) (σ⁻¹ * τ)) =
      ∑ π : Perm (Fin m), Fintype.card (fixedBy (Colouring m L) π) := fun σ =>
    Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ (fun _ => rfl)
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul]
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_perm, Fintype.card_fin]
  apply Nat.mul_le_mul_left
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ card_orbits_le

/-- **Squares of the counts**: the count for `K × K` colours. -/
theorem sum_sq_card_eq_le {K : Type*} [Fintype K] [DecidableEq K] :
    ∑ σ : Perm (Fin m), ∑ τ : Perm (Fin m),
        (univ.filter fun g : Fin m → K => ∀ i, g (σ.symm i) = g (τ.symm i)).card ^ 2 ≤
      m.factorial * (m.factorial * (m + 1) ^ (Fintype.card K * Fintype.card K)) := by
  have hsq : ∀ σ τ : Perm (Fin m),
      (univ.filter fun g : Fin m → K => ∀ i, g (σ.symm i) = g (τ.symm i)).card ^ 2 =
        (univ.filter fun g : Fin m → K × K => ∀ i, g (σ.symm i) = g (τ.symm i)).card := by
    intro σ τ
    rw [sq, ← card_product]
    refine card_bij' (fun p _ => fun i => (p.1 i, p.2 i)) (fun g _ => (fun i => (g i).1, fun i => (g i).2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      intro i
      rw [hp.1 i, hp.2 i]
    · intro g hg
      simp only [mem_product, mem_filter, mem_univ, true_and] at hg ⊢
      exact ⟨fun i => congrArg Prod.fst (hg i), fun i => congrArg Prod.snd (hg i)⟩
    · intro p _
      rfl
    · intro g _
      rfl
  simp only [hsq]
  have := sum_card_eq_le (m := m) (L := K × K)
  rwa [Fintype.card_prod] at this

/-- **An exponential bound with a polynomial factor**: if `N^{2m} ≤ p^{2m} (m+1)^k` for all `m`,
then `N ≤ p`. -/
theorem le_of_pow_le_pow_mul (N p k : ℕ) (h : ∀ m : ℕ, N ^ (2 * m) ≤ p ^ (2 * m) * (m + 1) ^ k) :
    N ≤ p := by
  by_contra hlt'
  have hlt : p < N := Nat.lt_of_not_le hlt'
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    have := h 1
    simp at this
    omega
  set r : ℝ := ((N : ℝ) / p) ^ 2 with hr
  have hr1 : 1 < r := by
    rw [hr]
    have : (1 : ℝ) < N / p := by
      rw [one_lt_div (by exact_mod_cast hp)]
      exact_mod_cast hlt
    nlinarith
  have hbound : ∀ m : ℕ, 1 ≤ m → (2 : ℝ)⁻¹ ^ k ≤ (m : ℝ) ^ k / r ^ m := by
    intro m hm
    have hm' : (m : ℝ) + 1 ≤ 2 * m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hpos : (0 : ℝ) < (p : ℝ) ^ (2 * m) := by positivity
    have h1 : (N : ℝ) ^ (2 * m) ≤ (p : ℝ) ^ (2 * m) * ((m : ℝ) + 1) ^ k := by exact_mod_cast h m
    have hrm : r ^ m = (N : ℝ) ^ (2 * m) / (p : ℝ) ^ (2 * m) := by
      rw [hr, ← pow_mul, div_pow, mul_comm]
    have h2 : r ^ m ≤ ((m : ℝ) + 1) ^ k := by
      rw [hrm, div_le_iff₀ hpos]
      linarith
    have h3 : ((m : ℝ) + 1) ^ k ≤ 2 ^ k * (m : ℝ) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hm' k
    have hrpos : (0 : ℝ) < r ^ m := by positivity
    rw [le_div_iff₀ hrpos]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    calc (2 : ℝ)⁻¹ ^ k * r ^ m ≤ (2 : ℝ)⁻¹ ^ k * (2 ^ k * (m : ℝ) ^ k) := by
          gcongr
          exact h2.trans h3
      _ = (m : ℝ) ^ k := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k hr1
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have := hM (max M 1) (le_max_left _ _)
  have := hbound (max M 1) (le_max_right _ _)
  linarith

end SymPlGH.Tensor.Symmetry
