module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Cycle.Basic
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
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Colourings of darts constant on vertices

A colouring of the darts that is constant along a rotation whose cycles are
the darts at one vertex is the restriction of a colouring of the vertices; the
vertices with no dart are coloured freely. Summing over vertex colourings
therefore counts each invariant dart colouring `q ^ (number of isolated
vertices)` times (`sum_comp_host`). This is the factor of the isolated
vertices in the graph writer (Lemma 21.5).
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted.Writer

open scoped Classical

variable {n q : ℕ} {V : Type} {K : Type} [CommSemiring K]

/-- A colouring invariant under a rotation is invariant under all its powers. -/
theorem invariant_zpow (rot : Equiv.Perm (Fin n)) {ρ : Fin n → Fin q}
    (hρ : ∀ d, ρ (rot d) = ρ d) (k : ℤ) : ∀ d, ρ ((rot ^ k) d) = ρ d := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    intro d
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hρ]
  | pred k ih =>
    intro d
    have hinv : ρ (rot⁻¹ d) = ρ d := by
      have := hρ (rot⁻¹ d)
      simpa using this.symm
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]

variable (rot : Equiv.Perm (Fin n)) (host : Fin n → V)
  (hcyc : ∀ a b, rot.SameCycle a b ↔ host a = host b)

include hcyc in
/-- The host vertex is invariant under the rotation. -/
theorem host_rot (d : Fin n) : host (rot d) = host d :=
  ((hcyc _ _).mp (Equiv.Perm.SameCycle.refl rot d).apply_left)

include hcyc in
/-- A rotation-invariant colouring is constant on the darts of each vertex. -/
theorem invariant_of_host {ρ : Fin n → Fin q} (hρ : ∀ d, ρ (rot d) = ρ d) {a b : Fin n}
    (h : host a = host b) : ρ a = ρ b := by
  obtain ⟨k, hk⟩ := (hcyc a b).mpr h
  rw [← hk, invariant_zpow rot hρ]

include hcyc in
/-- Vertex colourings restricting to an invariant dart colouring. -/
noncomputable def fibreEquiv {ρ : Fin n → Fin q} (hρ : ∀ d, ρ (rot d) = ρ d) :
    {x : V → Fin q // (fun d => x (host d)) = ρ} ≃ ({v // v ∉ Set.range host} → Fin q) where
  toFun x v := x.1 v.1
  invFun y := ⟨fun v => if h : ∃ d, host d = v then ρ h.choose else y ⟨v, by simpa using h⟩, by
    funext d
    have h : ∃ c, host c = host d := ⟨d, rfl⟩
    show (if h' : ∃ c, host c = host d then ρ h'.choose else _) = ρ d
    split
    next h' => exact invariant_of_host rot host hcyc hρ h'.choose_spec
    next h' => exact absurd h h'⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    by_cases h : ∃ d, host d = v
    · show (if h' : ∃ c, host c = v then ρ h'.choose else _) = x.1 v
      rw [dite_eq_left h]
      have := congrFun x.2 h.choose
      rw [← this, h.choose_spec]
    · simp [h]
  right_inv y := by
    funext v
    have h : ¬ ∃ d, host d = v.1 := by simpa using v.2
    simp [h]

include hcyc in
/-- **Isolated vertices** (Lemma 21.5): summing a function of the dart
colouring over vertex colourings gives `q ^ (isolated vertices)` times its sum
over the dart colourings constant along the rotation. -/
theorem sum_comp_host [Fintype V] [DecidableEq V] (G : (Fin n → Fin q) → K) :
    (∑ x : V → Fin q, G (fun d => x (host d))) =
      (q : K) ^ Fintype.card {v // v ∉ Set.range host} *
        ∑ ρ : Fin n → Fin q, if ∀ d, ρ (rot d) = ρ d then G ρ else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x : V → Fin q => fun d => x (host d))
    (fun x => G (fun d => x (host d)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G ρ) (fun x hx => by
    rw [(Finset.mem_filter.mp hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  split_ifs with hρ
  · have hcard : (Finset.univ.filter (fun x : V → Fin q => (fun d => x (host d)) = ρ)).card =
        q ^ Fintype.card {v // v ∉ Set.range host} := by
      rw [← Fintype.card_subtype, Fintype.card_congr (fibreEquiv rot host (hcyc := hcyc) hρ)]
      simp
    rw [hcard]
    push_cast
    ring
  · have hcard : (Finset.univ.filter (fun x : V → Fin q => (fun d => x (host d)) = ρ)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hρ
      intro d
      rw [← hx]
      simp only
      rw [host_rot rot host hcyc]
    rw [hcard]
    simp

end SymPlGH.Hardness.Sorted.Writer
