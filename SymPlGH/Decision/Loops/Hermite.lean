module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.BigOperators.Fin
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.TypeStar

/-!
# Bounded triangular bases of lattices containing `D ℤ^d` (Section 44)

Section 44 takes a based edge word for each factor generator from Smith reduction. For the free
factors the generator words must have bounded length; they come from a basis of the image lattice of the
coordinates killing the relator space, which contains `D ℤ^d` for the determinant `D` of a maximal minor.
`exists_hermite`: an additive subgroup `K` of `ℤ^d` containing `D e_j` for every `j` has a lower triangular
basis with entries in `[0, D]` (a Hermite basis), by induction on the first coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

/-- A zero coordinate in front. -/
def consZ (d : ℕ) : (Fin d → ℤ) →+ (Fin (d + 1) → ℤ) where
  toFun x := Fin.cons 0 x
  map_zero' := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  map_add' x y := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The extended vector has zero first coordinate. -/
theorem consZ_zero (d : ℕ) (x : Fin d → ℤ) : consZ d x 0 = 0 := rfl

/-- The extended vector has the coordinates of `x` after the first. -/
theorem consZ_succ (d : ℕ) (x : Fin d → ℤ) (j : Fin d) : consZ d x j.succ = x j := rfl

/-- Extending a multiple of a unit vector gives the multiple of the shifted unit vector. -/
theorem consZ_single (d : ℕ) (D : ℤ) (j : Fin d) :
    consZ d (D • (Pi.single j 1 : Fin d → ℤ)) = D • (Pi.single j.succ 1 : Fin (d + 1) → ℤ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [consZ_zero, Fin.succ_ne_zero]
  · rw [consZ_succ]
    simp only [Pi.smul_apply, Pi.single_apply, Fin.succ_inj]

/-- **Hermite bases**: a subgroup of `ℤ^d` containing `D ℤ^d` has a basis with entries in `[0, D]`. -/
theorem exists_hermite : ∀ (d : ℕ) (K : AddSubgroup (Fin d → ℤ)) (D : ℤ), 0 < D →
    (∀ j, D • (Pi.single j 1 : Fin d → ℤ) ∈ K) →
    ∃ b : Fin d → Fin d → ℤ, (∀ j, b j ∈ K) ∧ (∀ j i, 0 ≤ b j i ∧ b j i ≤ D) ∧
      (∀ x ∈ K, ∃ c : Fin d → ℤ, x = ∑ j, c j • b j) ∧
      ∀ c c' : Fin d → ℤ, ∑ j, c j • b j = ∑ j, c' j • b j → c = c'
  | 0, K, D, _, _ => by
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun x _ => ⟨Fin.elim0, ?_⟩, fun c c' _ => ?_⟩
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  | d + 1, K, D, hD, hK => by
    -- the first coordinates form a cyclic group containing `D`
    let K0 : AddSubgroup ℤ := K.map (Pi.evalAddMonoidHom (fun _ : Fin (d + 1) => ℤ) 0)
    have hD0 : D ∈ K0 := ⟨_, hK 0, by simp⟩
    obtain ⟨⟨a, ha⟩, hgen⟩ := (AddSubgroup.isAddCyclic K0).exists_generator
    have hmul : ∀ z ∈ K0, ∃ k : ℤ, z = k * a := by
      intro z hz
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨z, hz⟩)
      exact ⟨k, by have := congrArg Subtype.val hk; simpa [mul_comm] using this.symm⟩
    obtain ⟨kD, hkD⟩ := hmul D hD0
    have ha0 : a ≠ 0 := by rintro rfl; simp at hkD; omega
    set h := |a| with hh
    have hpos : 0 < h := abs_pos.2 ha0
    have hle : h ≤ D := by
      have : |D| = |kD| * |a| := by rw [hkD, abs_mul]
      rw [abs_of_pos hD] at this
      have : 1 ≤ |kD| := Int.one_le_abs (by rintro rfl; simp at hkD; omega)
      nlinarith
    have hhK0 : h ∈ K0 := by
      rcases abs_choice a with e | e
      · rw [hh, e]; exact ha
      · rw [hh, e]; exact K0.neg_mem ha
    obtain ⟨y, hyK, hy0⟩ := hhK0
    simp only [Pi.evalAddMonoidHom_apply] at hy0
    -- reduce the other coordinates of `y` modulo `D`
    let y' : Fin (d + 1) → ℤ := Fin.cons h (fun i => y i.succ % D)
    have hy' : y' = y - ∑ i : Fin d, (y i.succ / D) • (D • (Pi.single i.succ 1 : Fin (d + 1) → ℤ)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [y', hy0, Finset.sum_apply, Fin.succ_ne_zero]
      · simp only [y', Fin.cons_succ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          Fin.succ_inj, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Int.emod_def, Finset.sum_ite_eq]; simp [mul_comm]
    have hy'K : y' ∈ K := by
      rw [hy']
      exact K.sub_mem hyK (K.sum_mem fun i _ => K.zsmul_mem (hK _) _)
    -- the lattice of the remaining coordinates
    let K' : AddSubgroup (Fin d → ℤ) := K.comap (consZ d)
    have hK' : ∀ j, D • (Pi.single j 1 : Fin d → ℤ) ∈ K' := fun j => by
      show consZ d _ ∈ K; rw [consZ_single]; exact hK _
    obtain ⟨b', hb'K, hb'bd, hb'ex, hb'inj⟩ := exists_hermite d K' D hD hK'
    let b : Fin (d + 1) → Fin (d + 1) → ℤ := Fin.cons y' (fun j => consZ d (b' j))
    have hb0 : ∀ j : Fin d, b j.succ 0 = 0 := fun j => rfl
    have hbs : ∀ (j i : Fin d), b j.succ i.succ = b' j i := fun j i => rfl
    have hsum0 : ∀ c : Fin (d + 1) → ℤ, (∑ j, c j • b j) 0 = c 0 * h := by
      intro c
      rw [Finset.sum_apply, Fin.sum_univ_succ]
      simp [b, y', consZ_zero]
    have hsumT : ∀ c : Fin (d + 1) → ℤ, ∀ i : Fin d,
        (∑ j, c j • b j) i.succ = c 0 * y' i.succ + (∑ j, c j.succ • b' j) i := by
      intro c i
      rw [Finset.sum_apply, Fin.sum_univ_succ, Finset.sum_apply]
      simp [b]
      rfl
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hy'K
      · exact hb'K j
    · intro j i
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨hpos.le, hle⟩
        · show 0 ≤ y i.succ % D ∧ y i.succ % D ≤ D
          exact ⟨Int.emod_nonneg _ hD.ne', (Int.emod_lt_of_pos _ hD).le⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨le_rfl, hD.le⟩
        · exact hb'bd j i
    · intro x hx
      obtain ⟨k, hk⟩ := hmul (x 0) ⟨x, hx, rfl⟩
      set c0 := k * (a / h) with hc0
      have hc0h : c0 * h = x 0 := by
        rw [hk, hc0]
        rcases abs_choice a with e | e
        · rw [hh, e, Int.ediv_self ha0]; ring
        · rw [hh, e, Int.ediv_neg, Int.ediv_self ha0]; ring
      have hrest : x - c0 • y' ∈ K := K.sub_mem hx (K.zsmul_mem hy'K _)
      have hz : x - c0 • y' = consZ d (fun i => (x - c0 • y') i.succ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [consZ_zero, y', ← hc0h, mul_comm]
        · rfl
      have hmem : (fun i => (x - c0 • y') i.succ) ∈ K' := by
        show consZ d _ ∈ K; rw [← hz]; exact hrest
      obtain ⟨c', hc'⟩ := hb'ex _ hmem
      refine ⟨Fin.cons c0 c', ?_⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hsum0]; simpa using hc0h.symm
      · rw [hsumT]
        have := congrFun hc' i
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← this]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · intro c c' he
      have e0 : c 0 = c' 0 := by
        have := congrFun he 0
        rw [hsum0, hsum0] at this
        exact Int.eq_of_mul_eq_mul_right hpos.ne' this
      have eT : (fun j : Fin d => c j.succ) = fun j => c' j.succ := by
        apply hb'inj
        funext i
        have := congrFun he i.succ
        rw [hsumT, hsumT, e0] at this
        linarith
      funext j
      refine Fin.cases e0 (fun j => congrFun eT j) j

end SymPlGH.Decision.Loops
