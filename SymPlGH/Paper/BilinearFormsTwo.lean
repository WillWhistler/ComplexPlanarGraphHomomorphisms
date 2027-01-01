module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Nondegenerate symmetric bilinear forms over `𝔽₂` in dimension at most three

The forms used for the real cores of Section 50.9. Let `B` be a nondegenerate
symmetric bilinear form on a vector space `V` over `𝔽₂`.

* Dimension one: `B(v, v) = 1` for the nonzero vector `v` (`exists_basis_finrank_one`).
* Dimension two: either `B(u, u) = 0` for every `u`, and then `B` is the hyperbolic form
  `u₁ v₂ + u₂ v₁` in a basis; or `B(g₁, g₁) = 1` for some `g₁`, the nonzero vector `g₂` orthogonal
  to `g₁` is not `g₁`, `B(g₂, g₂) = 1` by nondegeneracy, and `g₁, g₂` is an orthonormal basis
  (`hyperbolic_or_orthonormal_finrank_two`). For `w ≠ 0` there is exactly one nonzero vector
  `s(w)` with `B(w, s(w)) = 0` (`existsUnique_orthogonal_finrank_two`); for the hyperbolic form
  `s(w) = w`, and for an orthonormal basis `s(g₁) = g₂`, `s(g₂) = g₁` and `s(g₁ + g₂) = g₁ + g₂`.
* Dimension three: `B` has an orthonormal basis (`exists_orthonormalBasis_finrank_three`). The
  map `u ↦ B(u, u)` is additive; if it were zero, the form would be alternating, which a
  nondegenerate form in dimension three is not. So `B(u, u) = 1` for some `u`, and `B` is
  nondegenerate on the plane orthogonal to `u`. If that plane has a vector `v` with `B(v, v) = 1`,
  then `u`, `v` and the nonzero vector `w` orthogonal to both form an orthonormal basis; otherwise
  the plane has a basis `p, q` with `B(p, p) = B(q, q) = 0` and `B(p, q) = 1`, and `u + p`, `u + q`,
  `u + p + q` is an orthonormal basis.
-/

@[expose] public section

namespace SymPlGH.Paper.BilinearFormsTwo

open Module

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A symmetric nondegenerate bilinear form. -/
structure IsSymmNondeg (B : LinearMap.BilinForm (ZMod 2) V) : Prop where
  symm : ∀ u v, B u v = B v u
  nondeg : ∀ u, (∀ v, B u v = 0) → u = 0

/-- The family `b` is orthonormal for `B`. -/
def IsOrthonormal (B : LinearMap.BilinForm (ZMod 2) V) {n : ℕ} (b : Fin n → V) : Prop :=
  ∀ i j, B (b i) (b j) = if i = j then 1 else 0

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := (zmod2_cases a).resolve_left h

theorem add_self_eq_zero' (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

variable {B : LinearMap.BilinForm (ZMod 2) V}

/-- The map `u ↦ B(u, u)` is additive. -/
theorem IsSymmNondeg.self_add (hB : IsSymmNondeg B) (u v : V) :
    B (u + v) (u + v) = B u u + B v v := by
  simp only [map_add, LinearMap.add_apply, hB.symm v u]
  have : B u v + B u v = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  linear_combination this

/-- An orthonormal family is linearly independent. -/
theorem IsOrthonormal.linearIndependent {n : ℕ} {b : Fin n → V} (hb : IsOrthonormal B b) :
    LinearIndependent (ZMod 2) b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun x => B x (b i)) hg
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_zero,
    LinearMap.zero_apply] at this
  rw [Finset.sum_eq_single i (fun x _ hx => by rw [hb x i, ite_eq_right_iff.mpr (fun h => absurd h hx),
    mul_zero]) (by simp), hb i i, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one] at this
  exact this

/-- A vector orthogonal to a linearly independent family of `finrank V` vectors is zero. -/
theorem eq_zero_of_orthogonal_basis (hB : IsSymmNondeg B) {n : ℕ} [NeZero n] {b : Fin n → V}
    (hli : LinearIndependent (ZMod 2) b) (hn : finrank (ZMod 2) V = n) [FiniteDimensional (ZMod 2) V]
    {x : V} (hx : ∀ i, B x (b i) = 0) : x = 0 := by
  have hcard : Fintype.card (Fin n) = finrank (ZMod 2) V := by simp [hn]
  set e := basisOfLinearIndependentOfCardEqFinrank hli hcard
  apply hB.nondeg x
  have : B x = 0 := e.ext fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at *
    simp [hx i]
  intro v; rw [this]; rfl

/-- An orthonormal family of `finrank V` vectors is a basis. -/
noncomputable def IsOrthonormal.basis [FiniteDimensional (ZMod 2) V] {n : ℕ} [NeZero n] {b : Fin n → V}
    (hb : IsOrthonormal B b) (hn : finrank (ZMod 2) V = n) : Basis (Fin n) (ZMod 2) V :=
  basisOfLinearIndependentOfCardEqFinrank hb.linearIndependent (by simp [hn])

theorem IsOrthonormal.coe_basis [FiniteDimensional (ZMod 2) V] {n : ℕ} [NeZero n] {b : Fin n → V}
    (hb : IsOrthonormal B b) (hn : finrank (ZMod 2) V = n) : ⇑(hb.basis hn) = b :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- The kernel of a linear map to `𝔽₂ᵏ` on a space of dimension `d > k` has a nonzero vector. -/
theorem exists_ne_zero_ker [FiniteDimensional (ZMod 2) V] {k : ℕ}
    (f : V →ₗ[ZMod 2] (Fin k → ZMod 2)) (hk : k < finrank (ZMod 2) V) :
    ∃ w, w ≠ 0 ∧ f w = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank (ZMod 2) (LinearMap.range f) ≤ k := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hne : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨w, hw0, hw⟩

/-- Two linear forms as one map to `𝔽₂²`. -/
def pairMap (f g : V →ₗ[ZMod 2] ZMod 2) : V →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  LinearMap.pi ![f, g]

theorem pairMap_eq_zero {f g : V →ₗ[ZMod 2] ZMod 2} {w : V} (h : pairMap f g w = 0) :
    f w = 0 ∧ g w = 0 :=
  ⟨by simpa [pairMap] using congrFun h 0, by simpa [pairMap] using congrFun h 1⟩

/-- One linear form as a map to `𝔽₂¹`. -/
def oneMap (f : V →ₗ[ZMod 2] ZMod 2) : V →ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
  LinearMap.pi ![f]

theorem oneMap_eq_zero {f : V →ₗ[ZMod 2] ZMod 2} {w : V} (h : oneMap f w = 0) : f w = 0 := by
  simpa [oneMap] using congrFun h 0

/-! ### Dimension one -/

/-- **Dimension one**: the nonzero vector `v` has `B(v, v) = 1`; it is an orthonormal basis. -/
theorem exists_basis_finrank_one (hB : IsSymmNondeg B) (h1 : finrank (ZMod 2) V = 1) :
    ∃ v : V, v ≠ 0 ∧ B v v = 1 ∧ ∀ w : V, w = 0 ∨ w = v := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_eq_succ h1
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hall := (finrank_eq_one_iff_of_nonzero' v hv).mp h1
  have hvv : B v v = 1 := by
    apply eq_one_of_ne_zero
    intro h0
    apply hv (hB.nondeg v fun w => ?_)
    obtain ⟨c, rfl⟩ := hall w
    simp [h0]
  refine ⟨v, hv, hvv, fun w => ?_⟩
  obtain ⟨c, rfl⟩ := hall w
  rcases zmod2_cases c with rfl | rfl <;> simp

/-! ### Dimension two -/

/-- **Dimension two**: the form is hyperbolic (`B(u, u) = 0` for all `u`, and `B(p, p) = B(q, q) = 0`,
`B(p, q) = 1` in a basis `p, q`), or it has an orthonormal basis. -/
theorem hyperbolic_or_orthonormal_finrank_two (hB : IsSymmNondeg B)
    (h2 : finrank (ZMod 2) V = 2) :
    ((∀ u, B u u = 0) ∧ ∃ p q : V, LinearIndependent (ZMod 2) ![p, q] ∧
        B p p = 0 ∧ B q q = 0 ∧ B p q = 1) ∨
      ∃ g : Fin 2 → V, IsOrthonormal B g ∧ LinearIndependent (ZMod 2) g := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_eq_succ h2
  by_cases hQ : ∀ u, B u u = 0
  · left
    refine ⟨hQ, ?_⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h2
    obtain ⟨p, hp⟩ := exists_ne (0 : V)
    obtain ⟨q, hq⟩ : ∃ q, B p q = 1 := by
      by_contra hcon
      push Not at hcon
      exact hp (hB.nondeg p fun v => by
        rcases zmod2_cases (B p v) with h | h
        · exact h
        · exact absurd h (hcon v))
    refine ⟨p, q, ?_, hQ p, hQ q, hq⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg (fun x => B p x) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, hQ p, hq, mul_zero, mul_one, zero_add, map_zero] at h1
    have hg1 : g 1 = 0 := by simpa using h1
    rw [Fin.sum_univ_two, hg1, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      rw [eq_one_of_ne_zero h0, one_smul] at hg
      exact hp (by simpa using hg)
    intro i; fin_cases i <;> simpa
  · right
    push Not at hQ
    obtain ⟨g₁, hg₁⟩ := hQ
    have hg₁' : B g₁ g₁ = 1 := eq_one_of_ne_zero hg₁
    obtain ⟨g₂, hg₂, hg₂'⟩ := exists_ne_zero_ker (oneMap (B g₁)) (by omega)
    have h12 : B g₁ g₂ = 0 := oneMap_eq_zero hg₂'
    have hli : LinearIndependent (ZMod 2) ![g₁, g₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 := congrArg (fun x => B g₁ x) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        smul_eq_mul, hg₁', h12, mul_zero, mul_one, add_zero, map_zero] at h1
      have hc0 : c 0 = 0 := by simpa using h1
      rw [Fin.sum_univ_two, hc0, zero_smul, zero_add] at hc
      have hc1 : c 1 = 0 := by
        by_contra h0
        rw [eq_one_of_ne_zero h0, one_smul] at hc
        exact hg₂ (by simpa using hc)
      intro i; fin_cases i <;> simpa
    have h22 : B g₂ g₂ = 1 := by
      apply eq_one_of_ne_zero
      intro h0
      apply hg₂ (eq_zero_of_orthogonal_basis hB hli h2 fun i => ?_)
      fin_cases i
      · simpa [hB.symm g₂ g₁] using h12
      · simpa using h0
    refine ⟨![g₁, g₂], fun i j => ?_, hli⟩
    fin_cases i <;> fin_cases j <;> simp [hg₁', h12, h22, hB.symm g₂ g₁]

/-- **The vector `s(w)`**: in dimension two, for `w ≠ 0` there is exactly one nonzero vector `s`
with `B(w, s) = 0`. -/
theorem existsUnique_orthogonal_finrank_two (hB : IsSymmNondeg B)
    (h2 : finrank (ZMod 2) V = 2) {w : V} (hw : w ≠ 0) : ∃! s : V, s ≠ 0 ∧ B w s = 0 := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_eq_succ h2
  obtain ⟨s, hs, hs'⟩ := exists_ne_zero_ker (oneMap (B w)) (by omega)
  refine ⟨s, ⟨hs, oneMap_eq_zero hs'⟩, fun s' ⟨hs'0, hws'⟩ => ?_⟩
  by_contra hne
  have hli : LinearIndependent (ZMod 2) ![s', s] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rcases zmod2_cases (c 0) with h0 | h0 <;> rcases zmod2_cases (c 1) with h1 | h1 <;>
      rw [h0, h1] at hc <;> simp only [zero_smul, one_smul, add_zero, zero_add] at hc
    · intro i; fin_cases i <;> simpa
    · exact absurd hc hs
    · exact absurd hc hs'0
    · exact absurd (by
        rw [← sub_eq_zero, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (add_self_eq_zero' s)]
        exact hc) hne
  apply hw (eq_zero_of_orthogonal_basis hB hli h2 fun i => ?_)
  fin_cases i
  · simpa using hws'
  · simpa using oneMap_eq_zero hs'

/-- For the hyperbolic form, `s(w) = w`. -/
theorem orthogonal_self_of_hyperbolic (hQ : ∀ u, B u u = 0) {w : V} (hw : w ≠ 0) :
    w ≠ 0 ∧ B w w = 0 := ⟨hw, hQ w⟩

/-- For an orthonormal basis `g₁, g₂`: `s(g₁) = g₂`, `s(g₂) = g₁` and `s(g₁ + g₂) = g₁ + g₂`. -/
theorem orthogonal_of_orthonormal (hB : IsSymmNondeg B) {g : Fin 2 → V}
    (hg : IsOrthonormal B g) :
    B (g 0) (g 1) = 0 ∧ B (g 1) (g 0) = 0 ∧ B (g 0 + g 1) (g 0 + g 1) = 0 := by
  refine ⟨by simpa using hg 0 1, by simpa using hg 1 0, ?_⟩
  rw [hB.self_add, hg, hg]
  simp only [ite_true]
  rfl

/-! ### Dimension three -/

/-- In dimension three the form is not alternating: `B(u, u) = 1` for some `u`. -/
theorem exists_self_eq_one_finrank_three (hB : IsSymmNondeg B) (h3 : finrank (ZMod 2) V = 3) :
    ∃ u : V, B u u = 1 := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_eq_succ h3
  by_contra hcon
  push Not at hcon
  have hQ : ∀ u, B u u = 0 := fun u => (zmod2_cases _).resolve_right (hcon u)
  set e := Module.finBasisOfFinrankEq (ZMod 2) V h3
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  -- `B(e₁, e₂) e₀ + B(e₀, e₂) e₁ + B(e₀, e₁) e₂` is orthogonal to the basis
  have hv0 : B (e 1) (e 2) • e 0 + B (e 0) (e 2) • e 1 + B (e 0) (e 1) • e 2 = 0 := by
    apply eq_zero_of_orthogonal_basis hB e.linearIndependent (by simp [h3])
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hQ, hB.symm (e 1) (e 0),
        hB.symm (e 2) (e 0), hB.symm (e 2) (e 1)]
    · linear_combination two (B (e 0) (e 1) * B (e 0) (e 2))
    · linear_combination two (B (e 0) (e 1) * B (e 1) (e 2))
    · linear_combination two (B (e 0) (e 2) * B (e 1) (e 2))
  have hcoef := (Fintype.linearIndependent_iff.mp e.linearIndependent)
    ![B (e 1) (e 2), B (e 0) (e 2), B (e 0) (e 1)]
    (by rw [Fin.sum_univ_three]; simpa using hv0)
  have ha : B (e 0) (e 1) = 0 := by simpa using hcoef 2
  have hb : B (e 0) (e 2) = 0 := by simpa using hcoef 1
  apply e.ne_zero 0
  apply eq_zero_of_orthogonal_basis hB e.linearIndependent (by simp [h3])
  intro i
  fin_cases i
  · simpa using hQ (e 0)
  · simpa using ha
  · simpa using hb

/-- **Dimension three: an orthonormal basis.** A nondegenerate symmetric bilinear form on a space of
dimension three over `𝔽₂` is the dot product `u · v` in a suitable basis. -/
theorem exists_orthonormalBasis_finrank_three (hB : IsSymmNondeg B)
    (h3 : finrank (ZMod 2) V = 3) :
    ∃ b : Basis (Fin 3) (ZMod 2) V, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_eq_succ h3
  obtain ⟨u, hu⟩ := exists_self_eq_one_finrank_three hB h3
  -- the plane orthogonal to `u`; its vectors `x - B(u, x) u`
  have hproj : ∀ x, B u (x - B u x • u) = 0 := fun x => by
    simp [map_sub, map_smul, hu]
  suffices h : ∃ g : Fin 3 → V, IsOrthonormal B g by
    obtain ⟨g, hg⟩ := h
    exact ⟨hg.basis h3, fun i j => by rw [hg.coe_basis]; exact hg i j⟩
  by_cases hA : ∃ v, B u v = 0 ∧ B v v = 1
  · obtain ⟨v, huv, hvv⟩ := hA
    obtain ⟨w, hw, hw'⟩ := exists_ne_zero_ker (pairMap (B u) (B v)) (by omega)
    obtain ⟨huw, hvw⟩ := pairMap_eq_zero hw'
    have hvu : B v u = 0 := by rw [hB.symm]; exact huv
    have hwu : B w u = 0 := by rw [hB.symm]; exact huw
    have hwv : B w v = 0 := by rw [hB.symm]; exact hvw
    have hli : B w w = 0 → LinearIndependent (ZMod 2) ![u, v, w] := fun _ => by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hc
      have h1 := congrArg (fun x => B u x) hc
      have h2 := congrArg (fun x => B v x) hc
      simp only [map_add, map_smul, smul_eq_mul, hu, huv, huw, hvu, hvv, hvw, mul_zero, mul_one,
        add_zero, zero_add, map_zero] at h1 h2
      rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at hc
      have h3' : c 2 = 0 := by
        by_contra h0
        rw [eq_one_of_ne_zero h0, one_smul] at hc
        exact hw hc
      intro i; fin_cases i <;> simpa
    have hww : B w w = 1 := by
      apply eq_one_of_ne_zero
      intro h0
      apply hw (eq_zero_of_orthogonal_basis hB (hli h0) h3 fun i => ?_)
      fin_cases i
      · simpa using hwu
      · simpa using hwv
      · simpa using h0
    refine ⟨![u, v, w], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hu, hvv, hww, huv, huw, hvw, hvu, hwu, hwv]
  · push Not at hA
    have hW : ∀ v, B u v = 0 → B v v = 0 := fun v hv =>
      (zmod2_cases _).resolve_right (hA v hv)
    obtain ⟨p, hp, hp'⟩ := exists_ne_zero_ker (oneMap (B u)) (by omega)
    have hup : B u p = 0 := oneMap_eq_zero hp'
    -- the form is nondegenerate on the plane: some `q` in it has `B(p, q) = 1`
    obtain ⟨q, huq, hpq⟩ : ∃ q, B u q = 0 ∧ B p q = 1 := by
      by_contra hcon
      push Not at hcon
      apply hp (hB.nondeg p fun x => ?_)
      have hx : x = B u x • u + (x - B u x • u) := by abel
      have h0 : B p (x - B u x • u) = 0 :=
        (zmod2_cases _).resolve_right (hcon _ (hproj x))
      rw [hx, map_add, h0, map_smul, hB.symm p u, hup, smul_zero, add_zero]
    have hpu : B p u = 0 := by rw [hB.symm]; exact hup
    have hqu : B q u = 0 := by rw [hB.symm]; exact huq
    have hqp : B q p = 1 := by rw [hB.symm]; exact hpq
    have hpp := hW p hup
    have hqq := hW q huq
    refine ⟨![u + p, u + q, u + p + q], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_add,
        LinearMap.add_apply, hu, hup, huq, hpu, hqu, hpq, hqp, hpp, hqq] <;> decide

end SymPlGH.Paper.BilinearFormsTwo
