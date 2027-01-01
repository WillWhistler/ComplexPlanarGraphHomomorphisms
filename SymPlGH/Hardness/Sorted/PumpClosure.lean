module

public import SymPlGH.Core.AffinePolynomialClosure
public import SymPlGH.Hardness.Sorted.PumpExtremes
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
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
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Corollary 29.8 and Lemma 29.9: the union of lines is closed

Lemma 29.9. If a linear map `comp` (the
compression at the fixed block) sends every point of a set `A` into one
of finitely many subspaces, it sends every point of the polynomial
closure of `A` into one of them (`mem_union_of_mem_polynomialClosure`):
a point outside all of them is separated from each by a linear form, and
the product of these forms is a polynomial vanishing on `A` but not at
that point.

`frame_not_on_lines`: the compressed frame `⊗ W(ρ_i)`, `0 < ρ_i < 1`,
lies on no line `c χ_b(x) χ_{b'}(y)`, no line `c χ_b(x) [y = x + s]` and
not in the diagonal space, as soon as `e ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open MvPolynomial

section Closure

variable {ι J κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A linear form as a linear polynomial. -/
def linPoly (f : (ι → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f (Pi.single i 1)) * X i

/-- The polynomial of a linear form evaluates to the form. -/
theorem eval_linPoly (f : (ι → ℂ) →ₗ[ℂ] ℂ) (x : ι → ℂ) : eval x (linPoly f) = f x := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [linPoly, map_sum, map_smul, smul_eq_mul, eval_mul, eval_C, eval_X]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **A finite union of subspaces, pulled back by a linear map, is closed
under polynomial closure.** -/
theorem mem_union_of_mem_polynomialClosure (comp : (ι → ℂ) →ₗ[ℂ] (J → ℂ))
    (L : κ → Submodule ℂ (J → ℂ)) {A : Set (ι → ℂ)} (hA : ∀ G ∈ A, ∃ k, comp G ∈ L k)
    {R : ι → ℂ} (hR : R ∈ SymPlGH.polynomialClosure A) : ∃ k, comp R ∈ L k := by
  by_contra hno
  push Not at hno
  have hsep : ∀ k, ∃ f : Module.Dual ℂ (J → ℂ), f (comp R) ≠ 0 ∧ (L k).map f = ⊥ :=
    fun k => Submodule.exists_dual_map_eq_bot_of_notMem (hno k) inferInstance
  choose f hf using hsep
  let p : MvPolynomial ι ℂ := ∏ k, linPoly ((f k).comp comp)
  have hp0 : eval R p ≠ 0 := by
    simp only [p, map_prod, eval_linPoly, LinearMap.comp_apply]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (hf k).1
  apply hp0
  refine (SymPlGH.mem_polynomialClosure_iff A R).mp hR p fun G hG => ?_
  obtain ⟨k, hk⟩ := hA G hG
  simp only [p, map_prod, eval_linPoly, LinearMap.comp_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have := (hf k).2
  have hmem : (f k) (comp G) ∈ (L k).map (f k) := Submodule.mem_map_of_mem hk
  rw [this] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

end Closure

section Frame

variable {e : ℕ}

/-- **The compressed frame lies on none of the lines of Lemma 29.9.** -/
theorem frame_not_on_lines (i₀ : Fin e) {ρ : Fin e → ℝ} (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1)
    {a : ℂ} (ha : a ≠ 0) (M : (Fin e → Bool) → (Fin e → Bool) → ℂ)
    (hM : ∀ x y, M x y = a * (frameTable ρ x y : ℂ)) :
    (¬ ∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
        M x y = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∧
      (¬ ∃ (c : ℂ) (β s : Fin e → Bool), ∀ x y,
        M x y = c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0))) ∧
      ¬ ∀ x y, x ≠ y → M x y = 0 := by
  have hpos : ∀ x y, 0 < frameTable ρ x y := frameTable_pos fun i => (hρ i).1
  have hne : ∀ x y, M x y ≠ 0 := fun x y => by
    rw [hM]
    exact mul_ne_zero ha (Complex.ofReal_ne_zero.mpr (hpos x y).ne')
  let y₁ : Fin e → Bool := fun i => decide (i = i₀)
  have hy₁ : frameTable ρ (fun _ => false) y₁ = ρ i₀ := by
    rw [frameTable, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    rw [Finset.prod_eq_one fun i hi => by simp [y₁, Finset.ne_of_mem_erase hi]]
    simp [y₁]
  have hy₀ : frameTable ρ (fun _ => false) (fun _ => false) = 1 := by simp [frameTable]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, β, β', hc⟩
    have h0 := hc (fun _ => false) (fun _ => false)
    have h1 := hc (fun _ => false) y₁
    rw [hM, hy₀] at h0
    rw [hM, hy₁] at h1
    simp only [chi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one,
      Finset.prod_const_one] at h0
    have hsq : (∏ i, (chi (β i) false * chi (β' i) (y₁ i)) : ℂ) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => by
        cases β i <;> cases β' i <;> cases y₁ i <;> simp [chi]
    have h2 : (a * (ρ i₀ : ℂ)) ^ 2 = a ^ 2 := by
      rw [h1, mul_pow, hsq, mul_one, ← h0]
      simp
    have h3 : ((ρ i₀ : ℂ)) ^ 2 = 1 := by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ ha
      rw [mul_pow] at h2
      exact (mul_eq_left₀ ha2).mp h2
    have h4 : ρ i₀ ^ 2 = 1 := by exact_mod_cast h3
    nlinarith [(hρ i₀).1, (hρ i₀).2]
  · rintro ⟨c, β, s, hc⟩
    let y : Fin e → Bool := fun i => if i = i₀ then !(s i) else s i
    have h := hc (fun _ => false) y
    have hz : ∏ i, (chi (β i) ((fun _ : Fin e => false) i) *
        (if y i = xor ((fun _ : Fin e => false) i) (s i) then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by cases h' : s i₀ <;> simp [y, h'])
    rw [hz, mul_zero] at h
    exact hne _ _ h
  · intro hdiag
    have hneq : (fun _ : Fin e => false) ≠ y₁ := fun h => by
      have := congrFun h i₀
      simp [y₁] at this
    exact hne _ _ (hdiag _ _ hneq)

end Frame

section Contradiction

variable {e : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The line `χ_b(x) χ_{b'}(y)`. -/
def crossVec (β β' : Fin e → Bool) : (Fin e → Bool) × (Fin e → Bool) → ℂ :=
  fun p => ∏ i, (chi (β i) (p.1 i) * chi (β' i) (p.2 i))

/-- The line `χ_b(x) [y = x + s]`. -/
def parVec (β s : Fin e → Bool) : (Fin e → Bool) × (Fin e → Bool) → ℂ :=
  fun p => ∏ i, (chi (β i) (p.1 i) * (if p.2 i = xor (p.1 i) (s i) then 1 else 0))

/-- The diagonal space (coincident terminals). -/
def diagSub : Submodule ℂ ((Fin e → Bool) × (Fin e → Bool) → ℂ) where
  carrier := {M | ∀ p : (Fin e → Bool) × (Fin e → Bool), p.1 ≠ p.2 → M p = 0}
  add_mem' := fun ha hb p hp => by simp [ha p hp, hb p hp]
  zero_mem' := fun p _ => rfl
  smul_mem' := fun c M hM p hp => by simp [hM p hp]

/-- The finitely many lines and the diagonal space of Corollary 29.8 and Lemma 29.9. -/
def pumpLines : ((Fin e → Bool) × (Fin e → Bool)) ⊕ ((Fin e → Bool) × (Fin e → Bool)) ⊕ Unit →
    Submodule ℂ ((Fin e → Bool) × (Fin e → Bool) → ℂ)
  | .inl b => ℂ ∙ crossVec b.1 b.2
  | .inr (.inl b) => ℂ ∙ parVec b.1 b.2
  | .inr (.inr _) => diagSub

/-- On a line or in the diagonal space, in the form of `ThreadedSlices.cross_lines` and
`parallel_lines`. -/
def OnPumpLines (M : (Fin e → Bool) × (Fin e → Bool) → ℂ) : Prop :=
  (∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
      M (x, y) = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
    (∃ (c : ℂ) (β s : Fin e → Bool), ∀ x y,
      M (x, y) = c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0))) ∨
    ∀ x y, x ≠ y → M (x, y) = 0

/-- A table lies on the pump lines exactly when it lies on one of them. -/
theorem onPumpLines_iff (M : (Fin e → Bool) × (Fin e → Bool) → ℂ) :
    OnPumpLines M ↔ ∃ k, M ∈ pumpLines k := by
  constructor
  · rintro (⟨c, β, β', h⟩ | ⟨c, β, s, h⟩ | h)
    · refine ⟨.inl (β, β'), Submodule.mem_span_singleton.mpr ⟨c, funext fun p => ?_⟩⟩
      rw [h p.1 p.2]; rfl
    · refine ⟨.inr (.inl (β, s)), Submodule.mem_span_singleton.mpr ⟨c, funext fun p => ?_⟩⟩
      rw [h p.1 p.2]; rfl
    · exact ⟨.inr (.inr ()), fun p hp => h p.1 p.2 hp⟩
  · rintro ⟨(b | b | _), hk⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hk
      exact Or.inl ⟨c, b.1, b.2, fun x y => by rw [← hc]; rfl⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hk
      exact Or.inr (Or.inl ⟨c, b.1, b.2, fun x y => by rw [← hc]; rfl⟩)
    · exact Or.inr (Or.inr fun x y hxy => hk (x, y) hxy)

/-- **(Lemma 29.9), the contradiction.** If the compression at the fixed block
puts every actual table on the lines of Lemma 29.9 or in the diagonal space,
no point of the polynomial closure compresses to a nonzero multiple of the
frame `⊗ W(ρ_i)` with `0 < ρ_i < 1` and `e ≥ 1`. -/
theorem not_frame_of_onPumpLines (comp : (ι → ℂ) →ₗ[ℂ] ((Fin e → Bool) × (Fin e → Bool) → ℂ))
    {A : Set (ι → ℂ)} (hA : ∀ G ∈ A, OnPumpLines (comp G))
    {R : ι → ℂ} (hR : R ∈ SymPlGH.polynomialClosure A) (i₀ : Fin e) {ρ : Fin e → ℝ}
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1) {a : ℂ} (ha : a ≠ 0)
    (hRc : ∀ x y, comp R (x, y) = a * (frameTable ρ x y : ℂ)) : False := by
  obtain ⟨k, hk⟩ := mem_union_of_mem_polynomialClosure comp pumpLines
    (fun G hG => (onPumpLines_iff _).mp (hA G hG)) hR
  have hon := (onPumpLines_iff _).mpr ⟨k, hk⟩
  obtain ⟨h1, h2, h3⟩ := frame_not_on_lines i₀ hρ ha (fun x y => comp R (x, y)) hRc
  rcases hon with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

end Contradiction

end SymPlGH.Hardness.Sorted
