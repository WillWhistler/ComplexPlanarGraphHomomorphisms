module

public import SymPlGH.Paper.LegsEncodingSided

/-!
# Lemma 6.5(i): neutral vertices

A vertex is neutral if its degree is a multiple of a period. Its moment is the
class size `t` on the left and `t'` on the right, at every index; in the
nonbipartite kind `t' = t`. And for a function of the colours of one side that
is constant on twin classes, the sum over the twins of a colour `x` is the
class size of that side times its value at `x`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators

/-- A sum over the twins of `x` of a function constant on twin classes. -/
theorem sum_twins_of_classConstant {D I : Type} [Fintype D] [DecidableEq I] (cls : D → I)
    (size : ℕ) (hsize : ∀ a, (Finset.univ.filter fun y => cls y = a).card = size)
    (g : D → Qbar) (hg : ∀ x y, cls x = cls y → g x = g y) (x : D) :
    ∑ y ∈ Finset.univ.filter (fun y => cls y = cls x), g y = size * g x := by
  rw [Finset.sum_congr rfl fun y hy => hg y x (Finset.mem_filter.mp hy).2, Finset.sum_const,
    hsize, nsmul_eq_mul]

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

/-- **Neutral vertices, nonbipartite kind.** At a period `ℓ`, the moment of a
vertex whose degree is a multiple of `ℓ` is `t` at every index; and for a
function `g` of the colours that is constant on twin classes, the sum of `g`
over the twins of a colour `x` is `t g(x)`. -/
theorem neutral_moment_and_twin_sum (T : TwinnedHadamard M) {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) :
    (∀ (a : Fin T.order) (d : ℕ), ℓ ∣ d → T.moment a d = T.twinSize) ∧
    ∀ g : Fin q → Qbar, (∀ x y, T.twinClass x = T.twinClass y → g x = g y) → ∀ x,
      ∑ y ∈ Finset.univ.filter (fun y => T.twinClass y = T.twinClass x), g y =
        T.twinSize * g x :=
  ⟨fun _ _ hd => hℓ.moment_of_dvd _ hd,
    fun g hg x => sum_twins_of_classConstant T.twinClass T.twinSize T.card_filter_twinClass g hg x⟩

end TwinnedHadamard

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar}

open scoped Classical in
theorem card_filter_rowClass (T : TwinnedHadamardBlock B) (a : Fin T.order) :
    (Finset.univ.filter fun x => T.rowClass x = a).card = T.rowSize := by
  rw [← T.rowClass_card a, Fintype.card_subtype]

open scoped Classical in
theorem card_filter_colClass (T : TwinnedHadamardBlock B) (a : Fin T.order) :
    (Finset.univ.filter fun y => T.colClass y = a).card = T.colSize := by
  rw [← T.colClass_card a, Fintype.card_subtype]

/-- The moments of a side at a multiple of a period. -/
theorem IsPeriod.sideMoment_of_dvd {T : TwinnedHadamardBlock B} {ℓ : ℕ} (hℓ : T.IsPeriod ℓ)
    (a : Fin T.order) {d : ℕ} (hd : ℓ ∣ d) :
    T.sideMoment 0 a d = T.rowSize ∧ T.sideMoment 1 a d = T.colSize := by
  classical
  obtain ⟨k, rfl⟩ := hd
  have hrow : ∀ x, T.rowPhase x ^ (ℓ * k) = 1 := fun x => by
    rw [pow_mul, hℓ.rowPhase_pow, one_pow]
  have hcol : ∀ y, T.colPhase y ^ (ℓ * k) = 1 := fun y => by
    rw [pow_mul, hℓ.colPhase_pow, one_pow]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold sideMoment
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [colourClass_inl, colourClass_inr, shoreOf_inl', shoreOf_inr', colourPhase,
    Sum.elim_inl, Sum.elim_inr, hrow, hcol, ite_true, h10, h10.symm, ite_false, mul_one,
    ite_self, Finset.sum_const_zero, add_zero, zero_add]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, card_filter_rowClass, card_filter_colClass, nsmul_eq_mul, mul_one]
  trivial

/-- **Neutral vertices, bipartite kind.** At a period `ℓ`, the moment of a
vertex whose degree is a multiple of `ℓ` is `t` on the left and `t'` on the
right, at every index; and for a function `g` of the left colours that is
constant on twin classes, the sum of `g` over the twins of a colour `x` is
`t g(x)`, and likewise on the right with `t'`. -/
theorem neutral_moment_and_twin_sum (T : TwinnedHadamardBlock B) {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) :
    (∀ (a : Fin T.order) (d : ℕ), ℓ ∣ d →
      T.sideMoment 0 a d = T.rowSize ∧ T.sideMoment 1 a d = T.colSize) ∧
    (∀ g : Fin l → Qbar, (∀ x x', T.rowClass x = T.rowClass x' → g x = g x') → ∀ x,
      ∑ x' ∈ Finset.univ.filter (fun x' => T.rowClass x' = T.rowClass x), g x' =
        T.rowSize * g x) ∧
    ∀ g : Fin r → Qbar, (∀ y y', T.colClass y = T.colClass y' → g y = g y') → ∀ y,
      ∑ y' ∈ Finset.univ.filter (fun y' => T.colClass y' = T.colClass y), g y' =
        T.colSize * g y := by
  classical
  exact ⟨fun a _ hd => hℓ.sideMoment_of_dvd a hd,
    fun g hg x => sum_twins_of_classConstant T.rowClass T.rowSize T.card_filter_rowClass g hg x,
    fun g hg y => sum_twins_of_classConstant T.colClass T.colSize T.card_filter_colClass g hg y⟩

end TwinnedHadamardBlock

/-- **Lemma 6.5(i) (neutral vertices).** The moment of a neutral vertex is `t`
on the left and `t'` on the right, at every index (in the nonbipartite kind
`t' = t`); and for a function of the colours of a side that is constant on
twin classes, the sum over the twins of a colour `x` is the class size of the
side times its value at `x`. -/
theorem neutral_vertices :
    (∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M) (ℓ : ℕ), T.IsPeriod ℓ →
      (∀ (a : Fin T.order) (d : ℕ), ℓ ∣ d → T.moment a d = T.twinSize) ∧
      ∀ g : Fin q → Qbar, (∀ x y, T.twinClass x = T.twinClass y → g x = g y) → ∀ x,
        ∑ y ∈ Finset.univ.filter (fun y => T.twinClass y = T.twinClass x), g y =
          T.twinSize * g x) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B) (ℓ : ℕ), T.IsPeriod ℓ →
      (∀ (a : Fin T.order) (d : ℕ), ℓ ∣ d →
        T.sideMoment 0 a d = T.rowSize ∧ T.sideMoment 1 a d = T.colSize) ∧
      (∀ g : Fin l → Qbar, (∀ x x', T.rowClass x = T.rowClass x' → g x = g x') → ∀ x,
        ∑ x' ∈ Finset.univ.filter (fun x' => T.rowClass x' = T.rowClass x), g x' =
          T.rowSize * g x) ∧
      ∀ g : Fin r → Qbar, (∀ y y', T.colClass y = T.colClass y' → g y = g y') → ∀ y,
        ∑ y' ∈ Finset.univ.filter (fun y' => T.colClass y' = T.colClass y), g y' =
          T.colSize * g y :=
  ⟨fun _ _ T _ hℓ => T.neutral_moment_and_twin_sum hℓ,
    fun _ _ _ T _ hℓ => T.neutral_moment_and_twin_sum hℓ⟩

end SymPlGH.Paper
