module

public import SymPlGH.Paper.LiftingGadgetsAttach
public import SymPlGH.Paper.TypeGivesConditionF
public import SymPlGH.Paper.SectionsPrinted

/-!
# Equality paths and new vertices at the level of twin classes, for a bipartite block

For a twinned Hadamard block `T` with a period `N`:

* `sideMoment_of_period_dvd`: a moment at a degree divisible by `N` is the number of colours of
  a class of the side.
* `sum_readSides_pow_pred`: an equality path through a middle vertex of the other side, an edge and
  a conjugate edge (`N - 1` parallel edges), has the class value `|class| [c = b]`.
* `sidedRootValue_thetaGraph`: a new vertex joined to the root by `d ≥ 1` equality paths, with the
  moment of its degree, contributes `(m t')^d μ_b(d)` at the class `b` of the root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

theorem readSides_comm {q : ℕ} (M : Matrix (Fin q) (Fin q) Qbar) (s s' : Fin 2) (a b : Fin q) :
    readSides M s' s b a = readSides M s s' a b := by
  unfold readSides
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨s', rfl⟩ with rfl | rfl <;> simp

theorem swapSide_ne (s : Fin 2) : swapSide s ≠ s := by
  unfold swapSide; split_ifs with h <;> omega

theorem readSides_swapSide {q : ℕ} (M : Matrix (Fin q) (Fin q) Qbar) (s : Fin 2) (a b : Fin q) :
    readSides M s (swapSide s) a b = if s = 0 then M a b else M b a := by
  unfold readSides swapSide
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> simp

/-- The columns of a Butson Hadamard matrix are orthogonal. -/
theorem IsButsonHadamard.columns {m : ℕ} {H : Matrix (Fin m) (Fin m) Qbar} (h : IsButsonHadamard H)
    (a b : Fin m) : ∑ k, (H k a)⁻¹ * H k b = if a = b then (m : Qbar) else 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact a.elim0
  have mne : (m : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let K : Matrix (Fin m) (Fin m) Qbar := Matrix.of fun i j => (H j i)⁻¹ / m
  have hK : H * K = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have e := h.2 i j
    simp only [K, Matrix.of_apply]
    have : ∑ k, H i k * ((H j k)⁻¹ / m) = (∑ k, H i k * (H j k)⁻¹) / m := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, e]
    split_ifs <;> simp [mne]
  have hK' : K * H = 1 := mul_eq_one_comm.mp hK
  have e := congrFun (congrFun hK' a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [K, Matrix.of_apply] at e
  have : ∑ k, (H k a)⁻¹ * H k b = m * ∑ k, (H k a)⁻¹ / m * H k b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by field_simp
  rw [this, e]
  split_ifs <;> simp

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **A moment at a degree divisible by a period** is the number of colours of a class. -/
theorem sideMoment_of_period_dvd {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (s : Fin 2) (a : Fin T.order) {d : ℕ}
    (hd : ℓ ∣ d) : T.sideMoment s a d = T.sideSize s := by
  obtain ⟨k, rfl⟩ := hd
  have hrow : ∀ x, T.rowPhase x ^ (ℓ * k) = 1 := fun x => by
    rw [pow_mul, hℓ.rowPhase_pow, one_pow]
  have hcol : ∀ y, T.colPhase y ^ (ℓ * k) = 1 := fun y => by
    rw [pow_mul, hℓ.colPhase_pow, one_pow]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have card0 : (Finset.univ.filter fun x => T.rowClass x = a).card = T.rowSize := by
    rw [← T.rowClass_card a, Fintype.card_subtype]
  have card1 : (Finset.univ.filter fun y => T.colClass y = a).card = T.colSize := by
    rw [← T.colClass_card a, Fintype.card_subtype]
  unfold sideMoment sideSize
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
  · simp only [colourClass_inl, colourClass_inr, shoreOf_inl', shoreOf_inr', colourPhase,
      Sum.elim_inl, Sum.elim_inr, hrow, hcol, ite_true, h10, ite_false, mul_one,
      ite_self, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_filter, Finset.sum_const, card0, nsmul_eq_mul, mul_one]
  · simp only [colourClass_inl, colourClass_inr, shoreOf_inl', shoreOf_inr', colourPhase,
      Sum.elim_inl, Sum.elim_inr, hrow, hcol, ite_true, h10.symm, ite_false, mul_one,
      ite_self, Finset.sum_const_zero, zero_add, ite_eq_right h10]
    rw [← Finset.sum_filter, Finset.sum_const, card1, nsmul_eq_mul, mul_one]

/-- **The equality path on twin classes**: through a middle vertex of the other side, with an
edge at `c` and `N - 1` parallel edges at `b`, the sum over the class of the middle vertex is
`m [c = b]`. -/
theorem sum_readSides_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (s : Fin 2) (c b : Fin T.order) :
    ∑ k, readSides T.core s (swapSide s) c k * readSides T.core s (swapSide s) b k ^ (ℓ - 1) =
      if c = b then (T.order : Qbar) else 0 := by
  simp only [readSides_swapSide]
  by_cases hs : s = 0
  · simp only [hs, ite_true, hℓ.core_pow_pred]
    exact T.core_hadamard.2 c b
  · simp only [hs, ite_false, hℓ.core_pow_pred]
    have e := T.core_hadamard.columns b c
    rw [Finset.sum_congr rfl fun k _ => mul_comm (T.core k c) _, e]
    by_cases h : c = b
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The sides of the vertices of `thetaGraph`: the new vertex on the side `s`, the middle vertices
on the other side. -/
def thetaSort (s : Fin 2) {d : ℕ} : Unit ⊕ Fin d → Fin 2 := Sum.elim (fun _ => s) (fun _ => swapSide s)

/-- The moments at the degrees of the vertices of `thetaGraph d N`. -/
def thetaWeights (s : Fin 2) (d N : ℕ) : Unit ⊕ Fin d → Fin T.order → Qbar :=
  Sum.elim (fun _ a => T.sideMoment s a d) (fun _ a => T.sideMoment (swapSide s) a (1 + (N - 1)))

/-- **A new vertex with `d ≥ 1` equality paths to the root**, with the moments of their degrees as
weights, contributes `(m t')^d μ_b(d)` at the class `b` of the root, `t'` the size of a class of the
other side. -/
theorem sidedRootValue_thetaGraph {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (s : Fin 2) {d : ℕ} (hd : 1 ≤ d)
    (b : Fin T.order) :
    sidedRootValue T.core (thetaGraph d ℓ) s (thetaSort s) (T.thetaWeights s d ℓ) b =
      ((T.sideSize (swapSide s) : Qbar) * T.order) ^ d * T.sideMoment s b d := by
  have neutral : ∀ a, T.sideMoment (swapSide s) a (1 + (ℓ - 1)) = T.sideSize (swapSide s) := fun a =>
    T.sideMoment_of_period_dvd hℓ _ a ⟨1, by have := hℓ.pos; omega⟩
  unfold sidedRootValue
  rw [sum_sumArrow_split (iV := inferInstance) (iW := inferInstance)]
  simp only [Fintype.prod_sum_type, thetaWeights, Sum.elim_inl, Sum.elim_inr, neutral,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, thetaGraph, thetaSort,
    Fintype.prod_prod_type]
  have perx : ∀ x : Unit → Fin T.order,
      ∑ g : Fin d → Fin T.order, (∏ a₁, T.sideMoment s (x a₁) d) *
          (T.sideSize (swapSide s) : Qbar) ^ d *
          ((∏ k, readSides T.core s (swapSide s) (x ()) (g k)) *
            ∏ k, readSides T.core (swapSide s) s (g k) b ^ (ℓ - 1)) =
        T.sideMoment s (x ()) d * (T.sideSize (swapSide s) : Qbar) ^ d *
          (if x () = b then (T.order : Qbar) else 0) ^ d := by
    intro x
    rw [← Finset.mul_sum, Fintype.prod_unique]
    congr 1
    have e : ∀ g : Fin d → Fin T.order,
        (∏ k, readSides T.core s (swapSide s) (x ()) (g k)) *
            ∏ k, readSides T.core (swapSide s) s (g k) b ^ (ℓ - 1) =
          ∏ k, (readSides T.core s (swapSide s) (x ()) (g k) *
            readSides T.core s (swapSide s) b (g k) ^ (ℓ - 1)) := fun g => by
      rw [Finset.prod_mul_distrib]
      simp only [readSides_comm]
    simp only [e]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (m : Fin T.order) =>
      readSides T.core s (swapSide s) (x ()) m * readSides T.core s (swapSide s) b m ^ (ℓ - 1))]
    simp only [T.sum_readSides_pow_pred hℓ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [perx]
  let G : Fin T.order → Qbar := fun c => T.sideMoment s c d * (T.sideSize (swapSide s) : Qbar) ^ d *
      (if c = b then (T.order : Qbar) else 0) ^ d
  refine (Fintype.sum_equiv (Equiv.funUnique Unit (Fin T.order))
    (fun x : Unit → Fin T.order => G (x ())) G (fun x => rfl)).trans ?_
  rw [Finset.sum_eq_single b]
  · simp only [G, ite_true]; ring
  · intro c _ hc
    simp only [G, hc, ite_false, zero_pow (by omega : d ≠ 0), mul_zero]
  · simp

end TwinnedHadamardBlock

end SymPlGH.Paper
