module

public import SymPlGH.Paper.OrderEight.PlanarValuesAllGraphs

/-!
# Lemma 46.6: matrices with the planar values of `C₈`

Let `N` be a symmetric matrix with complex entries that has the value of `C₈` on every plane
multigraph.

* (a) `N` is a symmetric Hadamard matrix of order eight with entries in `{±1, ±i}`.
* (b) The problem of `N` on all graphs is hard.
* (c) `N` is not a tensor product of symmetric matrices each of which has order two or a problem
  on all graphs that is not hard.

The factors in (c) are complex matrices. The values of a nonzero multiple `κ X` of a matrix `X`
are `κ^|E|` times those of `X`, so the two have one problem; a complex matrix is read as hard on
all graphs when every nonzero multiple of it is hard in every exact presentation of its entries
(`IsAllGraphsHardUpToScalar`). A factor `t A` with `t` transcendental and the problem of `A` not
hard therefore counts as not hard, as in the proof of the paper, where each factor is a scalar
multiple of a symmetric Hadamard matrix with fourth-root-of-unity entries. For a matrix with a
presentation, not being hard in its own presentations implies not being hard in this sense, and
hardness in this sense implies hardness in its own presentations, so (b) and (c) here contain the
statements in which every factor is read in its own presentations.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.AllGraphs
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Paper.OrderEight

/-- A complex matrix is **hard on all graphs, up to a scalar**, if every nonzero multiple of it
is hard on all graphs in every exact presentation of its entries. -/
def IsAllGraphsHardUpToScalar {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ κ : ℂ, κ ≠ 0 → IsAllGraphsHard (fun i j => κ * X i j)

theorem IsAllGraphsHardUpToScalar.isAllGraphsHard {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAllGraphsHardUpToScalar X) : IsAllGraphsHard X := by
  have := h 1 one_ne_zero
  simp only [one_mul] at this
  exact this

theorem not_isAllGraphsHardUpToScalar_of_not_isAllGraphsHard {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℂ} (h : ¬ IsAllGraphsHard X) : ¬ IsAllGraphsHardUpToScalar X :=
  fun h' => h h'.isAllGraphsHard

/-- **The hardness criterion, contrapositive, up to a scalar.** A symmetric complex matrix whose
entries are fourth roots of unity times a nonzero scalar, whose rows are orthogonal, and whose
problem on all graphs is not hard up to a scalar, has normalised rows closed under products. -/
theorem rowsClosed_of_not_isAllGraphsHardUpToScalar {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (hsymm : ∀ a b, X a b = X b a) (o : Fin m) (hne : X o o ≠ 0)
    (hroot : ∀ a b, (X a b / X o o) ^ 4 = 1)
    (horth : ∀ a b, a ≠ b → ∑ c, X a c * starRingEnd ℂ (X b c) = 0)
    (hnot : ¬ IsAllGraphsHardUpToScalar X) : RowsClosed X o := by
  unfold IsAllGraphsHardUpToScalar at hnot
  push Not at hnot
  obtain ⟨κ, hκ, hnot⟩ := hnot
  have hcl := rowsClosed_of_not_isAllGraphsHard (fun i j => κ * X i j)
    (fun a b => by rw [hsymm]) o (mul_ne_zero hκ hne)
    (fun a b => by rw [mul_div_mul_left _ _ hκ]; exact hroot a b)
    (fun a b hab => by
      have : ∑ c, κ * X a c * starRingEnd ℂ (κ * X b c) =
          (κ * starRingEnd ℂ κ) * ∑ c, X a c * starRingEnd ℂ (X b c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul]
        ring
      rw [this, horth a b hab, mul_zero])
    hnot
  intro u v
  obtain ⟨w, hw⟩ := hcl u v
  refine ⟨w, fun c => ?_⟩
  have := hw c
  rw [rowNormalised_mul_left X hκ, rowNormalised_mul_left X hκ,
    rowNormalised_mul_left X hκ] at this
  exact this

section Main

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Part (b) up to a scalar: every nonzero multiple of a symmetric complex matrix with the values
of `C₈` on every plane multigraph is hard on all graphs, over every exact presentation. -/
theorem isAllGraphsHardUpToScalar_of_hasPlanarValuesOf_orderEight (N : Matrix C C ℂ)
    (hN : N.IsSymm) (h : HasPlanarValuesOf N orderEightComplex) (e : C ≃ Fin 8) :
    IsAllGraphsHardUpToScalar (fun i j => N (e.symm i) (e.symm j)) := by
  have hroot := pow_four_eq_one_of_hasPlanarValuesOf h
  have hne : N (e.symm 0) (e.symm 0) ≠ 0 := ne_zero_of_pow_four hroot _ _
  by_contra hnot
  have hcl := rowsClosed_of_not_isAllGraphsHardUpToScalar (fun i j => N (e.symm i) (e.symm j))
    (fun a b => (hN.apply _ _).symm) 0 hne
    (fun a b => by rw [div_pow, hroot, hroot, div_one])
    (fun a b hab => by
      rw [e.symm.sum_comp (fun c => N (e.symm a) c * starRingEnd ℂ (N (e.symm b) c)),
        orthogonal_of_hasPlanarValuesOf hN h]
      simp [e.symm.injective.ne hab])
    hnot
  apply not_rowsClosed_of_hasPlanarValuesOf hN h (e.symm 0)
  intro u v
  obtain ⟨w, hw⟩ := hcl (e u) (e v)
  refine ⟨e.symm w, fun c => ?_⟩
  have := hw (e c)
  simp only [rowNormalised, Equiv.symm_apply_apply] at this ⊢
  exact this

/-- Part (c) with complex factors: a symmetric complex matrix with the values of `C₈` on every
plane multigraph is not a tensor product of symmetric complex matrices each of which has order
two or a problem on all graphs that is not hard up to a scalar. The tensor product is given by a
bijection `e` of the colours with the tuples of colours of the factors `X j`, `j < s`, with
`N(x, y) = ∏ⱼ Xⱼ(e(x)ⱼ, e(y)ⱼ)`. -/
theorem not_tensorProduct_upToScalar_of_hasPlanarValuesOf_orderEight (N : Matrix C C ℂ)
    (hN : N.IsSymm) (h : HasPlanarValuesOf N orderEightComplex) {s : ℕ} (m : Fin s → ℕ)
    (X : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) (hX : ∀ j, (X j).IsSymm)
    (hfac : ∀ j, m j = 2 ∨ ¬ IsAllGraphsHardUpToScalar (X j)) (e : C ≃ ∀ j, Fin (m j))
    (hprod : ∀ x y, N x y = ∏ j, X j (e x j) (e y j)) : False := by
  have hroot := pow_four_eq_one_of_hasPlanarValuesOf h
  have hNne := ne_zero_of_pow_four hroot
  have hcard := card_eq_eight_of_hasPlanarValuesOf h
  obtain ⟨o⟩ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  set z := e o with hz
  -- a factor read off `N` with the other coordinates at `z`
  have hupd : ∀ j (a b : Fin (m j)),
      N (e.symm (Function.update z j a)) (e.symm (Function.update z j b)) =
        X j a b * ∏ k ∈ Finset.univ.erase j, X k (z k) (z k) := by
    intro j a b
    rw [hprod, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
      Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hR : ∀ j, ∏ k ∈ Finset.univ.erase j, X k (z k) (z k) ≠ 0 := by
    intro j h0
    have := hupd j (z j) (z j)
    rw [h0, mul_zero] at this
    exact hNne _ _ this
  have hXne : ∀ j a b, X j a b ≠ 0 := by
    intro j a b h0
    have := hupd j a b
    rw [h0, zero_mul] at this
    exact hNne _ _ this
  have hratio : ∀ j a b, (X j a b / X j (z j) (z j)) ^ 4 = 1 := by
    intro j a b
    have h1 := hupd j a b
    have h2 := hupd j (z j) (z j)
    have hq : X j a b / X j (z j) (z j) =
        N (e.symm (Function.update z j a)) (e.symm (Function.update z j b)) /
          N (e.symm (Function.update z j (z j))) (e.symm (Function.update z j (z j))) := by
      rw [h1, h2, mul_div_mul_right _ _ (hR j)]
    rw [hq, div_pow, hroot, hroot, div_one]
  -- the rows of each factor are orthogonal
  have hgram : ∀ k (a : Fin (m k)), ∑ c, X k a c * starRingEnd ℂ (X k a c) ≠ 0 := by
    intro k a
    have hre : ∀ c, X k a c * starRingEnd ℂ (X k a c) = ((Complex.normSq (X k a c) : ℝ) : ℂ) :=
      fun c => Complex.mul_conj _
    simp only [hre]
    rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    apply ne_of_gt
    exact Finset.sum_pos' (fun c _ => Complex.normSq_nonneg _)
      ⟨a, Finset.mem_univ _, Complex.normSq_pos.mpr (hXne k a a)⟩
  have hNgram : ∀ x y : ∀ k, Fin (m k), ∑ w, N (e.symm x) w * starRingEnd ℂ (N (e.symm y) w) =
      ∏ k, ∑ c, X k (x k) c * starRingEnd ℂ (X k (y k) c) := by
    intro x y
    rw [Fintype.prod_sum, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hprod, hprod, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      map_prod, ← Finset.prod_mul_distrib]
  have horth : ∀ j (a b : Fin (m j)), a ≠ b →
      ∑ c, X j a c * starRingEnd ℂ (X j b c) = 0 := by
    intro j a b hab
    have hxy : e.symm (Function.update z j a) ≠ e.symm (Function.update z j b) := by
      intro heq
      have := congrFun (e.symm.injective heq) j
      simp only [Function.update_self] at this
      exact hab this
    have h0 := hNgram (Function.update z j a) (Function.update z j b)
    rw [orthogonal_of_hasPlanarValuesOf hN h,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)] at h0
    simp only [hxy, ↓reduceIte, Function.update_self] at h0
    have hrest : ∏ k ∈ Finset.univ.erase j,
        ∑ c, X k (Function.update z j a k) c * starRingEnd ℂ (X k (Function.update z j b k) c)
          ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      exact hgram k (z k)
    exact ((mul_eq_zero.mp h0.symm).resolve_right hrest)
  -- the normalised rows of each factor are closed
  have hcl : ∀ j, RowsClosed (X j) (z j) := by
    intro j
    rcases hfac j with h2 | hnot
    · exact rowsClosed_of_card_two (by rw [Fintype.card_fin, h2]) (X j) (z j) (hXne j _ _)
        (hratio j) (horth j)
    · exact rowsClosed_of_not_isAllGraphsHardUpToScalar (X j)
        (fun a b => ((hX j).apply a b).symm) (z j) (hXne j _ _) (hratio j) (horth j) hnot
  -- the normalised matrix of `N` is the tensor product of the normalised factors
  have hnorm : ∀ x y, rowNormalised N o x y =
      ∏ k, rowNormalised (X k) (z k) (e x k) (e y k) := by
    intro x y
    simp only [rowNormalised, hprod, hz, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  apply not_rowsClosed_of_hasPlanarValuesOf hN h o
  intro u v
  choose w hw using fun k => hcl k (e u k) (e v k)
  refine ⟨e.symm w, fun c => ?_⟩
  rw [hnorm, hnorm, hnorm, ← Finset.prod_mul_distrib, Equiv.apply_symm_apply]
  exact Finset.prod_congr rfl fun k _ => hw k (e c k)

/-- **Lemma 46.6 (matrices with the planar values of `C₈`).** Let `N` be a symmetric matrix with
complex entries that has the value of `C₈` on every plane multigraph.
(a) `N` is a symmetric Hadamard matrix of order eight with entries in `{±1, ±i}`.
(b) The problem of `N` on all graphs is hard, up to a scalar and over every exact presentation
(for any numbering of the colours by `Fin 8`); its entries have an exact presentation over
`ℚ(i)`, in which its problem is hard.
(c) `N` is not a tensor product of symmetric complex matrices each of which has order two or a
problem on all graphs that is not hard (up to a scalar). -/
theorem valuesOrderEight_printed (N : Matrix C C ℂ) (hN : N.IsSymm)
    (h : HasPlanarValuesOf N orderEightComplex) :
    (Fintype.card C = 8 ∧
      (∀ x y, N x y = 1 ∨ N x y = -1 ∨ N x y = Complex.I ∨ N x y = -Complex.I) ∧
      N * N.conjTranspose = (8 : ℂ) • 1) ∧
    (∀ e : C ≃ Fin 8,
      IsAllGraphsHardUpToScalar (fun i j => N (e.symm i) (e.symm j)) ∧
      ∃ M : Matrix (Fin 8) (Fin 8) GaussianRat,
        (∀ i j, toComplex (M i j) = N (e.symm i) (e.symm j)) ∧
          GraphMatrixStructuredTuringHard (gaussianGraphPresentation 8) M) ∧
    (∀ {s : ℕ} (m : Fin s → ℕ) (X : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ),
      (∀ j, (X j).IsSymm) → (∀ j, m j = 2 ∨ ¬ IsAllGraphsHardUpToScalar (X j)) →
      ∀ e : C ≃ ∀ j, Fin (m j), ¬ ∀ x y, N x y = ∏ j, X j (e x j) (e y j)) :=
  ⟨hadamard_of_hasPlanarValuesOf_orderEight N hN h,
    fun e => ⟨isAllGraphsHardUpToScalar_of_hasPlanarValuesOf_orderEight N hN h e,
      exists_gaussian_graphMatrixHard_of_hasPlanarValuesOf_orderEight N hN h e⟩,
    fun m X hX hfac e hprod =>
      not_tensorProduct_upToScalar_of_hasPlanarValuesOf_orderEight N hN h m X hX hfac e hprod⟩

end Main

end SymPlGH.Paper.PrintedForms
