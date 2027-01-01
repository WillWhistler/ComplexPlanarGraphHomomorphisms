module

public import SymPlGH.Paper.OrderEight.PlanarValuesRows
public import SymPlGH.Paper.AllGraphs.ComplexHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixScalarAnswerProgram
public import SymPlGH.Bridge.GraphMatrixAdaptiveComponentHardnessTransfer

/-!
# Matrices with the values of the matrix of order eight on plane multigraphs, on all graphs

Parts (b) and (c) of Lemma 46.4 of the paper. Let `N` be a symmetric complex matrix with
`Z_N(G) = Z_C(G)` for every plane multigraph `G`, `C` the matrix of order eight.

(b) The problem of `N` on all graphs, loops and parallel edges allowed, is hard under adaptive
exact reductions, over every exact presentation of its entries; and its entries have an exact
presentation over `ℚ(i)`.

(c) `N` is not a tensor product of symmetric matrices each of which has order two or a problem on
all graphs that is not hard in this sense.

A complex matrix is *hard on all graphs* if every exact presentation of its entries, a matrix over
a presented field with an embedding into `ℂ` that maps it to the given one, has a problem that is
hard under adaptive exact reductions. By part (a), `N` is a symmetric Hadamard matrix with entries
in `{±1, ±i}`. If the problem of a symmetric Hadamard matrix with fourth-root-of-unity entries is
not hard, the rows of its normalised matrix are closed under products (the hardness theorem for
such matrices). Each factor of a tensor product as in (c) is a nonzero multiple of such a matrix,
or has order two, and in both cases its normalised rows are closed; so are those of `N`, the
normalised matrix of a tensor product being the tensor product of the normalised matrices. But a
matrix with the values of `C` on plane multigraphs has no normalised rows closed under products.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.AllGraphs
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- A complex matrix is **hard on all graphs** if every exact presentation of its entries has a
problem on all graphs, loops and parallel edges allowed, that is hard under adaptive exact
reductions. -/
def IsAllGraphsHard {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (P : Presentation m) (M : Matrix (Fin m) (Fin m) P.K) (φ : P.K →+* ℂ),
    (∀ i j, φ (M i j) = X i j) → GraphMatrixStructuredTuringHard P M

/-- Hardness passes to a nonzero multiple of the matrix. -/
theorem graphMatrixStructuredTuringHard_mul_left {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) {κ : P.K} (hκ : κ ≠ 0) (h : GraphMatrixStructuredTuringHard P M) :
    GraphMatrixStructuredTuringHard P (fun i j => κ * M i j) := by
  have h' : GraphMatrixStructuredTuringHard P (fun i j => κ⁻¹ * (κ * M i j)) := by
    have : (fun i j => κ⁻¹ * (κ * M i j)) = M := by
      funext i j
      rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [this]
    exact h
  intro problem
  obtain ⟨outer⟩ := h' problem
  exact ⟨outer.compOfOracleOutputSize
    (scaledGraphMatrixStructuredFiniteQuery P (fun i j => κ * M i j) κ⁻¹) []
    (graphMatrixValue_polynomialOutputSize P _)⟩

theorem rowNormalised_map {K : Type} [Field K] (φ : K →+* ℂ) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (o x y : Fin m) :
    φ (normalisedAt M o x y) = rowNormalised (fun i j => φ (M i j)) o x y := by
  simp [normalisedAt, rowNormalised, map_div₀]

/-- The normalised matrix does not change under a nonzero multiple. -/
theorem rowNormalised_mul_left {C : Type} (N : Matrix C C ℂ) {κ : ℂ} (hκ : κ ≠ 0) (o x y : C) :
    rowNormalised (fun i j => κ * N i j) o x y = rowNormalised N o x y := by
  unfold rowNormalised
  by_cases h : N x o * N o y = 0
  · rcases mul_eq_zero.mp h with h | h <;> simp [h]
  · field_simp

/-- **The hardness criterion, contrapositive.** A symmetric complex matrix whose entries are
fourth roots of unity times a nonzero scalar, whose rows are orthogonal, and whose problem on all
graphs is not hard, has normalised rows closed under products. -/
theorem rowsClosed_of_not_isAllGraphsHard {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (hsymm : ∀ a b, X a b = X b a) (o : Fin m) (hne : X o o ≠ 0)
    (hroot : ∀ a b, (X a b / X o o) ^ 4 = 1)
    (horth : ∀ a b, a ≠ b → ∑ c, X a c * starRingEnd ℂ (X b c) = 0)
    (hnot : ¬ IsAllGraphsHard X) : RowsClosed X o := by
  unfold IsAllGraphsHard at hnot
  push Not at hnot
  obtain ⟨P, M, φ, hφ, hhard⟩ := hnot
  have hinj : Function.Injective φ := φ.injective
  have hκ : M o o ≠ 0 := by
    intro h0; apply hne; rw [← hφ, h0, map_zero]
  set M' : Matrix (Fin m) (Fin m) P.K := fun i j => (M o o)⁻¹ * M i j with hM'
  have hφ' : ∀ i j, φ (M' i j) = X i j / X o o := by
    intro i j
    simp only [hM', map_mul, map_inv₀, hφ]
    ring
  have hnot' : ¬ GraphMatrixStructuredTuringHard P M' := by
    intro h'
    apply hhard
    have := graphMatrixStructuredTuringHard_mul_left P M' hκ h'
    have heq : (fun i j => M o o * M' i j) = M := by
      funext i j
      simp only [hM']
      rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
    rwa [heq] at this
  by_contra hcl
  apply hnot'
  have hX'4 : ∀ a b, (X a b / X o o) ^ 4 = 1 := hroot
  refine fourthRootHadamard_graphMatrixHard_of_normalised P M' ?_ ?_ ?_ ?_
  · intro a b
    apply hinj
    rw [hφ', hφ', hsymm]
  · intro a b
    apply hinj
    rw [map_pow, hφ', map_one, hroot]
  · intro a b
    apply hinj
    rw [map_sum]
    simp only [map_mul, map_pow, hφ']
    rw [apply_ite φ, map_natCast, map_zero]
    split_ifs with hab
    · subst hab
      simp only [← pow_succ', hX'4, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    · have hconj : ∀ c, (X b c / X o o) ^ 3 = starRingEnd ℂ (X b c / X o o) := fun c =>
        (conj_eq_pow_three (hX'4 b c)).symm
      simp only [hconj]
      have hsum := horth a b hab
      have : ∑ c, X a c / X o o * starRingEnd ℂ (X b c / X o o) =
          (X o o * starRingEnd ℂ (X o o))⁻¹ * ∑ c, X a c * starRingEnd ℂ (X b c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_div₀]
        have : starRingEnd ℂ (X o o) ≠ 0 := (map_ne_zero _).mpr hne
        field_simp
      rw [this, hsum, mul_zero]
  · unfold RowsClosed at hcl
    push Not at hcl
    obtain ⟨u, v, huv⟩ := hcl
    refine ⟨o, u, v, fun w hw => ?_⟩
    obtain ⟨c, hc⟩ := huv w
    apply hc
    have := congrArg φ (congrFun hw c)
    simp only [map_mul, rowNormalised_map] at this
    have hM'X : (fun i j => φ (M' i j)) = fun i j => (X o o)⁻¹ * X i j := by
      funext i j; rw [hφ']; ring
    rw [hM'X, rowNormalised_mul_left X (inv_ne_zero hne), rowNormalised_mul_left X
      (inv_ne_zero hne), rowNormalised_mul_left X (inv_ne_zero hne)] at this
    exact this

/-- **A matrix of order two has closed normalised rows**: for a complex matrix of order two
whose entries are fourth roots of unity times a nonzero scalar and whose rows are orthogonal, the
normalised rows are `(1, 1)` and `(1, -1)`. -/
theorem rowsClosed_of_card_two {T : Type} [Fintype T] [DecidableEq T] (hT : Fintype.card T = 2)
    (X : Matrix T T ℂ) (o : T) (hne : X o o ≠ 0) (hroot : ∀ a b, (X a b / X o o) ^ 4 = 1)
    (horth : ∀ a b, a ≠ b → ∑ c, X a c * starRingEnd ℂ (X b c) = 0) : RowsClosed X o := by
  obtain ⟨p, hp⟩ : ∃ p, p ≠ o := by
    by_contra hcon
    push Not at hcon
    have : Fintype.card T ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hcon a, hcon b]
    omega
  have huniv : (Finset.univ : Finset T) = {o, p} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hp.symm, hT]
  have hcases : ∀ a, a = o ∨ a = p := by
    intro a
    have := Finset.mem_univ a
    rw [huniv] at this
    simpa using this
  set X' : Matrix T T ℂ := fun a b => X a b / X o o with hX'
  have hX : ∀ a b, X a b = X o o * X' a b := by
    intro a b; simp only [hX']; field_simp
  have hne' : ∀ a b, X' a b ≠ 0 := by
    intro a b h0
    have := hroot a b
    rw [show X a b / X o o = X' a b from rfl, h0, zero_pow (by norm_num)] at this
    exact zero_ne_one this
  have hoo : X' o o = 1 := div_self hne
  -- `X'(p,p) = -X'(o,p) X'(p,o)`
  have hpp : X' p p = -(X' o p * X' p o) := by
    have h := horth o p hp.symm
    rw [huniv, Finset.sum_pair hp.symm] at h
    have c1 : starRingEnd ℂ (X' p o) = X' p o ^ 3 := conj_eq_pow_three (hroot p o)
    have c2 : starRingEnd ℂ (X' p p) = X' p p ^ 3 := conj_eq_pow_three (hroot p p)
    rw [hX p o, hX o p, hX p p, map_mul, map_mul, c1, c2] at h
    have h' : X o o * starRingEnd ℂ (X o o) *
        (X' p o ^ 3 + X' o p * X' p p ^ 3) = 0 := by
      linear_combination h
    have hk : X o o * starRingEnd ℂ (X o o) ≠ 0 := mul_ne_zero hne ((map_ne_zero _).mpr hne)
    have h'' := (mul_eq_zero.mp h').resolve_left hk
    have h4po := hroot p o
    have h4pp := hroot p p
    change X' p o ^ 4 = 1 at h4po
    change X' p p ^ 4 = 1 at h4pp
    linear_combination (X' p o * X' p p) * h'' - X' p p * h4po - X' o p * X' p o * h4pp
  have hF : ∀ a c, rowNormalised X o a c = if a = p ∧ c = p then -1 else 1 := by
    intro a c
    have hXf : X = fun a b => X o o * X' a b := funext fun a => funext fun b => hX a b
    have hF' : rowNormalised X o a c = X' a c * X' o o / (X' a o * X' o c) := by
      rw [hXf, rowNormalised_mul_left _ hne]
      rfl
    rw [hF']
    rcases hcases a with ha | ha <;> rcases hcases c with hc | hc <;> rw [ha, hc]
    · simp [hp.symm, hoo]
    · simp [hp.symm, hoo, div_self (hne' o p)]
    · simp [hp.symm, hoo, div_self (hne' p o)]
    · simp only [and_self, ite_true, hoo, mul_one]
      rw [hpp, neg_div, mul_comm (X' o p), div_self (mul_ne_zero (hne' p o) (hne' o p))]
  intro u v
  refine ⟨if u = v then o else p, fun c => ?_⟩
  simp only [hF]
  rcases hcases u with hu | hu <;> rcases hcases v with hv | hv <;>
    rcases hcases c with hc | hc <;> simp [hu, hv, hc, hp, hp.symm]

section Main

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The orthogonality of the rows of a matrix with the planar values of `C`. -/
theorem orthogonal_of_hasPlanarValuesOf {N : Matrix C C ℂ} (hN : N.IsSymm)
    (h : HasPlanarValuesOf N orderEightComplex) (x y : C) :
    ∑ c, N x c * starRingEnd ℂ (N y c) = if x = y then 8 else 0 := by
  have := congrFun (congrFun (mul_conjTranspose_of_hasPlanarValuesOf hN h) x) y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
  simp only [Matrix.conjTranspose_apply] at this
  simp only [starRingEnd_apply]
  rw [this]
  split_ifs <;> simp

/-- **Lemma 46.4(b)**: the problem on all graphs of a symmetric complex matrix with the values of
the matrix of order eight on every plane multigraph is hard, over every exact presentation of its
entries (numbered by any bijection of its colours with `Fin 8`). -/
theorem isAllGraphsHard_of_hasPlanarValuesOf_orderEight (N : Matrix C C ℂ) (hN : N.IsSymm)
    (h : HasPlanarValuesOf N orderEightComplex) (e : C ≃ Fin 8) :
    IsAllGraphsHard (fun i j => N (e.symm i) (e.symm j)) := by
  have hroot := pow_four_eq_one_of_hasPlanarValuesOf h
  have hne : N (e.symm 0) (e.symm 0) ≠ 0 := ne_zero_of_pow_four hroot _ _
  by_contra hnot
  have hcl := rowsClosed_of_not_isAllGraphsHard (fun i j => N (e.symm i) (e.symm j))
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

/-- The field `ℚ(i)` as an exact presentation for graph problems, with no palette. -/
noncomputable def gaussianGraphPresentation (n : ℕ) : Presentation n where
  K := GaussianRat
  dimension := gaussianField.dimension
  coordinates := gaussianField.coordinates
  intoQbar := gaussianField.intoQbar
  palette := { left := [], right := [] }

/-- **Lemma 46.4(b), over `ℚ(i)`**: the entries of a symmetric complex matrix with the values
of the matrix of order eight on every plane multigraph have an exact presentation over `ℚ(i)`,
and its problem on all graphs is hard in that presentation. -/
theorem exists_gaussian_graphMatrixHard_of_hasPlanarValuesOf_orderEight (N : Matrix C C ℂ)
    (hN : N.IsSymm) (h : HasPlanarValuesOf N orderEightComplex) (e : C ≃ Fin 8) :
    ∃ M : Matrix (Fin 8) (Fin 8) GaussianRat,
      (∀ i j, toComplex (M i j) = N (e.symm i) (e.symm j)) ∧
        GraphMatrixStructuredTuringHard (gaussianGraphPresentation 8) M := by
  have hent := (hadamard_of_hasPlanarValuesOf_orderEight N hN h).2.1
  have hpre : ∀ z : ℂ, (z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I) →
      ∃ q : GaussianRat, toComplex q = z := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨gaussI, toComplex_gaussI⟩
    · exact ⟨-gaussI, by rw [map_neg, toComplex_gaussI]⟩
  choose q hq using fun i j => hpre _ (hent (e.symm i) (e.symm j))
  exact ⟨q, hq, isAllGraphsHard_of_hasPlanarValuesOf_orderEight N hN h e
    (gaussianGraphPresentation 8) q toComplex.toRingHom hq⟩

/-- **Lemma 46.4(c)**: a symmetric complex matrix with the values of the matrix of order eight on
every plane multigraph is not a tensor product of symmetric matrices each of which has order two
or a problem on all graphs that is not hard. The tensor product is given by a bijection `e` of the
colours with the tuples of colours of the factors `X j`, `j < s`, with
`N(x, y) = ∏ⱼ Xⱼ(e(x)ⱼ, e(y)ⱼ)`. -/
theorem not_tensorProduct_of_hasPlanarValuesOf_orderEight (N : Matrix C C ℂ) (hN : N.IsSymm)
    (h : HasPlanarValuesOf N orderEightComplex) {s : ℕ} (m : Fin s → ℕ)
    (X : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ) (hX : ∀ j, (X j).IsSymm)
    (hfac : ∀ j, m j = 2 ∨ ¬ IsAllGraphsHard (X j)) (e : C ≃ ∀ j, Fin (m j))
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
    · exact rowsClosed_of_not_isAllGraphsHard (X j) (fun a b => ((hX j).apply a b).symm) (z j)
        (hXne j _ _) (hratio j) (horth j) hnot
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

end Main

end SymPlGH.Paper.OrderEight
