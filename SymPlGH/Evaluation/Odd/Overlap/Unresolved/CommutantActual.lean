module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AveragingActual
public import SymPlGH.Evaluation.Odd.Overlap.SignComplex

/-!
# The projection onto the graded commutant of an actual graded-simple subalgebra is actual

Theorem 15.22 (the map is self-adjoint, by replacing `v` by `v^*` in the trace
inner product, and on `X` the image is the graded commutant `V`).

Let `Q` be an actual orthogonal projection of the site onto a graded-simple graded unital
`*`-subalgebra `A`.

* `Q` splits into its even and odd parts `Q Π_e`, orthogonal projections onto the homogeneous
  parts of `A`, which give a homogeneous orthonormal basis of `A` (`exists_homBasis`).
* With it, `actOn (avgOp Q)` is the averaging `Algebra.Super.avgL` (`actOn_avgOp`). It
  maps into the graded commutant and is `(dim A / n)` times the identity there (`avgL_mem`,
  `avgL_mul_right`, `avg_of_mem`).
* `avgOp Q` is self-adjoint, because `Q` commutes with the adjoint of the site and is even
  (`avgOp_herm`).

So `(n / dim A) avgOp Q` is an actual orthogonal projection onto the graded commutant
(`commutant_projection`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-- The ring sign over `ℂ` is the graded sign. -/
alias sgn_eq_super := SymPlGH.Evaluation.Odd.Overlap.sgn_complex

/-- `actOn` determines the operator. -/
theorem actOn_injective {t : Fin S.types} {M N : SiteMatrix ℂ S [t] [t]}
    (h : ∀ m, actOn M m = actOn N m) : M = N := by
  ext ⟨⟨p, q⟩, u⟩ ⟨⟨r, s⟩, v⟩
  cases u; cases v
  have := congrFun (congrFun (h (Matrix.of fun a b => if a = r ∧ b = s then 1 else 0)) p) q
  simp only [actOn, Matrix.of_apply] at this
  rw [sum_word1, sum_word1, Finset.sum_eq_single (r, s), Finset.sum_eq_single (r, s)] at this
  · simpa using this
  all_goals first
    | (intro w _ hw
       have : ¬ (w.1 = r ∧ w.2 = s) := fun h' => hw (Prod.ext h'.1 h'.2)
       simp [this])
    | simp

/-- An actual tensor of the site word is even, entrywise. -/
theorem CActual.entry_even {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]}
    (hQ : Q ∈ CActual C [t] [t]) {y x : WordSiteIdx S [t]} (h : Q y x ≠ 0) :
    wordParity S y = wordParity S x := by
  have e := congrFun (congrFun (CActual.even C hQ) y) x
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [parityOp, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases two (wordParity S y) with hy | hy <;> rcases two (wordParity S x) with hx | hx <;>
    simp only [hy, hx] at e ⊢
  · exfalso; apply h
    have : Q y x * sgn ℂ 1 = sgn ℂ 0 * Q y x := e
    simp only [sgn, show (1 : ZMod 2) ≠ 0 by decide, ite_false, ite_true] at this
    linear_combination -this / 2
  · exfalso; apply h
    have : Q y x * sgn ℂ 0 = sgn ℂ 1 * Q y x := e
    simp only [sgn, show (1 : ZMod 2) ≠ 0 by decide, ite_false, ite_true] at this
    linear_combination this / 2
/-! ## Vectors and matrices of the site -/

/-- The vector of a matrix of the site. -/
def vecOf {t : Fin S.types} (m : SiteMat S t) : WordSiteIdx S [t] → ℂ := fun y => m y.1.1 y.1.2

/-- The matrix of a vectorized matrix is the matrix. -/
theorem matOf_vecOf {t : Fin S.types} (m : SiteMat S t) : matOf (vecOf m) = m := by
  ext a b; rfl

/-- Vectorizing the matrix of a vector returns the vector. -/
theorem vecOf_matOf {t : Fin S.types} (v : WordSiteIdx S [t] → ℂ) : vecOf (matOf v) = v := by
  funext ⟨⟨a, b⟩, u⟩; cases u; rfl

/-- The trace pairing of matrices is the inner product of their vectorizations. -/
theorem trace_eq_dot {t : Fin S.types} (m m' : SiteMat S t) :
    trace (mᴴ * m') = star (vecOf m) ⬝ᵥ vecOf m' := by
  rw [← trace_matOf, matOf_vecOf, matOf_vecOf]

/-- Reading as a matrix is linear. -/
theorem matOf_sum {t : Fin S.types} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (v : ι → WordSiteIdx S [t] → ℂ) : matOf (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • matOf (v i) := by
  ext a b; simp [matOf, Matrix.sum_apply, Finset.sum_apply]

/-- The action of a self-adjoint `Q` is self-adjoint for the trace pairing. -/
theorem trace_actOn_herm {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} (herm : Qᴴ = Q)
    (a x : SiteMat S t) : trace (aᴴ * actOn Q x) = trace ((actOn Q a)ᴴ * x) := by
  rw [show actOn Q x = matOf (Q *ᵥ vecOf x) from actOn_eq_matOf Q x,
    show actOn Q a = matOf (Q *ᵥ vecOf a) from actOn_eq_matOf Q a]
  conv_lhs => rw [← matOf_vecOf a]
  conv_rhs => rw [← matOf_vecOf x]
  rw [trace_matOf, trace_matOf, dotProduct_mulVec, star_mulVec, herm]

/-! ## The adjoint and the projection onto a `*`-closed subspace -/

/-- An orthogonal projection onto a subspace closed under the adjoint commutes with the adjoint. -/
theorem actOn_conjTranspose {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} {U : Submodule ℂ (SiteMat S t)}
    (hP : ProjectsOnto Q U) (hU : ∀ x ∈ U, xᴴ ∈ U) (x : SiteMat S t) :
    actOn Q xᴴ = (actOn Q x)ᴴ := by
  obtain ⟨idem, herm, into, fix⟩ := hP
  set u := actOn Q x with hu
  set w := x - u with hw
  have hxw : x = u + w := by rw [hw]; abel
  have perp : ∀ a ∈ U, trace (aᴴ * w) = 0 := by
    intro a ha
    rw [hw, Matrix.mul_sub, trace_sub, hu, trace_actOn_herm herm, fix a ha, sub_self]
  have perp' : ∀ a ∈ U, trace (aᴴ * wᴴ) = 0 := by
    intro a ha
    rw [← conjTranspose_mul, trace_conjTranspose, trace_mul_comm]
    have := perp aᴴ (hU a ha)
    rw [conjTranspose_conjTranspose] at this
    rw [this, star_zero]
  have hQw : actOn Q wᴴ = 0 := by
    set z := actOn Q wᴴ
    have hz : z ∈ U := into _
    have : trace (zᴴ * z) = 0 := by
      have e := trace_actOn_herm herm z wᴴ
      rw [fix z hz] at e
      exact e.trans (perp' z hz)
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp this
  rw [hxw, conjTranspose_add, actOn_add, hQw, add_zero, fix _ (hU u (into x))]

/-- Entrywise: `Q(E_{ab}, E_{cd}) = conj Q(E_{ba}, E_{dc})`. -/
theorem entry_star {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} {U : Submodule ℂ (SiteMat S t)}
    (hP : ProjectsOnto Q U) (hU : ∀ x ∈ U, xᴴ ∈ U) (a b c d : Fin (S.spin t)) :
    Q ((a, b), ()) ((c, d), ()) = star (Q ((b, a), ()) ((d, c), ())) := by
  let E : Fin (S.spin t) → Fin (S.spin t) → SiteMat S t :=
    fun c d => Matrix.of fun i j => if i = c ∧ j = d then 1 else 0
  have hE : ∀ c d (a b : Fin (S.spin t)), actOn Q (E c d) a b = Q ((a, b), ()) ((c, d), ()) := by
    intro c d a b
    simp only [actOn, E, Matrix.of_apply]
    rw [sum_word1, Finset.sum_eq_single (c, d)]
    · simp
    · intro w _ hw
      have : ¬ (w.1 = c ∧ w.2 = d) := fun h' => hw (Prod.ext h'.1 h'.2)
      simp [this]
    · simp
  have hEt : (E d c)ᴴ = E c d := by
    ext i j; simp [E, and_comm]
  have := congrFun (congrFun (actOn_conjTranspose hP hU (E d c)) a) b
  rw [hEt, hE, conjTranspose_apply, hE] at this
  exact this

/-- **The averaging operator is self-adjoint** for an even actual projection onto a `*`-closed
subspace. -/
theorem avgOp_herm {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    {U : Submodule ℂ (SiteMat S t)} (hP : ProjectsOnto Q U) (hU : ∀ x ∈ U, xᴴ ∈ U) :
    (avgOp Q)ᴴ = avgOp Q := by
  ext ⟨⟨p, q⟩, u⟩ ⟨⟨r, s⟩, v⟩
  cases u; cases v
  simp only [avgOp, conjTranspose_apply, Matrix.of_apply, star_mul']
  rw [← entry_star hP hU]
  by_cases h0 : Q ((p, r), ()) ((q, s), ()) = 0
  · simp [h0]
  · have ev := CActual.entry_even C hQ h0
    simp only [wordParity, siteParity, add_zero] at ev
    congr 1
    have hs : star (sgn ℂ (siteParity S (p, q) * (S.parity t r.val + S.parity t p.val))) =
        sgn ℂ (siteParity S (p, q) * (S.parity t r.val + S.parity t p.val)) := by
      unfold sgn; split_ifs <;> simp
    rw [hs]
    congr 1
    simp only [siteParity]
    have key : ∀ a b c d : ZMod 2, a + c = b + d → (a + b) * (c + a) = (c + d) * (a + c) := by
      decide
    exact key _ _ _ _ ev

/-! ## A homogeneous orthonormal basis of the range -/

/-- The projection onto the matrix units of parity `e`. -/
def parProj (t : Fin S.types) (e : ZMod 2) : SiteMatrix ℂ S [t] [t] :=
  Matrix.diagonal fun y => if wordParity S y = e then 1 else 0

/-- Right multiplication by a site parity projection keeps the columns of that parity. -/
theorem mul_parProj_apply {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) (e : ZMod 2)
    (y x : WordSiteIdx S [t]) :
    (Q * parProj t e) y x = if wordParity S x = e then Q y x else 0 := by
  simp [parProj, Matrix.mul_diagonal]

/-- Left multiplication by a site parity projection keeps the rows of that parity. -/
theorem parProj_mul_apply {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) (e : ZMod 2)
    (y x : WordSiteIdx S [t]) :
    (parProj t e * Q) y x = if wordParity S y = e then Q y x else 0 := by
  simp [parProj, Matrix.diagonal_mul]

/-- Actual site operators commute with the parity projections. -/
theorem parProj_comm {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]}
    (hQ : Q ∈ CActual C [t] [t]) (e : ZMod 2) : Q * parProj t e = parProj t e * Q := by
  ext y x
  rw [mul_parProj_apply, parProj_mul_apply]
  by_cases h : Q y x = 0
  · simp [h]
  · rw [CActual.entry_even C hQ h]

/-- Each site parity projection is idempotent. -/
theorem parProj_idem {t : Fin S.types} (e : ZMod 2) :
    (parProj t e : SiteMatrix ℂ S [t] [t]) * parProj t e = parProj t e := by
  ext y x; rw [mul_parProj_apply]; simp [parProj, Matrix.diagonal_apply]
  intro h hyx; rw [hyx]; exact h

/-- Each site parity projection is self-adjoint. -/
theorem parProj_herm {t : Fin S.types} (e : ZMod 2) :
    (parProj t e : SiteMatrix ℂ S [t] [t])ᴴ = parProj t e := by
  ext y x; simp [parProj, Matrix.diagonal_apply]; split_ifs <;> simp_all

/-- The even and odd parity projections sum to one. -/
theorem parProj_add {t : Fin S.types} :
    (parProj t 0 : SiteMatrix ℂ S [t] [t]) + parProj t 1 = 1 := by
  ext y x
  simp only [parProj, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  split_ifs <;> rcases two (wordParity S y) with h | h <;> simp_all

/-- **A homogeneous orthonormal basis.** An even actual orthogonal projection is the sum of the
rank-one projections onto an orthonormal family of homogeneous vectors with algebraic entries. -/
theorem exists_homBasis {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]}
    (hQ : Q ∈ CActual C [t] [t]) (idem : Q * Q = Q) (herm : Qᴴ = Q) :
    ∃ (k0 k1 : ℕ) (b : Fin k0 ⊕ Fin k1 → WordSiteIdx S [t] → ℂ),
      (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      (∀ i y, b i y ≠ 0 → wordParity S y = Sum.elim (fun _ => 0) (fun _ => 1) i) ∧
      (∀ i a, IsAlgebraic ℚ (b i a)) ∧ Q = ∑ i, vecMulVec (b i) (star (b i)) := by
  classical
  have alg : ∀ y x, IsAlgebraic ℚ (Q y x) := by
    by_cases h0 : Q = 0
    · intro y x; rw [h0]; exact isAlgebraic_zero
    · exact CActual.algebraic_of_idem C hQ idem h0
  have part : ∀ e : ZMod 2, ∃ (k : ℕ) (b : Fin k → WordSiteIdx S [t] → ℂ),
      (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      (∀ i y, b i y ≠ 0 → wordParity S y = e) ∧ (∀ i a, IsAlgebraic ℚ (b i a)) ∧
      Q * parProj t e = ∑ i, vecMulVec (b i) (star (b i)) := by
    intro e
    have i1 : (Q * parProj t e) * (Q * parProj t e) = Q * parProj t e := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (parProj t e), ← parProj_comm C hQ, Matrix.mul_assoc,
        parProj_idem, ← Matrix.mul_assoc, idem]
    have h1 : (Q * parProj t e)ᴴ = Q * parProj t e := by
      rw [conjTranspose_mul, parProj_herm, herm, parProj_comm C hQ]
    have a1 : ∀ y x, IsAlgebraic ℚ ((Q * parProj t e) y x) := by
      intro y x; rw [mul_parProj_apply]; split_ifs
      · exact alg y x
      · exact isAlgebraic_zero
    obtain ⟨k, b, orth, span, hb, hsum⟩ := exists_projection_basis i1 h1 a1
    refine ⟨k, b, orth, ?_, hb, hsum⟩
    -- the columns are supported on parity `e`
    let W : Submodule ℂ (WordSiteIdx S [t] → ℂ) :=
      { carrier := {v | ∀ y, v y ≠ 0 → wordParity S y = e}
        add_mem' := by
          intro v w hv hw y h
          by_contra hy
          apply h
          simp [show v y = 0 from by_contra fun h' => hy (hv y h'),
            show w y = 0 from by_contra fun h' => hy (hw y h')]
        zero_mem' := by intro y h; simp at h
        smul_mem' := by
          intro c v hv y h
          exact hv y (fun h' => h (by simp [h'])) }
    have cols : Submodule.span ℂ (Set.range fun j => fun i => (Q * parProj t e) i j) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩ y h
      change (Q * parProj t e) y x ≠ 0 at h
      rw [parProj_comm C hQ, parProj_mul_apply] at h
      split_ifs at h with hy
      · exact hy
      · exact absurd rfl h
    intro i y h
    exact cols (span ▸ Submodule.subset_span ⟨i, rfl⟩) y h
  obtain ⟨k0, b0, o0, h0, a0, s0⟩ := part 0
  obtain ⟨k1, b1, o1, h1, a1, s1⟩ := part 1
  refine ⟨k0, k1, Sum.elim b0 b1, ?_, ?_, ?_, ?_⟩
  · have cross : ∀ i j, star (b0 i) ⬝ᵥ b1 j = 0 := by
      intro i j
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h : b0 i y = 0
      · simp [h]
      · by_cases h' : b1 j y = 0
        · simp [h']
        · have := (h0 i y h).symm.trans (h1 j y h')
          exact absurd this (by decide)
    rintro (i | i) (j | j)
    · simp [o0]
    · simp [cross]
    · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
      rw [star_dotProduct, cross, star_zero]
    · simp [o1]
  · rintro (i | i) y h
    · exact h0 i y h
    · exact h1 i y h
  · rintro (i | i) a
    · exact a0 i a
    · exact a1 i a
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← s0, ← s1, ← Matrix.mul_add, parProj_add, Matrix.mul_one]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
