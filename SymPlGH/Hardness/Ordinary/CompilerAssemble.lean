module

public import SymPlGH.Hardness.Ordinary.CompilerCircuit
public import SymPlGH.Hardness.Ordinary.ChartBank
public import SymPlGH.Even.Direct.CodeCoordinates
public import SymPlGH.FiniteType.Sheet
public import SymPlGH.Problem.ConjugateClosedExtension

@[expose] public section

attribute [local simp] Function.swap

/-!
# The compiler factorization with its Gauss data (Section 38)

Lemma 38.3, Section 34 and Theorem 38.8.

The tags are the pairs `(ω, k)` of outer labels and weight currents of all
vertices of the gadget graph of the selected pump. For the colours `u, v`
with labels `(i, p, x, a)` and `(j, r, y, b)`, the reading is
`M(u, v) = c₀ Σ_{(ω,k)} [ω_0 = i, ω_1 = j] R_{ω,k}(p, r) G_{ω,k}(x, y)`
(`reading_eq`). At a current tag (the hidden constraints hold at every
vertex and the marks carry their own outer label as current) the residual
matrix `R_{ω,k}` is the residual product summed over the inner residual
labels and the active matrix `G_{ω,k}` is `h` to the number of vertices times
a pure Gauss circuit; at every other tag both are zero, and `R_{ω,k}` is zero
wherever `G_{ω,k}` is (`resTag`). All values lie in one number field `K'`
closed under complex conjugation (`exists_overfieldValues` and
`conjugateExtension`), which gives the compiler factorization with
Gauss data (`exists_compilerData`); with the record bank on these data
this gives `CompilerBankTheorem` (`compilerBankTheorem_of_records`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom
open scoped BigOperators Matrix Classical

/-! ### Entries of the fibre products -/

/-- The fibre inclusion at `i` has entry one at a colour `u` and payload `(p, x)` when `u` has
    outer class `i` and residual and cube coordinates `(p, x)`, and zero otherwise. -/
theorem fibreInclusion_eq {K : Type} [Field K] {n h s e : ℕ}
    (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h) (i : Fin h) (u : Fin n) (px : Fin s × Cube e) :
    fibreInclusion (K := K) label i u px =
      if px = ((label u).2.1, (label u).2.2.1) then (if (label u).1 = i then 1 else 0) else 0 := by
  rcases px with ⟨p, x⟩
  simp only [fibreInclusion, Prod.mk.injEq]
  split_ifs <;> aesop

/-- An entry of the fibre inclusion of a residual and an active matrix is their product on the
    matching outer classes. -/
theorem fibre_entry {K : Type} [Field K] {n h s e : ℕ}
    (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h) (i j : Fin h) (R : Matrix (Fin s) (Fin s) K)
    (Gm : Matrix (Cube e) (Cube e) K) (u v : Fin n) :
    ((fibreInclusion (K := K) label i * Matrix.kroneckerMap (· * ·) R Gm) *
      (fibreInclusion (K := K) label j).transpose) u v =
      if (label u).1 = i ∧ (label v).1 = j then
        R (label u).2.1 (label v).2.1 * Gm (label u).2.2.1 (label v).2.2.1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fibreInclusion_eq, ite_mul, zero_mul, one_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.kroneckerMap_apply]
  by_cases h1 : (label u).1 = i <;> by_cases h2 : (label v).1 = j <;> simp [h1, h2]

/-! ### The zero circuit -/

/-- The zero matrix is a pure circuit. -/
theorem pureCircuit_zero {K : Type} [Field K] {iK : K} {e : ℕ} (φ : K →+* ℂ) (hφ : φ iK = Complex.I) :
    PureCircuit iK (0 : Matrix (Cube e) (Cube e) K) := by
  refine ⟨Fin 1, inferInstance, inferInstance, ⟨Sum.elim 0 (Sum.elim 0 fun _ => 2), 0, 0⟩, fun x y => ?_⟩
  apply φ.injective
  rw [Matrix.zero_apply, map_zero, map_sum]
  simp only [map_kpow φ hφ, PhaseForm.eval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    map_zero, Finset.univ_unique, Finset.sum_singleton]
  rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  change (0 : ℂ) = ∑ b : Fin 2, ipow (2 * ((b : ZMod 2).val : ZMod 4))
  rw [Fin.sum_univ_two]
  simp only [ipow]
  norm_num [show ((0 : Fin 2) : ZMod 2).val = 0 from rfl, show ((1 : Fin 2) : ZMod 2).val = 1 from rfl]
  rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
  ring

/-! ### Algebraic values -/

/-- The imaginary unit is algebraic. -/
theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · exact (Polynomial.monic_X_pow_add_C (1 : ℚ) two_ne_zero).ne_zero
  · simp

/-- A complex number is integral over `ℚ` exactly when it is algebraic over `ℚ`. -/
theorem mem_alg_iff {z : ℂ} : z ∈ integralClosure ℚ ℂ ↔ IsAlgebraic ℚ z := by
  rw [mem_integralClosure_iff, isAlgebraic_iff_isIntegral]

/-! ### The moment data at all degrees -/

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The moment data at every degree**: the supported form, and the zero
form at a degree whose moments vanish. -/
theorem exists_momentData (hC : MomentForm C) :
    ∃ (lam : ℕ → ℝ) (ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ)
      (qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ),
      (∀ n, IsAlgebraic ℚ (Real.sqrt (lam n) : ℂ)) ∧ (∀ n i p k, IsAlgebraic ℚ (ρn n i p k)) ∧
      (∀ n i k, IsQuadPhase (qn n i k)) ∧
      ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
        ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
          qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k := by
  have : ∀ n, ∃ (lam : ℝ) (ρ : Fin C.h → Fin C.s → Fin C.h → ℂ) (qq : Fin C.h → Fin C.h → Cube C.e → ℂ),
      IsAlgebraic ℚ (Real.sqrt lam : ℂ) ∧ (∀ i p k, IsAlgebraic ℚ (ρ i p k)) ∧
      (∀ i k, IsQuadPhase (qq i k)) ∧
      ∀ u, C.gauge u ^ n * classMoment L n u = (Real.sqrt lam : ℂ) *
        ∑ k, ρ (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
          qq (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k := by
    intro n
    by_cases hn : ∃ c, classMoment L n c ≠ 0
    · obtain ⟨lam, ρ, qq, -, h1, h2, -, h4, h5⟩ := hC n hn
      exact ⟨lam, ρ, qq, h1, h2, fun i k => (h4 i k).1, h5⟩
    · simp only [not_exists, not_not] at hn
      refine ⟨1, 0, fun _ _ _ => 1, by simp [isAlgebraic_one], fun _ _ _ => isAlgebraic_zero,
        fun _ _ => isQuadPhase_one, fun u => ?_⟩
      simp [hn u]
  choose lam ρn qn h1 h2 h3 h4 using this
  exact ⟨lam, ρn, qn, h1, h2, h3, h4⟩

/-! ### Residual and active matrices of a tag -/

variable {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
  (lam : ℕ → ℝ) (ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ) (qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ)

/-- The residual matrix of a tag `(ω, k)`: the residual product summed over
the residual labels of the inner vertices, with the residual labels of the
marks as row and column. -/
def resMat (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) : Matrix (Fin C.s) (Fin C.s) ℂ :=
  fun p0 p1 => ∑ p : Fin 2 ⊕ V → Fin C.s,
    (∏ j, if p (.inl j) = ![p0, p1] j then (1 : ℂ) else 0) * resProd C G lam ρn t.1 t.2 p

/-- A tag is a current tag when the hidden constraint `outerProd = ω` holds
at every vertex and every mark carries its outer label as weight current. -/
def IsCurrentTag (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) : Prop :=
  (∀ w, outerProd C (t.1 w) (endsAt G w) (endCurrent G t.1 t.2 w) = t.1 w) ∧
    ∀ j, t.2 (.inl j) = t.1 (.inl j)

/-- The active matrix of a tag: `h` to the number of vertices times the
active matrix at a current tag, zero otherwise. -/
def actTag (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) : Matrix (Cube C.e) (Cube C.e) ℂ :=
  if IsCurrentTag C G t then ((C.h : ℂ) ^ Fintype.card (Fin 2 ⊕ V)) • actMat C G qn t.1 t.2 else 0

/-- The residual matrix at a current tag, zero otherwise. -/
def resCur (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) : Matrix (Fin C.s) (Fin C.s) ℂ :=
  if IsCurrentTag C G t then resMat C G lam ρn t else 0

/-- The residual matrix vanishes when a terminal tag changes. -/
theorem resMat_eq_zero (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) (j : Fin 2)
    (hj : t.2 (.inl j) ≠ t.1 (.inl j)) : resMat C G lam ρn t = 0 := by
  ext p0 p1
  simp only [resMat, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [resProd, Finset.prod_eq_zero (Finset.mem_univ (Sum.inl j)) (by simp [resW, hj])]
  simp

/-- The hidden sum of the hidden product is `h ^ |V|` when every current is consistent and zero
    otherwise. -/
theorem sum_hidProd_eq (ω k : Fin 2 ⊕ V → Fin C.h) :
    ∑ a, hidProd C G ω k a =
      if ∀ w, outerProd C (ω w) (endsAt G w) (endCurrent G ω k w) = ω w then
        (C.h : ℂ) ^ Fintype.card (Fin 2 ⊕ V) else 0 := by
  rw [sum_hidProd, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  simp only [Finset.mem_univ, true_imp_iff]

/-- One term of the split class value is the entry of the tag. -/
theorem split_term (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) (ω k : Fin 2 ⊕ V → Fin C.h) :
    markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
        (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a =
      if (m 0).1 = ω (.inl 0) ∧ (m 1).1 = ω (.inl 1) then
        resCur C G lam ρn (ω, k) (m 0).2.1 (m 1).2.1 * actTag C G qn (ω, k) (m 0).2.2 (m 1).2.2 else 0 := by
  have hO : markO C m ω = if (m 0).1 = ω (.inl 0) ∧ (m 1).1 = ω (.inl 1) then 1 else 0 := by
    simp only [markO, Fin.prod_univ_two]
    by_cases h0 : (m 0).1 = ω (.inl 0) <;> by_cases h1 : (m 1).1 = ω (.inl 1)
    · simp [h0.symm, h1.symm]
    · simp [h0.symm, h1, Ne.symm h1]
    · simp [h0, Ne.symm h0, h1.symm]
    · simp [h0, Ne.symm h0, h1, Ne.symm h1]
  have hP : ∑ p, markP C m p * resProd C G lam ρn ω k p = resMat C G lam ρn (ω, k) (m 0).2.1 (m 1).2.1 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | congr 1
  have hX : ∑ x, markX C m x * actProd C G qn ω k x = actMat C G qn ω k (m 0).2.2 (m 1).2.2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | congr 1
  rw [hO, hP, hX, sum_hidProd_eq]
  by_cases hind : ∀ w, outerProd C (ω w) (endsAt G w) (endCurrent G ω k w) = ω w
  · by_cases hmk : ∀ j, k (.inl j) = ω (.inl j)
    · have hc : IsCurrentTag C G (ω, k) := ⟨hind, hmk⟩
      rw [ite_eq_left hind]
      simp only [actTag, resCur, ite_eq_left hc, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · have hc : ¬ IsCurrentTag C G (ω, k) := fun h => hmk h.2
      obtain ⟨j, hj⟩ := not_forall.mp hmk
      rw [resMat_eq_zero C G lam ρn (ω, k) j hj]
      simp [resCur, hc]
  · have hc : ¬ IsCurrentTag C G (ω, k) := fun h => hind h.1
    rw [ite_eq_right hind]
    simp [actTag, resCur, hc]

/-- The residual matrix of a tag: the residual matrix at a current tag with
nonzero active matrix, zero otherwise. -/
def resTag (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) : Matrix (Fin C.s) (Fin C.s) ℂ :=
  if actTag C G qn t ≠ 0 then resCur C G lam ρn t else 0

/-- The residual tag factor times the active tag factor equals the current residual factor times
    the active tag factor. -/
theorem resTag_mul (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) (p p' : Fin C.s)
    (x x' : Cube C.e) :
    resTag C G lam ρn qn t p p' * actTag C G qn t x x' = resCur C G lam ρn t p p' * actTag C G qn t x x' := by
  unfold resTag
  split_ifs with h
  · rfl
  · rw [not_not.mp h]
    simp

/-! ### The reading -/

/-- **The reading as a sum over tags** (Lemma 38.3): averaging over the
hidden labels of the two colours (the pump depends only on outer, residual
and active labels) and splitting the class value. -/
theorem reading_eq (hdeg : ∀ i, G.degree (.inl i) = L.period)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (κ0 : ℂ)
    (hXcv : ∀ i j, (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j])
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ)
    (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom) (u v : Fin L.order) :
    P.field.complexEmbedding (M u v) = (r : ℂ) * κ0 / (C.h : ℂ) ^ 2 *
      ∑ t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h),
        if (C.label u).1 = t.1 (.inl 0) ∧ (C.label v).1 = t.1 (.inl 1) then
          resTag C G lam ρn qn t (C.label u).2.1 (C.label v).2.1 *
            actTag C G qn t (C.label u).2.2.1 (C.label v).2.2.1
        else 0 := by
  let m : Fin 2 → Fin C.h × Fin C.s × Cube C.e :=
    ![((C.label u).1, (C.label u).2.1, (C.label u).2.2.1), ((C.label v).1, (C.label v).2.1, (C.label v).2.2.1)]
  have hinv : ∀ a0 a1, (X (C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0))
      (C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)) : ℂ) = X u v := by
    intro a0 a1
    rw [C.pump_form, C.pump_form u v]
    simp [m]
  have hh : (C.h : ℂ) ≠ 0 := by
    have := C.two_le_h
    exact_mod_cast (by omega : C.h ≠ 0)
  have hsum : (C.h : ℂ) ^ 2 * X u v = κ0 * ∑ a0, ∑ a1, ordinaryClassValue P.field.complexEmbedding
      (M := edge P) L G ![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0),
        C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← hXcv, hinv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [classValue_split C G lam ρn qn hdeg hmom m] at hsum
  have hsplit : ∀ ω k, markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
      (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a =
      if (C.label u).1 = ω (.inl 0) ∧ (C.label v).1 = ω (.inl 1) then
        resTag C G lam ρn qn (ω, k) (C.label u).2.1 (C.label v).2.1 *
          actTag C G qn (ω, k) (C.label u).2.2.1 (C.label v).2.2.1 else 0 :=
    fun ω k => (split_term C G lam ρn qn m ω k).trans (by rw [resTag_mul]; rfl)
  simp only [hsplit] at hsum
  have hMuv : P.field.complexEmbedding (M u v) = r * X u v := by
    have := congrFun (congrFun hM u) v
    simpa using this
  rw [hMuv, Fintype.sum_prod_type]
  dsimp only
  have hX : (X u v : ℂ) = κ0 * (∑ ω, ∑ k, if (C.label u).1 = ω (.inl 0) ∧ (C.label v).1 = ω (.inl 1) then
        resTag C G lam ρn qn (ω, k) (C.label u).2.1 (C.label v).2.1 *
          actTag C G qn (ω, k) (C.label u).2.2.1 (C.label v).2.2.1 else 0) / (C.h : ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hh), mul_comm]
    exact hsum
  rw [hX]
  ring

/-! ### Algebraic entries -/

/-- With algebraic moment data, every residual matrix entry is algebraic. -/
theorem resMat_alg (hsq : ∀ n, IsAlgebraic ℚ (Real.sqrt (lam n) : ℂ))
    (hρ : ∀ n i p k, IsAlgebraic ℚ (ρn n i p k))
    (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) (p0 p1 : Fin C.s) :
    IsAlgebraic ℚ (resMat C G lam ρn t p0 p1) := by
  rw [← mem_alg_iff]
  have h01 : ∀ (c : Prop) [Decidable c], (if c then (1 : ℂ) else 0) ∈ integralClosure ℚ ℂ := by
    intro c _
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  refine Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun j _ => h01 _) ?_
  rw [resProd]
  refine Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun w _ => ?_)
    (Subalgebra.prod_mem _ fun e _ => mem_alg_iff.mpr (C.A_algebraic _ _ _ _))
  rcases w with j | v
  · simp only [resW]
    exact h01 _
  · simp only [resW]
    exact Subalgebra.mul_mem _ (mem_alg_iff.mpr (hsq _)) (mem_alg_iff.mpr (hρ _ _ _ _))

/-- With algebraic moment data, every current residual entry is algebraic. -/
theorem resCur_alg (hsq : ∀ n, IsAlgebraic ℚ (Real.sqrt (lam n) : ℂ))
    (hρ : ∀ n i p k, IsAlgebraic ℚ (ρn n i p k))
    (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) (p0 p1 : Fin C.s) :
    IsAlgebraic ℚ (resCur C G lam ρn t p0 p1) := by
  unfold resCur
  split_ifs
  · exact resMat_alg C G lam ρn hsq hρ t p0 p1
  · exact isAlgebraic_zero

/-- With algebraic moment data, every residual tag entry is algebraic. -/
theorem resTag_alg (hsq : ∀ n, IsAlgebraic ℚ (Real.sqrt (lam n) : ℂ))
    (hρ : ∀ n i p k, IsAlgebraic ℚ (ρn n i p k))
    (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) (p0 p1 : Fin C.s) :
    IsAlgebraic ℚ (resTag C G lam ρn qn t p0 p1) := by
  unfold resTag
  split_ifs
  · exact resCur_alg C G lam ρn hsq hρ t p0 p1
  · exact isAlgebraic_zero

/-- With quadratic phases, every active tag entry is algebraic. -/
theorem actTag_alg (hq : ∀ n i k, IsQuadPhase (qn n i k))
    (t : (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)) (x0 x1 : Cube C.e) :
    IsAlgebraic ℚ (actTag C G qn t x0 x1) := by
  rw [← mem_alg_iff]
  unfold actTag
  split_ifs with hc
  · obtain ⟨Q, hQ⟩ := actMat_eq_gauss C G qn t.1 t.2 hc.1 hc.2 hq
    rw [Matrix.smul_apply, smul_eq_mul, hQ]
    refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.natCast_mem _ _) _)
      (Subalgebra.sum_mem _ fun z _ => ?_)
    unfold ipow
    exact Subalgebra.pow_mem _ (mem_alg_iff.mpr isAlgebraic_I) _
  · exact Subalgebra.zero_mem _

/-! ### The compiler factorization -/

/-- **The compiler data of a positive reading** (Lemma 38.3): the connected
plane gadget graph of the selected pump with marks of degree the period, its
class value, the moment data at every degree, and the compiler
factorization with Gauss data whose tags are the outer labels and weight
currents of the vertices, with residual matrices `resTag`, active matrices
`actTag` and constant `r κ₀ / h²` under `φ`, and a conjugation `σ` of
`K'` over complex conjugation. -/
structure CompilerData {q : ℕ} {P : Presentation q} {L : OrdLift P}
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  graph : PlanarHom.MultiGraph (Fin 2 ⊕ V) E
  drawing : Nonempty (OrderedBoundaryDrawing graph)
  connected : GraphConnected graph
  degree_mark : ∀ i, graph.degree (.inl i) = L.period
  κ0 : ℂ
  κ0_ne : κ0 ≠ 0
  classValue : ∀ i j,
    (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L graph ![i, j]
  lam : ℕ → ℝ
  ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ
  qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ
  sqrt_algebraic : ∀ n, IsAlgebraic ℚ (Real.sqrt (lam n) : ℂ)
  ρn_algebraic : ∀ n i p k, IsAlgebraic ℚ (ρn n i p k)
  qn_quad : ∀ n i k, IsQuadPhase (qn n i k)
  moment : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
    ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
      qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k
  F : CompilerFactorization C M
  gauss : GaussData F
  tag : F.Tag ≃ (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)
  outLabel_eq : ∀ t, F.outLabel t = (tag t).1 (.inl 0)
  inLabel_eq : ∀ t, F.inLabel t = (tag t).1 (.inl 1)
  R_eq : ∀ t p p', F.φ (F.R t p p') = resTag C graph lam ρn qn (tag t) p p'
  G_eq : ∀ t x y, F.φ (F.G t x y) = actTag C graph qn (tag t) x y
  c0_eq : F.φ F.c0 = (r : ℂ) * κ0 / (C.h : ℂ) ^ 2
  σ : F.K' →+* F.K'
  σ_conj : ∀ z, F.φ (σ z) = starRingEnd ℂ (F.φ z)

attribute [instance] CompilerData.fintypeV CompilerData.fintypeE


/-- **S4a** (Lemma 38.3, first display): every positive
reading of the selected pump has compiler data: a compiler factorization
over a number field `K'`, with tags the outer labels and weight currents of
the vertices of the gadget graph, and Gauss data. -/
theorem exists_compilerData (hX : IsExtremalPump P L X) (hord : 2 ≤ L.order)
    (hC : MomentForm C) (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) (hr : 0 < r)
    (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom) :
    Nonempty (CompilerData C M r) := by
  obtain ⟨V, E, _, _, G, hD, hconn, hdeg, κ0, hκ0, hXcv⟩ := exists_classValue_of_extremal hX.1
  obtain ⟨lam, ρn, qn, hsq, hρ, hq, hmom⟩ := exists_momentData C hC
  let T := (Fin 2 ⊕ V → Fin C.h) × (Fin 2 ⊕ V → Fin C.h)
  let c0C : ℂ := (r : ℂ) * κ0 / (C.h : ℂ) ^ 2
  let S : Fin L.order → Fin L.order → ℂ := fun u v => ∑ t : T,
    if (C.label u).1 = t.1 (.inl 0) ∧ (C.label v).1 = t.1 (.inl 1) then
      resTag C G lam ρn qn t (C.label u).2.1 (C.label v).2.1 *
        actTag C G qn t (C.label u).2.2.1 (C.label v).2.2.1 else 0
  have hread : ∀ u v, P.field.complexEmbedding (M u v) = c0C * S u v :=
    reading_eq C G lam ρn qn hdeg hmom κ0 hXcv M r hM
  have hh : (C.h : ℂ) ≠ 0 := by
    have := C.two_le_h
    exact_mod_cast (by omega : C.h ≠ 0)
  have hc0ne : c0C ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hκ0) (pow_ne_zero 2 hh)
  have hc0 : IsAlgebraic ℚ c0C := by
    let u : Fin L.order := ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := hX.2.1 u
    have hMuv : P.field.complexEmbedding (M u v) = r * X u v := by
      have := congrFun (congrFun hM u) v
      simpa using this
    have hne : P.field.complexEmbedding (M u v) ≠ 0 := by
      rw [hMuv]
      exact mul_ne_zero (by exact_mod_cast hr.ne') (by exact_mod_cast hv)
    have hS : IsAlgebraic ℚ (S u v) := by
      rw [← mem_alg_iff]
      refine Subalgebra.sum_mem _ fun t _ => ?_
      split_ifs
      · exact Subalgebra.mul_mem _ (mem_alg_iff.mpr (resTag_alg C G lam ρn qn hsq hρ _ _ _))
          (mem_alg_iff.mpr (actTag_alg C G qn hq _ _ _))
      · exact Subalgebra.zero_mem _
    have hSne : S u v ≠ 0 := fun h => hne (by rw [hread u v, h, mul_zero])
    have e : c0C = P.field.complexEmbedding (M u v) * (S u v)⁻¹ := by
      rw [hread u v, mul_assoc, mul_inv_cancel₀ hSne, mul_one]
    rw [e, ← mem_alg_iff]
    exact Subalgebra.mul_mem _ (mem_alg_iff.mpr (P.field.isAlgebraic_complexEmbedding _))
      (mem_alg_iff.mpr (IsAlgebraic.inv_iff.mpr hS))
  let vals : Unit ⊕ Unit ⊕ (T × Fin C.s × Fin C.s) → ℂ :=
    Sum.elim (fun _ => c0C) (Sum.elim (fun _ => Complex.I) (fun x => resTag C G lam ρn qn x.1 x.2.1 x.2.2))
  have halg : ∀ i, IsAlgebraic ℚ (vals i) := by
    rintro (_ | _ | x)
    · exact hc0
    · exact isAlgebraic_I
    · exact resTag_alg C G lam ρn qn hsq hρ _ _ _
  obtain ⟨F₀, old₀, w₀, hold₀, hw₀⟩ := SymPlGH.Record.Direct.exists_overfieldValues P.field vals halg
  let F₁ := F₀.conjugateExtension
  let ι₁ : F₀.K →+* F₁.K := F₀.conjugateExtensionMap.toRingHom
  let old : P.field.K →+* F₁.K := ι₁.comp old₀.toRingHom
  let w : Unit ⊕ Unit ⊕ (T × Fin C.s × Fin C.s) → F₁.K := fun i => ι₁ (w₀ i)
  have hold : ∀ z, F₁.complexEmbedding (old z) = P.field.complexEmbedding z := hold₀
  have hw : ∀ i, F₁.complexEmbedding (w i) = vals i := hw₀
  let σK : F₁.K →+* F₁.K := conjugateClosedExactFieldConj F₀.extensionConstants
  have hσK : ∀ z, F₁.complexEmbedding (σK z) = starRingEnd ℂ (F₁.complexEmbedding z) :=
    fun z => conjugateClosedExactFieldConj_complex F₀.extensionConstants z
  have : NumberField F₁.K := SymPlGH.FiniteType.ExactFieldPresentation.numberField F₁
  let φ : F₁.K →+* ℂ := F₁.complexEmbedding
  have : CharZero F₁.K := RingHom.charZero φ
  let iK : F₁.K := w (Sum.inr (Sum.inl ()))
  have hiK : φ iK = Complex.I := hw _
  let Qt : T → PhaseForm (Fin C.e ⊕ Fin C.e ⊕ V × Fin C.e) := fun t =>
    if hc : IsCurrentTag C G t then Classical.choose (actMat_eq_gauss C G qn t.1 t.2 hc.1 hc.2 hq)
    else ⟨0, 0, 0⟩
  have hQt : ∀ t (hc : IsCurrentTag C G t) x0 x1, actMat C G qn t.1 t.2 x0 x1 =
      ∑ z : V × Fin C.e → ZMod 2, ipow ((Qt t).eval (Sum.elim x0 (Sum.elim x1 z))) := by
    intro t hc
    simp only [Qt, hc, ↓reduceDIte]
    exact Classical.choose_spec (actMat_eq_gauss C G qn t.1 t.2 hc.1 hc.2 hq)
  let pureK : T → Matrix (Cube C.e) (Cube C.e) F₁.K := fun t x0 x1 =>
    if IsCurrentTag C G t then ∑ z : V × Fin C.e → ZMod 2, kpow iK ((Qt t).eval (Sum.elim x0 (Sum.elim x1 z)))
    else 0
  let constK : T → F₁.K := fun _ => (C.h : F₁.K) ^ Fintype.card (Fin 2 ⊕ V)
  have hG : ∀ t x0 x1, φ ((constK t • pureK t) x0 x1) = actTag C G qn t x0 x1 := by
    intro t x0 x1
    show φ (constK t * pureK t x0 x1) = actTag C G qn t x0 x1
    simp only [constK, pureK, actTag]
    by_cases hc : IsCurrentTag C G t
    · simp only [hc, ↓reduceIte, map_mul, map_pow, map_natCast, map_sum, map_kpow φ hiK, Matrix.smul_apply,
        smul_eq_mul, hQt t hc]
    · simp [hc]
  have hc0K : w (Sum.inl ()) ≠ 0 := by
    intro h
    have := hw (Sum.inl ())
    rw [h, map_zero] at this
    exact hc0ne this.symm
  let Rk : T → Matrix (Fin C.s) (Fin C.s) F₁.K := fun t p p' => w (Sum.inr (Sum.inr (t, p, p')))
  let Gk : T → Matrix (Cube C.e) (Cube C.e) F₁.K := fun t => constK t • pureK t
  have hfactor : M.map old = w (Sum.inl ()) • ∑ t : T,
      (fibreInclusion (K := F₁.K) C.label (t.1 (.inl 0)) *
        Matrix.kroneckerMap (· * ·) (Rk t) (Gk t)) *
        (fibreInclusion (K := F₁.K) C.label (t.1 (.inl 1))).transpose := by
    ext u v
    apply φ.injective
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, map_mul, map_sum]
    simp only [fibre_entry]
    change φ (old (M u v)) = _
    rw [hold, hread u v, hw (Sum.inl ())]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [map_mul, hG]
      congr 1
      exact (hw (Sum.inr (Sum.inr (t, _, _)))).symm
    · rw [map_zero]
  let F : CompilerFactorization C M :=
    { K' := F₁.K
      j := old
      φ := φ
      compat := RingHom.ext hold
      Tag := T
      c0 := w (Sum.inl ())
      c0_ne_zero := hc0K
      inLabel := fun t => t.1 (.inl 1)
      outLabel := fun t => t.1 (.inl 0)
      R := Rk
      G := Gk
      factor := hfactor }
  have hconst : ∀ t, constK t ≠ 0 := fun _ =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := C.two_le_h; omega))
  have hpure : ∀ t, PureCircuit iK (pureK t) := by
    intro t
    by_cases hc : IsCurrentTag C G t
    · exact ⟨V × Fin C.e, inferInstance, inferInstance, Qt t, fun x y => by simp only [pureK, hc, ↓reduceIte]⟩
    · have : pureK t = 0 := by
        ext x0 x1
        simp [pureK, hc]
      rw [this]
      exact pureCircuit_zero φ hiK
  exact ⟨{
    V := V
    E := E
    graph := G
    drawing := hD
    connected := hconn
    degree_mark := hdeg
    κ0 := κ0
    κ0_ne := hκ0
    classValue := hXcv
    lam := lam
    ρn := ρn
    qn := qn
    sqrt_algebraic := hsq
    ρn_algebraic := hρ
    qn_quad := hq
    moment := hmom
    F := F
    gauss := {
      iK := iK
      iK_map := hiK
      const := constK
      const_ne := hconst
      pure := pureK
      G_eq := fun _ => rfl
      pure_circuit := hpure }
    tag := Equiv.refl T
    outLabel_eq := fun _ => rfl
    inLabel_eq := fun _ => rfl
    R_eq := fun t p p' => hw (Sum.inr (Sum.inr (t, p, p')))
    G_eq := hG
    c0_eq := hw (Sum.inl ())
    σ := σK
    σ_conj := hσK }⟩

/-- **S2 on the compiler data** (for Lemma 38.5): the record bank of the compiler factorization of every compiler
datum of a positive reading of the selected pump. -/
def CompilerRecordTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X, MomentForm C →
      ∀ (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ), 0 < r →
        M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom →
          ∀ D : CompilerData C M r, Nonempty (RecordBank D.F)

/-- The compiler with its Gauss data and the record bank on the
compiler data give `CompilerBankTheorem`. -/
theorem compilerBankTheorem_of_records (s2 : CompilerRecordTheorem) : CompilerBankTheorem := by
  intro q P L hdiag hord nh X hX C hC M r hr hM
  obtain ⟨D⟩ := exists_compilerData C hX hord hC M r hr hM
  exact ⟨D.F, ⟨D.gauss⟩, s2 P L hdiag hord nh X hX C hC M r hr hM D⟩

/-- **Ordinary necessity** from S1, S3 and the record bank on the compiler
data. -/
theorem ordinaryNecessity_of_records (s1 : SeparatedChartTheorem) (s3 : MomentFormTheorem)
    (s2 : CompilerRecordTheorem) :
    ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
      ¬ IsTuringHard P → EdgeProblem.FRT (.ordinary P) :=
  ordinaryNecessity_of_chartData s1 s3 (compilerBankTheorem_of_records s2)

end SymPlGH.Hardness.Ordinary
