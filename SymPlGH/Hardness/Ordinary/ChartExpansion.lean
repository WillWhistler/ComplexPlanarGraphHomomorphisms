module

public import SymPlGH.Hardness.Ordinary.TraceExpansion
public import SymPlGH.Hardness.Ordinary.NecessityChart
public import SymPlGH.Hardness.Sorted.PumpRank

/-!
# The graded chart from its trace expansion

Theorem 38.8, last two paragraphs, with Lemma 38.7.

`ChartTraceExpansion` is the output of the graded compiler at the selected
pump: for the selected pump on classes, read in the field of the
presentation, scaled by a positive number and mapped into a number field
`K'` extending it, `Tr(N^k)` is `γ^k` times the
total sum of a table on `k` tags whose nonzero entries are units of one
finitely generated ring and whose partial sums have torsion ratios
(Theorem 38.8, `Tr(N^k) = (c_0/t)^k Σ F_k`; Section 38; Theorem 36.5). From it,
`gradedChart_of_expansion` proves `GradedChart` by flat elimination Lemma 38.7
and positivity of the traces, and `ordinaryNecessity_of_expansion` the
field `Frontier.ordinaryNecessity`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix ComplexOrder

/-- A complex positive semidefinite matrix that is not a real multiple of
an idempotent has two distinct positive eigenvalues. -/
theorem exists_two_eigen_of_not_flat {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (h : ¬ ∃ s : ℝ, A * A = (s : ℂ) • A) :
    ∃ i j, 0 < hA.isHermitian.eigenvalues i ∧ 0 < hA.isHermitian.eigenvalues j ∧
      hA.isHermitian.eigenvalues i ≠ hA.isHermitian.eigenvalues j := by
  by_contra hall
  push Not at hall
  apply h
  have hS := hA.isHermitian
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ i, hS.eigenvalues i = 0 ∨ hS.eigenvalues i = r := by
    by_cases pos : ∃ i, 0 < hS.eigenvalues i
    · obtain ⟨j, hj⟩ := pos
      refine ⟨hS.eigenvalues j, fun i => ?_⟩
      rcases (hA.eigenvalues_nonneg i).eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      · by_contra hne
        push Not at hne
        exact hne.2 (hall i j h0 hj)
    · push Not at pos
      exact ⟨0, fun i => Or.inl (le_antisymm (pos i) (hA.eigenvalues_nonneg i))⟩
  refine ⟨r, ?_⟩
  let C := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hS.eigenvectorUnitary)
  have hdiag : C A = Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) :=
    hS.conjStarAlgAut_star_eigenvectorUnitary
  apply C.injective
  change C (A * A) = C ((r : ℂ) • A)
  rw [map_mul, map_smul, hdiag, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    rcases hr i with h0 | h0 <;> simp [h0, Matrix.smul_apply, smul_eq_mul]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply]

/-- **The output of the graded compiler at the selected pump** (Sections 37 and 38, with Sections 32, 34 and 35):
every number-field reading of the selected pump, scaled
by a positive number, has a trace expansion in a number field extending the field of the
presentation, compatibly with the complex embeddings (Theorem 38.8: the expansion takes place in a fixed number
field extension `K'` of the presentation field inside `ℂ`). -/
def ChartTraceExpansion : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X →
      ∀ (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ), 0 < r →
        M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom →
          ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (j : P.field.K →+* K')
            (φ' : K' →+* ℂ), φ'.comp j = P.field.complexEmbedding ∧ TraceExpansion (M.map j)

/-- **(Theorem 38.8), conclusion**: `GradedChart` from the trace expansion. -/
theorem gradedChart_of_expansion (hexp : ChartTraceExpansion) : GradedChart := by
  intro q P L hdiag hord nh X hX
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  obtain ⟨⟨hpump, T, hT, c, hc, hTX⟩, hfull, -⟩ := id hX
  have nnX := hpump.1
  obtain ⟨psdX, -⟩ := hpump.2
  let i0 : Fin L.order := ⟨0, L.order_pos⟩
  have hX0 : 0 < X i0 i0 := by
    obtain ⟨j, hj⟩ := hfull i0
    rcases (nnX i0 i0).eq_or_lt with h | h
    · exact absurd (psd_eq_zero_of_diag psdX h.symm j) hj
    · exact h
  have hTe : ∀ a b, P.field.complexEmbedding (res P L T a b) = c * (X a b : ℂ) := by
    intro a b
    have := congrFun (congrFun hTX a) b
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      using this
  set e := res P L T i0 i0
  have he : e ≠ 0 := by
    intro h0
    have := hTe i0 i0
    rw [show res P L T i0 i0 = 0 from h0, map_zero] at this
    exact mul_ne_zero hc (by exact_mod_cast hX0.ne') this.symm
  set M := e⁻¹ • res P L T
  set r : ℝ := (X i0 i0)⁻¹
  have hr : 0 < r := inv_pos.mpr hX0
  have hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom := by
    ext a b
    simp only [M, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hTe,
      Complex.ofRealHom_eq_coe, r, e]
    push_cast
    have hc0 : (X i0 i0 : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
    field_simp
  have hpsd : (M.map P.field.complexEmbedding).PosSemidef := by
    rw [hM]
    have h1 := SymPlGH.Hardness.Sorted.Channel.posSemidef_map_ofReal psdX
    have h2 : X.map Complex.ofRealHom = X.map ((↑) : ℝ → ℂ) := rfl
    rw [h2]
    exact h1.smul (by exact_mod_cast hr.le)
  have hflat : ¬ ∃ s : ℝ, M.map P.field.complexEmbedding * M.map P.field.complexEmbedding =
      (s : ℂ) • M.map P.field.complexEmbedding := by
    rintro ⟨s, hs⟩
    apply (isPump_iff nnX psdX).mp hpump
    refine ⟨s / r, ?_⟩
    ext a b
    have e1 := congrFun (congrFun hs a) b
    rw [hM] at e1
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ofRealHom_eq_coe] at e1
    have e2 : ((r * r * ∑ k, X a k * X k b : ℝ) : ℂ) = ((s * r * X a b : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      convert e1 using 1
      · refine Finset.sum_congr rfl fun k _ => ?_; ring
      · ring
    have e3 : r * r * ∑ k, X a k * X k b = s * r * X a b := by exact_mod_cast e2
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    nlinarith [e3]
  obtain ⟨K', _, _, j, φ', hφ', hexpM⟩ := hexp P L hdiag hord nh X hX M r hr hM
  have hmap : (M.map j).map φ' = M.map P.field.complexEmbedding := by
    ext a b
    simp only [Matrix.map_apply]
    exact RingHom.congr_fun hφ' (M a b)
  have hpsd' : ((M.map j).map φ').PosSemidef := by rw [hmap]; exact hpsd
  have hflat' : ¬ ∃ s : ℝ, (M.map j).map φ' * (M.map j).map φ' = (s : ℂ) • (M.map j).map φ' := by
    rw [hmap]; exact hflat
  obtain ⟨i, i', hi, hi', hii'⟩ := exists_two_eigen_of_not_flat hpsd' hflat'
  exact hasTraceUnitPump_of_expansion φ' hpsd' i i' hi hi' hii' hexpM

/-- **Ordinary necessity from the trace expansion of the graded chart.** -/
theorem ordinaryNecessity_of_expansion (hexp : ChartTraceExpansion) :
    ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
      ¬ IsTuringHard P → EdgeProblem.FRT (.ordinary P) :=
  ordinaryNecessity_of_chart (gradedChart_of_expansion hexp)

end SymPlGH.Hardness.Ordinary
