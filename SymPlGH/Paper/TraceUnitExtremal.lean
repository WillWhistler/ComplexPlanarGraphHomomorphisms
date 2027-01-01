module

public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed
public import SymPlGH.Hardness.Sorted.PumpNative
public import SymPlGH.Hardness.Ordinary.Chart.LimitRows

/-!
# The matrix of Theorem 38.8

Theorem 38.8 (`ordinaryChartTraceUnits_of_chart`, `HasTraceUnitPump`) gives a positive
semidefinite matrix over a number field with two distinct positive eigenvalues, the traces of
whose powers are units of one finitely generated ring. The matrix of the proof is an extremal
pump with unit diagonal; this file states the theorem with that matrix
(`exists_extremalPump_traceUnits`).

* `isExtremalPump_smul`: a positive multiple of an extremal pump is an extremal pump (the ratio
  of twin classes to support components and the rank do not change).
* `exists_extremalPump_unitDiag`: if there is a pump, there is an extremal pump with unit
  diagonal (an extremal pump has a constant positive diagonal, by the unary test).
* `exists_extremalPump_traceUnits`: Theorem 38.8 for that matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TraceUnitExtremal

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexOrder

section Scaling

variable {n : Type} [Fintype n] [DecidableEq n]

theorem twinCount_smul (X : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) : twinCount (c • X) = twinCount X := by
  unfold twinCount
  have e : (Finset.univ.image fun i => (c • X) i) =
      (Finset.univ.image fun i => X i).image (fun r => c • r) := by
    rw [Finset.image_image]; rfl
  rw [e, Finset.card_image_of_injective _ (smul_right_injective _ hc)]

omit [Fintype n] [DecidableEq n] in
theorem supportCount_smul (X : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) :
    supportCount (c • X) = supportCount X := by
  unfold supportCount
  have e : (SimpleGraph.fromRel fun i j => (c • X) i j ≠ 0) =
      SimpleGraph.fromRel fun i j => X i j ≠ 0 := by
    congr 1
    funext i j
    simp only [Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]
  rw [e]

theorem pumpRatio_smul (X : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) : pumpRatio (c • X) = pumpRatio X := by
  unfold pumpRatio
  rw [twinCount_smul X hc, supportCount_smul X hc]

omit [DecidableEq n] in
theorem rank_smul_of_ne_zero (X : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) : (c • X).rank = X.rank := by
  classical
  have e : c • X = X * (c • (1 : Matrix n n ℝ)) := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det]
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ hc).isUnit

end Scaling

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **A positive multiple of an extremal pump is an extremal pump.** -/
theorem isExtremalPump_smul {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : IsExtremalPump P L X)
    {c : ℝ} (hc : 0 < c) : IsExtremalPump P L (c • X) := by
  obtain ⟨⟨hpump, hact⟩, hfull, hmax⟩ := hX
  refine ⟨⟨?_, ClassActual.smul (X := X) hact hc.ne'⟩, fun i => ?_, fun Y hY hYf => ?_⟩
  · have := SymPlGH.Hardness.Sorted.isPump_smul_submatrix hpump (Equiv.refl _) hc
    simpa using this
  · obtain ⟨j, hj⟩ := hfull i
    exact ⟨j, by simp [Matrix.smul_apply, hc.ne', hj]⟩
  · rw [pumpRatio_smul X hc.ne', rank_smul_of_ne_zero X hc.ne']
    exact hmax Y hY hYf

/-- An extremal pump has a positive diagonal. -/
theorem extremalPump_diag_pos {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : IsExtremalPump P L X) (a : Fin L.order) : 0 < X a a := by
  obtain ⟨⟨hpump, -⟩, hfull, -⟩ := hX
  obtain ⟨psd, -⟩ := hpump.2
  obtain ⟨j, hj⟩ := hfull a
  rcases (hpump.1 a a).eq_or_lt with h | h
  · exact absurd (psd_eq_zero_of_diag psd h.symm j) hj
  · exact h

/-- **An extremal pump with unit diagonal**: at a sheet that is not hard, with unit diagonal of
the core, an actual pump gives an extremal pump all of whose diagonal entries are `1`. -/
theorem exists_extremalPump_unitDiag (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hpump : HasActualPump P L.period) :
    ∃ X : Matrix (Fin L.order) (Fin L.order) ℝ, IsExtremalPump P L X ∧ ∀ a, X a a = 1 := by
  obtain ⟨t, ht, N, c, hc, hN, htN⟩ := hpump
  have hX := classPump_of_actualPump (L := L) ht hc hN htN
  obtain ⟨Y, hY, hYf⟩ := diamondCompletion P L hdiag nh _ hX
  obtain ⟨X0, hX0⟩ := exists_extremalPump hY hYf
  let i0 : Fin L.order := ⟨0, L.order_pos⟩
  have hpos := extremalPump_diag_pos hX0
  refine ⟨(X0 i0 i0)⁻¹ • X0, isExtremalPump_smul hX0 (inv_pos.mpr (hpos i0)), fun a => ?_⟩
  have e : X0 a a = X0 i0 i0 :=
    classActual_diag_eq nh hX0.1.2 hX0.1.1.1 (hpos a).ne' (hpos i0).ne'
  simp only [Matrix.smul_apply, smul_eq_mul, e]
  exact inv_mul_cancel₀ (hpos i0).ne'

/-- The trace expansion of the extremal pump, from the separated chart (Theorem 35.1), the
supported form of the moments, the compiler with its record bank and the assembly. -/
theorem chartTraceExpansion_holds : ChartTraceExpansion :=
  chartTraceExpansion_of separatedChartTheorem Moments.momentFormTheorem_holds
    (compilerTheorem_of (compilerBankTheorem_of_records compilerRecordTheorem)) chartAssembly

/-- Units of the traces from a trace expansion (the flat elimination of the proof of
Theorem 38.8). -/
theorem traceUnits_of_expansion {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : (N.map φ).PosSemidef) (i : Fin n)
    (hi : 0 < hN.isHermitian.eigenvalues i) (hexp : TraceExpansion N) :
    ∃ T : Finset K, ∀ m : ℕ, 0 < m →
      IsRingUnit (Subring.closure (T : Set K)) (Matrix.trace (N ^ m)) := by
  classical
  obtain ⟨A, _, T0, γ, F, hγ, htr, hu, hc⟩ := hexp
  obtain ⟨T1, hT1⟩ := (flatGenerators_finite (K := K) (A := A)).exists_finset_coe
  let T : Finset K := T0 ∪ T1 ∪ {γ, γ⁻¹}
  let R := Subring.closure (T : Set K)
  have hR0 : Subring.closure (T0 : Set K) ≤ R := Subring.closure_mono (by
    intro z hz; simp [T, hz])
  have hR1 : flatGenerators K A ⊆ R := by
    intro z hz
    apply Subring.subset_closure
    have : z ∈ (T1 : Set K) := by rw [hT1]; exact hz
    simp [T, Finset.mem_coe.mp this]
  have hγu : IsRingUnit R γ :=
    ⟨hγ, Subring.subset_closure (by simp [T]), Subring.subset_closure (by simp [T])⟩
  refine ⟨T, fun k hk => ?_⟩
  have hne := trace_pow_ne_zero φ hN hi k
  rw [htr k hk] at hne ⊢
  have hs : (∑ x, F k x) ≠ 0 := right_ne_zero_of_mul hne
  exact isRingUnit_mul (isRingUnit_pow hγu k) (flat_elimination_core hR1 k (F k)
    (fun x hx => isRingUnit_mono hR0 (hu k x hx)) (hc k) hs)

/-- **Theorem 38.8 with its matrix**: let the core have unit diagonal and at least two classes.
If the problem is not hard and there is an actual pump, then there is an extremal pump `X` with
unit diagonal, and a number field `K` with an embedding `φ` and a matrix `N` over `K` whose image
is `X`, such that `X` (that is, the image of `N`) is positive semidefinite with two distinct
positive eigenvalues, and the traces of all powers of `N` are units of the ring generated by one
finite subset of `K`. -/
theorem exists_extremalPump_traceUnits_core (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hpump : HasActualPump P L.period) :
    ∃ X : Matrix (Fin L.order) (Fin L.order) ℝ, IsExtremalPump P L X ∧ (∀ a, X a a = 1) ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ)
        (N : Matrix (Fin L.order) (Fin L.order) K), N.map φ = X.map Complex.ofRealHom ∧
        ∃ (hN : (N.map φ).PosSemidef) (i j : Fin L.order),
          0 < hN.isHermitian.eigenvalues i ∧ 0 < hN.isHermitian.eigenvalues j ∧
          hN.isHermitian.eigenvalues i ≠ hN.isHermitian.eigenvalues j ∧
          ∃ T : Finset K, ∀ m : ℕ, 0 < m →
            IsRingUnit (Subring.closure (T : Set K)) (Matrix.trace (N ^ m)) := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  obtain ⟨X, hX, hone⟩ := exists_extremalPump_unitDiag hdiag nh hpump
  refine ⟨X, hX, hone, ?_⟩
  obtain ⟨⟨hpumpX, T, hT, c, hc, hTX⟩, -, -⟩ := id hX
  have nnX := hpumpX.1
  obtain ⟨psdX, -⟩ := hpumpX.2
  let i0 : Fin L.order := ⟨0, L.order_pos⟩
  have hTe : ∀ a b, P.field.complexEmbedding (res P L T a b) = c * (X a b : ℂ) := by
    intro a b
    have := congrFun (congrFun hTX a) b
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      using this
  set e := res P L T i0 i0
  have he : e ≠ 0 := by
    intro h0
    have := hTe i0 i0
    rw [show res P L T i0 i0 = 0 from h0, map_zero, hone] at this
    exact mul_ne_zero hc one_ne_zero this.symm
  set M := e⁻¹ • res P L T
  have hM : M.map P.field.complexEmbedding = ((1 : ℝ) : ℂ) • X.map Complex.ofRealHom := by
    ext a b
    simp only [M, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hTe,
      Complex.ofRealHom_eq_coe, e, hone]
    push_cast
    field_simp
  have hM1 : M.map P.field.complexEmbedding = X.map Complex.ofRealHom := by
    rw [hM]; simp
  have hpsd : (M.map P.field.complexEmbedding).PosSemidef := by
    rw [hM1]
    have h1 := SymPlGH.Hardness.Sorted.Channel.posSemidef_map_ofReal psdX
    have h2 : X.map Complex.ofRealHom = X.map ((↑) : ℝ → ℂ) := rfl
    rw [h2]
    exact h1
  have hflat : ¬ ∃ s : ℝ, M.map P.field.complexEmbedding * M.map P.field.complexEmbedding =
      (s : ℂ) • M.map P.field.complexEmbedding := by
    rintro ⟨s, hs⟩
    apply (isPump_iff nnX psdX).mp hpumpX
    refine ⟨s, ?_⟩
    ext a b
    have e1 := congrFun (congrFun hs a) b
    rw [hM1] at e1
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ofRealHom_eq_coe] at e1
    have e2 : ((∑ k, X a k * X k b : ℝ) : ℂ) = ((s * X a b : ℝ) : ℂ) := by
      push_cast
      exact e1
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact_mod_cast e2
  obtain ⟨K', _, _, j, φ', hφ', hexpM⟩ :=
    chartTraceExpansion_holds P L hdiag hord nh X hX M 1 one_pos hM
  have hmap : (M.map j).map φ' = M.map P.field.complexEmbedding := by
    ext a b
    simp only [Matrix.map_apply]
    exact RingHom.congr_fun hφ' (M a b)
  have hpsd' : ((M.map j).map φ').PosSemidef := by rw [hmap]; exact hpsd
  have hflat' : ¬ ∃ s : ℝ, (M.map j).map φ' * (M.map j).map φ' = (s : ℂ) • (M.map j).map φ' := by
    rw [hmap]; exact hflat
  obtain ⟨i, i', hi, hi', hii'⟩ :=
    SymPlGH.Hardness.Ordinary.exists_two_eigen_of_not_flat hpsd' hflat'
  obtain ⟨T', hT'⟩ := traceUnits_of_expansion φ' hpsd' i hi hexpM
  exact ⟨K', inferInstance, inferInstance, φ', M.map j, hmap.trans hM1, hpsd', i, i', hi, hi',
    hii', T', hT'⟩

end SymPlGH.Paper.TraceUnitExtremal
