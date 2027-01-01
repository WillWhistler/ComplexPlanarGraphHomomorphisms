module

public import SymPlGH.Hardness.Ordinary.ScalarLines

/-!
# The extremal pump and the chart interface

Corollary 31.5, with Lemma 34.1, and the statement of Theorem 30.1 as one proposition.

* `classPump_of_actualPump`: an actual pump at the period (on physical
  colours) gives a pump on classes, the class matrix of the same table.
  Pumps are characterized by `isPump_iff`: a nonnegative positive
  semidefinite matrix is a pump exactly when no scalar `s` has `N² = sN`.
* `exists_extremalPump`: if some actual full-row class pump exists, one
  of them maximizes the ratio of the number of twin classes to the number
  of support components (the support-to-twin ratio `f/t` of Section 34, written
  so that it is defined without uniformity) and, at that ratio, the rank.
* `GradedChart`: Sections 37 and 38 as one proposition, from the
  selected pump to a trace-unit pump.
* `ordinaryChartTraceUnits_of`: `OrdinaryChartTraceUnits` from the diamond
  completion of Lemma 34.1 (`DiamondCompletion`) and `GradedChart`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.TwoSorted SymPlGH
open scoped BigOperators Matrix ComplexOrder

/-! ### Pumps by the square test -/

section Square

variable {C : Type} [Fintype C] [DecidableEq C]

/-- A real symmetric matrix with `N² = sN` has every nonzero eigenvalue
equal to `s`. -/
theorem eigen_eq_of_sq_eq_smul {N : Matrix C C ℝ} (hN : N.IsHermitian) {s : ℝ} (h : N * N = s • N)
    (i : C) (hi : hN.eigenvalues i ≠ 0) : hN.eigenvalues i = s := by
  let v : C → ℝ := ⇑(hN.eigenvectorBasis i)
  have hv : N *ᵥ v = hN.eigenvalues i • v := hN.mulVec_eigenvectorBasis i
  have hvne : v ≠ 0 := by
    intro h0
    apply (hN.eigenvectorBasis).orthonormal.ne_zero i
    ext x
    exact congrFun h0 x
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hvne
  have e := congrArg (fun w => w x) (congrArg (· *ᵥ v) h)
  simp only [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at e
  have e2 : hN.eigenvalues i * (hN.eigenvalues i * v x) = s * (hN.eigenvalues i * v x) := e
  exact mul_right_cancel₀ (mul_ne_zero hi hx) (by linear_combination e2)

/-- **Pumps by the square test.** A nonnegative positive semidefinite real
matrix is a pump exactly when it is not a scaled idempotent. -/
theorem isPump_iff {N : Matrix C C ℝ} (nn : ∀ i j, 0 ≤ N i j) (psd : N.PosSemidef) :
    IsPump N ↔ ¬ ∃ s : ℝ, N * N = s • N := by
  constructor
  · rintro ⟨-, psd', i, j, hi, hj, hij⟩ ⟨s, hs⟩
    exact hij ((eigen_eq_of_sq_eq_smul psd'.isHermitian hs i hi.ne').trans
      (eigen_eq_of_sq_eq_smul psd'.isHermitian hs j hj.ne').symm)
  · intro h
    by_contra hp
    exact h (exists_sq_eq_smul_of_not_isPump N nn psd hp)

end Square

/-! ### Pumps on classes -/

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

attribute [local instance] field_charZero

/-- The real form of an even class matrix: a pump on classes that is a
nonzero complex multiple of the class matrix of an even actual binary. -/
def ClassActualPump (P : Presentation q) (L : OrdLift P)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) : Prop :=
  IsPump X ∧ ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
    (res P L T).map P.field.complexEmbedding = c • X.map Complex.ofRealHom

/-- No zero row. -/
def FullRow {n : Type} (X : Matrix n n ℝ) : Prop := ∀ i, ∃ j, X i j ≠ 0

/-- The number of twin classes (distinct rows). -/
def twinCount {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) : ℕ :=
  (Finset.univ.image fun i => X i).card

/-- The number of support components (components of the graph of nonzero
entries). -/
def supportCount {n : Type} (X : Matrix n n ℝ) : ℕ :=
  Nat.card (SimpleGraph.fromRel fun i j => X i j ≠ 0).ConnectedComponent

/-- The support-to-twin ratio `f / t` of Section 34, as the number of twin
classes over the number of support components (equal to `f / t` when both
relations are uniform). -/
def pumpRatio {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) : ℚ :=
  (twinCount X : ℚ) / supportCount X

/-- **The selected pump** (Lemma 34.1): an actual full-row
pump on classes of maximal ratio and, at that ratio, of maximal rank. -/
def IsExtremalPump (P : Presentation q) (L : OrdLift P)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) : Prop :=
  ClassActualPump P L X ∧ FullRow X ∧
    ∀ Y, ClassActualPump P L Y → FullRow Y →
      pumpRatio Y < pumpRatio X ∨ (pumpRatio Y = pumpRatio X ∧ Y.rank ≤ X.rank)

/-- The number of twin classes is at most the number of colours. -/
theorem twinCount_le {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    twinCount X ≤ Fintype.card n :=
  Finset.card_image_le.trans (by simp)

/-- The number of support classes is at most the number of colours. -/
theorem supportCount_le {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    supportCount X ≤ Fintype.card n := by
  unfold supportCount
  have hs : Function.Surjective
      (fun i : n => (SimpleGraph.fromRel fun i j => X i j ≠ 0).connectedComponentMk i) := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩
  have := Nat.card_le_card_of_surjective _ hs
  simpa using this

/-- **Lemma 34.1, existence of the selection**: both
choices are attained since the possible integers are bounded by `q`. -/
theorem exists_extremalPump {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) (hfull : FullRow X) : ∃ N, IsExtremalPump P L N := by
  classical
  let S : Set (Matrix (Fin L.order) (Fin L.order) ℝ) := {Y | ClassActualPump P L Y ∧ FullRow Y}
  let f : Matrix (Fin L.order) (Fin L.order) ℝ → ℚ ×ₗ ℕ := fun Y => toLex (pumpRatio Y, Y.rank)
  let r := L.order
  let box : Finset (ℚ ×ₗ ℕ) :=
    ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)) ×ˢ Finset.range (r + 1)).image
      fun p => toLex (((p.1.1 : ℚ) / p.1.2), p.2)
  have hfin : (f '' S).Finite := by
    apply (box.finite_toSet).subset
    rintro _ ⟨Y, -, rfl⟩
    simp only [box, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    refine ⟨((twinCount Y, supportCount Y), Y.rank), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · show twinCount Y < L.order + 1
      have := twinCount_le Y; rw [Fintype.card_fin] at this; omega
    · show supportCount Y < L.order + 1
      have := supportCount_le Y; rw [Fintype.card_fin] at this; omega
    · show Y.rank < L.order + 1
      have := Y.rank_le_card_width; rw [Fintype.card_fin] at this; omega
  have hne : (f '' S).Nonempty := ⟨_, X, ⟨hX, hfull⟩, rfl⟩
  obtain ⟨m, ⟨N, hN, rfl⟩, hmax⟩ := hfin.exists_maximal hne
  refine ⟨N, hN.1, hN.2, fun Y hY hYf => ?_⟩
  have hle : f Y ≤ f N := by
    rcases le_total (f Y) (f N) with h | h
    · exact h
    · exact hmax ⟨Y, ⟨hY, hYf⟩, rfl⟩ h
  have := Prod.Lex.toLex_le_toLex.mp hle
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2⟩

/-- An actual pump at the period gives a pump on classes, read on one
representative per class. -/
theorem classPump_of_actualPump {t : Matrix (Fin q) (Fin q) P.field.K}
    (ht : t ∈ ordinaryExactTables (edge P) L.period) {N : Matrix (Fin q) (Fin q) ℝ} {c : ℂ}
    (hc : c ≠ 0) (hN : IsPump N) (htN : t.map P.field.complexEmbedding = c • N.map Complex.ofRealHom) :
    ClassActualPump P L (N.submatrix (classRep P L) (classRep P L)) := by
  have htl := exactTable_mem_lib ht
  have nn := hN.1
  obtain ⟨psd, -⟩ := hN.2
  have hNe : ∀ x y, (N x y : ℂ) = c⁻¹ * P.field.complexEmbedding (t x y) := by
    intro x y
    have := congrFun (congrFun htN x) y
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe] at this
    rw [this]; field_simp
  -- `N` is twin constant
  have htw : ∀ x y, N x y = N (classRep P L (L.rowClass x)) (classRep P L (L.rowClass y)) := by
    intro x y
    have e := congrArg P.field.complexEmbedding (eq_res_of_even htl.2.1 htl.2.2 x y)
    apply Complex.ofReal_injective
    rw [hNe, hNe, e]
    rfl
  set X := N.submatrix (classRep P L) (classRep P L)
  have hXnn : ∀ i j, 0 ≤ X i j := fun i j => nn _ _
  have hXpsd : X.PosSemidef := psd.submatrix _
  refine ⟨(isPump_iff hXnn hXpsd).mpr ?_, t, htl, c, hc, ?_⟩
  · rintro ⟨s, hs⟩
    have hsq : N * N = ((L.rowSize : ℝ) * s) • N := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum : ∑ z, N x z * N z y = ∑ z, (fun a => X (L.rowClass x) a * X a (L.rowClass y))
          (L.rowClass z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [htw x z, htw z y]
        simp [X]
      have hs2 : ∑ z, (fun a => X (L.rowClass x) a * X a (L.rowClass y)) (L.rowClass z) =
          L.rowSize • ∑ a, (fun a => X (L.rowClass x) a * X a (L.rowClass y)) a :=
        L.toPeriodicLift.sum_rowClass (fun a => X (L.rowClass x) a * X a (L.rowClass y))
      rw [hsum, hs2, nsmul_eq_mul]
      have e := congrFun (congrFun hs (L.rowClass x)) (L.rowClass y)
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e
      rw [e, htw x y]
      simp only [X, Matrix.submatrix_apply]
      ring
    exact (isPump_iff nn psd).mp hN ⟨_, hsq⟩
  · ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, res, X, Matrix.submatrix_apply,
      Complex.ofRealHom_eq_coe]
    rw [hNe]
    field_simp

/-! ### The interface -/

/-- **(for Lemma 34.1) with 3.1** (diamond completion): at a nonhard sheet with
normalized diagonal, an actual pump on classes gives an actual full-row
pump on classes. -/
def DiamondCompletion : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → ¬ IsTuringHard P →
    ∀ X, ClassActualPump P L X → ∃ Y, ClassActualPump P L Y ∧ FullRow Y

/-- **The graded chart** (for Theorem 38.8): at a nonhard sheet with normalized diagonal and order
at least two, the selected pump of Corollary 31.5 yields a trace-unit
pump. -/
def GradedChart : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ N, IsExtremalPump P L N → HasTraceUnitPump

/-- **(Corollary 31.5) and Chart**: `OrdinaryChartTraceUnits` from the
diamond completion and the graded chart. -/
theorem ordinaryChartTraceUnits_of (diamond : DiamondCompletion) (chart : GradedChart) :
    OrdinaryChartTraceUnits := by
  intro q P L hdiag hord nh hpump
  obtain ⟨t, ht, N, c, hc, hN, htN⟩ := hpump
  have hX := classPump_of_actualPump (L := L) ht hc hN htN
  obtain ⟨Y, hY, hYf⟩ := diamond P L hdiag nh _ hX
  obtain ⟨N', hN'⟩ := exists_extremalPump hY hYf
  exact chart P L hdiag hord nh N' hN'

end SymPlGH.Hardness.Ordinary
