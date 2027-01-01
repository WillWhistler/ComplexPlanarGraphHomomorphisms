module

public import SymPlGH.Core.GramComponentRowSumSpace
public import SymPlGH.Problem.Paid.PaidOriginalQuotientRank
public import SymPlGH.Problem.Paid.PaidWeightedGramCaps

/-!
# Weighted top charts for a paid zero-free block

The unit normalization determines the support and phase of a
Gram matrix. A diagonal similarity by the original row amplitudes
times those phases gives the weighted modulus kernel. The ordered
transpose gives the corresponding construction on the other shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Core
open scoped Classical Matrix

/-- For a matrix with nonzero rows, the Gram matrix `A Aᴴ` factors as the row norms times the unit
    normalized row Gram matrix. -/
theorem originalGram_amplitude_factor {X Y : Type} [Fintype Y]
    (A : Matrix X Y ℂ) (live : ∀ x, ∃ y, A x y ≠ 0) (x y : X) :
    (A * Aᴴ) x y = (Real.sqrt (rowSquaredNorm A x) : ℂ) * unitNormalizedRowGram A x y *
      (Real.sqrt (rowSquaredNorm A y) : ℂ) := by
  let amplitude (v : X) : ℂ := Real.sqrt (rowSquaredNorm A v)
  have nonzero (v : X) : amplitude v ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (rowSquaredNorm_positive A v (live v))).ne'
  have restore (v : X) (a : Y) : A v a = amplitude v * unitNormalizedRows A v a := by
    change A v a = amplitude v * ((inverseRowNorm A v : ℂ) * A v a)
    rw [inverseRowNorm, Complex.ofReal_inv]
    change A v a = amplitude v * ((amplitude v)⁻¹ * A v a)
    rw [← mul_assoc,mul_inv_cancel₀ (nonzero v),one_mul]
  change (∑ a : Y, A x a * star (A y a)) =
    amplitude x * (∑ a : Y, unitNormalizedRows A x a * star (unitNormalizedRows A y a)) * amplitude y
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [restore x a,restore y a,star_mul]
  have realAmplitude : star (amplitude y) = amplitude y := by
    change star ((Real.sqrt (rowSquaredNorm A y) : ℝ) : ℂ) = _
    rw [Complex.star_def,Complex.conj_ofReal]
  rw [realAmplitude]
  ring

/-- Scaling live rows to unit norm leaves the exact Gram support. -/
theorem unitNormalizedRowGram_ne_zero_iff {X Y : Type} [Fintype Y]
    (A : Matrix X Y ℂ) (live : ∀ x, ∃ y, A x y ≠ 0) (x y : X) :
    unitNormalizedRowGram A x y ≠ 0 ↔ (A * Aᴴ) x y ≠ 0 := by
  rw [originalGram_amplitude_factor A live]
  have nonzero (t : X) : (Real.sqrt (rowSquaredNorm A t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (rowSquaredNorm_positive A t (live t))).ne'
  exact ⟨fun nz => mul_ne_zero (mul_ne_zero (nonzero x) nz) (nonzero y),
    fun nz zero => nz (by rw [zero,mul_zero,zero_mul])⟩

/-- Use the original row norms in the top eigenspace gauge. -/
def NormalizedGramComponentChart.weightedRowGramChart {X Y : Type} [Fintype X] [Fintype Y]
    {A : Matrix X Y ℂ} (C : NormalizedGramComponentChart A)
    (live : ∀ x, ∃ y, A x y ≠ 0)
    (cap : ℝ) (positive : 0 < cap) (rows : ∀ x, (∑ y, weightedNormalizedGramKernel A x y) = cap) :
    GramComponentRowSumChart (A * Aᴴ) (Fin C.count) := by
  let amplitude (x : X) : ℂ := Real.sqrt (rowSquaredNorm A x)
  let gauge (x : X) := amplitude x * C.phase x
  have normPos (x : X) : 0 < rowSquaredNorm A x := rowSquaredNorm_positive A x (live x)
  have amplitudeLive (x : X) : amplitude x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (normPos x)).ne'
  have unitPhase (x : X) : C.phase x * star (C.phase x) = 1 := by
    simpa only [Complex.star_def, C.phaseNorm, Complex.ofReal_one, one_pow] using Complex.mul_conj' (C.phase x)
  have gaugeLive (x : X) : gauge x ≠ 0 :=
    mul_ne_zero (amplitudeLive x) (gauge_ne_zero_of_unit _ (unitPhase x))
  have square (x : X) : amplitude x ^ 2 = (rowSquaredNorm A x : ℂ) := by
    change ((Real.sqrt (rowSquaredNorm A x) : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow,Real.sq_sqrt (normPos x).le]
  refine {
    component := C.component
    onto := C.component_surjective
    gauge := gauge
    gaugeLive := gaugeLive
    kernel := weightedNormalizedGramKernel A
    nonnegative := fun x y => mul_nonneg (norm_nonneg _) (normPos y).le
    support := fun x y => (mul_pos_iff_of_pos_right (normPos y)).trans (norm_pos_iff.trans (C.support x y))
    read := ?_
    cap := cap
    positiveCap := positive
    rowCap := rows }
  intro x y
  apply (eq_mul_inv_iff_mul_eq₀ (gaugeLive y)).mpr
  rw [originalGram_amplitude_factor A live, C.phased x y]
  simp only [gauge,weightedNormalizedGramKernel,Complex.ofReal_mul]
  calc
    _ = amplitude x * C.phase x * (‖unitNormalizedRowGram A x y‖ : ℂ) *
        (amplitude y ^ 2) * (C.phase y * star (C.phase y)) := by ring
    _ = _ := by rw [unitPhase, mul_one, square, mul_assoc _ (‖unitNormalizedRowGram A x y‖ : ℂ)]

set_option backward.isDefEq.respectTransparency false in
/-- The left Gram of a paid zero-free placed block has one
top eigendirection with full support on each component. -/
theorem paidZeroFreeBlock_leftWeightedGramChart
    {q b u dt hostColours : ℕ} (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M old i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j => F.complexEmbedding (M old i.val j.val)
    ∃ n, Nonempty (GramComponentRowSumChart (A * Aᴴ) (Fin n)) := by
  obtain ⟨_,_,⟨C⟩⟩ := paidZeroFreeBlock_rowGramStructure host F M U D B T old rowTag colTag
    placed zeroFree available notHard
  obtain ⟨cap,positive,rows⟩ := weightedNormalizedRowGramCaps_constant host F M U D B T
    old rowTag colTag placed zeroFree available notHard
  have live (x : D rowTag) : ∃ y : D colTag, F.complexEmbedding (M old x.val y.val) ≠ 0 := by
    let y : D colTag := Classical.choice inferInstance
    exact ⟨y,(map_ne_zero F.complexEmbedding).mpr (zeroFree x y)⟩
  exact ⟨C.count,⟨C.weightedRowGramChart live cap positive rows⟩⟩

private def conjugatedChart {X I : Type} [Fintype X] {H : Matrix X X ℂ}
    (C : GramComponentRowSumChart H I) : GramComponentRowSumChart (H.map (starRingEnd ℂ)) I where
  component := C.component
  onto := C.onto
  gauge x := star (C.gauge x)
  gaugeLive x := star_ne_zero.mpr (C.gaugeLive x)
  kernel := C.kernel
  nonnegative := C.nonnegative
  support := C.support
  read x y := by
    change star (H x y) = _
    rw [C.read x y,star_mul,star_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
    ring
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap := C.rowCap

private theorem transpose_leftGram_conjugated {X Y : Type} [Fintype X]
    (A : Matrix X Y ℂ) :
    (Aᵀ * (Aᵀ)ᴴ).map (starRingEnd ℂ) = Aᴴ * A := by
  ext i j
  change (starRingEnd ℂ) (∑ x : X, A x i * star (A x j)) = ∑ x : X, star (A x i) * A x j
  rw [map_sum]
  simp only [map_mul,starRingEnd_apply,star_star]

set_option backward.isDefEq.respectTransparency false in
/-- The opposite chart is paid by ordered transposition of the
placed source, then conjugation of the resulting top chart. -/
theorem paidZeroFreeBlock_rightWeightedGramChart
    {q b u dt hostColours : ℕ} (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M old i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j => F.complexEmbedding (M old i.val j.val)
    ∃ n, Nonempty (GramComponentRowSumChart (Aᴴ * A) (Fin n)) := by
  let A : Matrix (D rowTag) (D colTag) ℂ := fun i j => F.complexEmbedding (M old i.val j.val)
  let N := appendOne M (M old)ᵀ
  let NB := appendOne B (fun x y => B old y x)
  let rev := Fin.last b
  have revPlaced : NB rev colTag rowTag := by
    simpa only [NB,rev,appendOne_aux] using placed
  have revZeroFree (j : D colTag) (i : D rowTag) : N rev j.val i.val ≠ 0 := by
    simpa only [N,rev,appendOne_aux,Matrix.transpose_apply] using zeroFree i j
  let query := available.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    F.planarHomBasis M U D B T old colTag)
  obtain ⟨n,⟨C⟩⟩ := paidZeroFreeBlock_leftWeightedGramChart host F N U D NB T rev colTag rowTag
    revPlaced revZeroFree query notHard
  let A' : Matrix (D colTag) (D rowTag) ℂ := fun j i => F.complexEmbedding (N rev j.val i.val)
  have read : A' = Aᵀ := by
    funext j i
    simp only [A',N,rev,appendOne_aux,Matrix.transpose_apply,A]
  change GramComponentRowSumChart (A' * (A')ᴴ) (Fin n) at C
  rw [read] at C
  exact ⟨n,⟨transpose_leftGram_conjugated A ▸ conjugatedChart C⟩⟩

end SymPlGH.TwoSorted
