module

public import SymPlGH.Problem.Paid.PaidCompensatedClassFamily
public import SymPlGH.Problem.Paid.PaidCompensatedPowerCurvature
public import SymPlGH.Problem.CompensatedComponentRank
public import SymPlGH.Problem.StrictUnitDiagonalTensor
public import SymPlGH.Problem.CompensatedPowerCubeComponent

/-!
# Full rank of one paid representative Gram component

The placed squared modulus is paid on the representative component.
Its subunit off-diagonal entries give a strict positive tensor chart.
The compensated samples then determine the phase in that chart and
establish nonsingularity of the representative Gram.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.MixedRootedClass
open SymPlGH.GHStatement (PublicFiniteQuery publicInputBits notTuringHard_of_publicFiniteQuery
  publicToOneLabelMixedFiniteQuery strictCubeChart_of_realPositivePublicNonhard)
open PlanarHom.Boolean
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

private theorem cubePositiveKernel_eq_realTensor {d : ℕ} (r : Fin d → ℝ)
    (x y : Cube d) :
    cubePositiveKernel r x y = (tensor r x y : ℂ) := by
  simp only [cubePositiveKernel, cubeCoordinateProduct, tensor, W, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  by_cases eq : x j = y j <;> simp [eq]

private theorem normalizedPhase_data_of_modulusTensor {d : ℕ}
    (N : Matrix (Cube d) (Cube d) ℂ) (r : Fin d → ℝ)
    (diag : ∀ x, N x x = 1) (hermitian : N.IsHermitian)
    (positive : ∀ j, 0 < r j)
    (read : ∀ x y, ‖N x y‖ ^ 2 = tensor r x y) :
    let phase : Matrix (Cube d) (Cube d) ℂ := fun x y => N x y / (‖N x y‖ : ℂ)
    (∀ x, phase x x = 1) ∧ (∀ x y, ‖phase x y‖ = 1) ∧ phase.IsHermitian ∧
      ∀ x y, N x y = phase x y * (tensor (fun i => Real.sqrt (r i)) x y : ℂ) := by
  let phase : Matrix (Cube d) (Cube d) ℂ := fun x y => N x y / (‖N x y‖ : ℂ)
  have modulusPos (x y : Cube d) : 0 < ‖N x y‖ := by
    have h := tensor_pos positive x y
    rw [← read] at h
    exact lt_of_le_of_ne (norm_nonneg _) (fun z => h.ne' (by rw [← z]; norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [diag]
  · intro x y
    change ‖N x y / (‖N x y‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (modulusPos x y).ne']
  · apply Matrix.IsHermitian.ext
    intro x y
    have h := hermitian.apply x y
    have normSame : ‖N y x‖ = ‖N x y‖ := by rw [← h, norm_star]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, h, normSame]
  · intro x y
    have root : tensor (fun i => Real.sqrt (r i)) x y = ‖N x y‖ := by
      apply (sq_eq_sq₀ (tensor_nonneg (fun _ => Real.sqrt_nonneg _) _ _)
        (norm_nonneg _)).mp
      rw [← tensor_pow, read]
      simp only [Real.sq_sqrt (le_of_lt (positive _))]
    change N x y = (N x y / (‖N x y‖ : ℂ)) *
      (tensor (fun i => Real.sqrt (r i)) x y : ℂ)
    rw [root, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (modulusPos x y).ne')]

/-- The paid normalized Gram gives full representative rank and a
strict positive cube chart with unit phase on each nonempty component. -/
theorem representativeGramComponent_structure_of_paidNormalizedGram
    {q b u dt n hostColours : ℕ} {A : Type} [Fintype A]
    (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (gram modulus : Fin b) (tag : Fin dt)
    (gramPlaced : B gram tag tag)
    (square : ∀ i j, F.complexEmbedding (M modulus i j) =
      ((‖F.complexEmbedding (M gram i j)‖ ^ 2 : ℝ) : ℂ))
    (S : Setoid (D tag)) (width : ℕ) (nonzeroWidth : 0 < width)
    (fibres : ∀ c : Quotient S, Fintype.card {x : D tag // Quotient.mk S x = c} = width)
    (ρ : D tag → ℂ) (unit : ∀ x, ‖ρ x‖ = 1)
    (N : Matrix (Quotient S) (Quotient S) ℂ)
    (gauge : ∀ x y : D tag, F.complexEmbedding (M gram x.val y.val) =
      (ρ x * star (ρ y)) * N (Quotient.mk S x) (Quotient.mk S y))
    (Ndiag : ∀ i, N i i = 1) (Nhermitian : N.IsHermitian)
    (Nstrict : ∀ i j, i ≠ j → ‖N i j‖ < 1)
    (Y : Fin n → Matrix (Quotient S) (Quotient S) F.K)
    (labels : Fin n → Fin b) (placed : ∀ l, B (labels l) tag tag)
    (reads : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (Quotient.mk S x) (Quotient.mk S y))
    (source : Fin n) (sourceReads : labels source = modulus)
    (component : Quotient S → A) (selected : A)
    (gramPreserves : ∀ i j, component i ≠ component j → N i j = 0)
    (preserves : ∀ l i j, component i ≠ component j → Y l i j = 0)
    (support : ∀ i j, Y source i j ≠ 0 ↔ component i = component j)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      publicInputBits.toFinEncoding (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    Function.Injective (N.submatrix
      (fun i : {i : Quotient S // component i = selected} => i.val)
      (fun i : {i : Quotient S // component i = selected} => i.val)).mulVec ∧
    (Nonempty {i : Quotient S // component i = selected} →
      ∃ (dim : ℕ) (chart : Cube dim ≃ {i : Quotient S // component i = selected})
        (rho : Fin dim → ℝ) (phase : Cube dim → ℂ),
        (∀ j, 0 < rho j ∧ rho j < 1) ∧ (∀ x, ‖phase x‖ = 1) ∧
        ∀ x y, N (chart x).val (chart y).val =
          phase x * (tensor rho x y : ℂ) * star (phase y)) := by
  let C := {i : Quotient S // component i = selected}
  by_cases inhabited : Nonempty C
  swap
  · let _ : IsEmpty C := not_nonempty_iff.mp inhabited
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun h => (inhabited h).elim⟩
  let _ : Nonempty C := inhabited
  let e := (Fintype.equivFin C).symm
  let _ : Nonempty (Fin (Fintype.card C)) := ⟨e.symm (Classical.choice inhabited)⟩
  let R : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
    fun i j => ‖N (e i).val (e j).val‖ ^ 2
  have source_read (i j : Quotient S) :
      F.complexEmbedding (Y source i j) = ((‖N i j‖ ^ 2 : ℝ) : ℂ) := by
    induction i using Quotient.inductionOn with
    | h x =>
      induction j using Quotient.inductionOn with
      | h y =>
        rw [← reads source x y, sourceReads, square, gauge, norm_mul, norm_mul,
          norm_star, unit, unit, one_mul, one_mul]
  have realSymmetric (i j : Fin (Fintype.card C)) : R i j = R j i := by
    change ‖N (e i).val (e j).val‖ ^ 2 = ‖N (e j).val (e i).val‖ ^ 2
    rw [← Nhermitian.apply (e i).val (e j).val, norm_star]
  let V : SymPlGH.GHStatement.Presentation (Fintype.card C) :=
    { field := F
      interaction := {
        table i j := Y source (e i).val (e j).val
        symmetric i j := by
          apply F.complexEmbedding.injective
          rw [source_read, source_read]
          congr 1
          exact realSymmetric i j } }
  have vRead (i j : Fin (Fintype.card C)) :
      V.field.complexEmbedding (V.interaction.table i j) = (R i j : ℂ) :=
    source_read (e i).val (e j).val
  let restricted := constantDomainSupportClassStructuredFiniteQuery F.planarHomBasis
    M U D B T labels tag placed (Quotient.mk S) width nonzeroWidth
    (fun c => (Nat.card_eq_fintype_card).trans (fibres c)) Y reads component selected
    preserves source support
  let aliased := binaryRelabelStructuredFiniteQuery F.planarHomBasis
    (fun _ : Fin 1 => source) (supportComponentTables Y component selected) Fin.elim0 (fun _ => 1)
  let reindex := PlanarHom.ActualTwins.reindexStructuredFiniteQuery F.planarHomBasis
    (supportComponentTables Y component selected source) (fun _ => 1) e
  have vQuery : PublicFiniteQuery V host :=
    available.comp (restricted.comp (aliased.comp (reindex.comp (publicToOneLabelMixedFiniteQuery V))))
  have vNotHard := notTuringHard_of_publicFiniteQuery V host vQuery notHard
  have rPos (i j : Fin (Fintype.card C)) : 0 < R i j := by
    have live := (support (e i).val (e j).val).mpr ((e i).property.trans (e j).property.symm)
    apply lt_of_le_of_ne (show 0 ≤ R i j from sq_nonneg _)
    intro eq
    apply live
    apply F.complexEmbedding.injective
    rw [source_read, map_zero]
    change (R i j : ℂ) = 0
    rw [← eq, Complex.ofReal_zero]
  have rDiag (i : Fin (Fintype.card C)) : R i i = 1 := by simp [R, Ndiag]
  have rStrict (i j : Fin (Fintype.card C)) (diff : i ≠ j) : R i j < 1 := by
    have strict := Nstrict (e i).val (e j).val
      ((Subtype.val_injective.comp e.injective).ne diff)
    change ‖N (e i).val (e j).val‖ ^ 2 < 1
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr strict
  obtain ⟨d, c, r, rBounds, rRead⟩ :=
    strictCubeChart_of_realPositivePublicNonhard V R vRead rPos rDiag rStrict vNotHard
  let chart := c.symm.trans e
  let Q : Matrix (Cube d) (Cube d) ℂ := N.submatrix
    (fun x => (chart x).val) (fun x => (chart x).val)
  have qRead (x y : Cube d) : ‖Q x y‖ ^ 2 = tensor r x y := by
    change R (c.symm x) (c.symm y) = _
    simpa only [Equiv.apply_symm_apply] using rRead (c.symm x) (c.symm y)
  have numerical := normalizedPhase_data_of_modulusTensor Q r (fun x => Ndiag (chart x).val)
    (Nhermitian.submatrix (fun x => (chart x).val)) (fun j => (rBounds j).1) qRead
  let phase : Matrix (Cube d) (Cube d) ℂ := fun x y => Q x y / (‖Q x y‖ : ℂ)
  obtain ⟨pDiag, pUnit, pHerm, decompose⟩ := numerical
  have modulusTensor (x y : Cube d) :
      ((‖N (chart x).val (chart y).val‖ ^ 2 : ℝ) : ℂ) = cubePositiveKernel r x y := by
    rw [cubePositiveKernel_eq_realTensor]
    exact congrArg Complex.ofReal (qRead x y)
  obtain ⟨G, φ, sample, _, sampleRead, paid⟩ := exists_paidCompensatedClassComponentFamily
    F M U D B T gram modulus tag gramPlaced square S width nonzeroWidth fibres ρ unit N
    gauge Y labels placed reads source sourceReads component selected gramPreserves preserves support
    available
  let Y' : Fin n → Matrix (Quotient S) (Quotient S) G.K := fun l i j => φ (Y l i j)
  let tables (power : ℕ) := supportComponentTables
    (appendOne Y' (sample power)) component selected
  have sampleRead' (power : ℕ) (x y : Cube d) :
      G.complexEmbedding (tables power (Fin.last n) (chart x) (chart y)) =
        (width : ℂ) * compensatedCubePowerSquare phase r power x y := by
    change G.complexEmbedding ((appendOne Y' (sample power))
      (Fin.last n) (chart x).val (chart y).val) = _
    rw [appendOne_aux, sampleRead,
      representativePowerCompensatedSquare_eq_cubeComponent N component selected
        gramPreserves chart r modulusTensor power x y]
    rfl
  have interval := cubePhase_flat_of_paid_positivePowerSamples host G tables (Fin.last n)
    chart width nonzeroWidth phase r (fun j => (rBounds j).1) (fun j => (rBounds j).2)
    pDiag pUnit pHerm sampleRead' paid notHard
  have qDet : Q.det ≠ 0 :=
    phasedCubeModulus_det_ne_zero_of_intervalLaw Q (fun i => Real.sqrt (r i)) phase
      (fun i => Real.sqrt_pos.mpr (rBounds i).1)
      (fun i => by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (rBounds i).1.le (rBounds i).2)
      decompose pUnit (fun x y => (pHerm.apply y x).symm) interval
  let H : Matrix C C ℂ := N.submatrix Subtype.val Subtype.val
  have hDet : H.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self chart H]
    exact qDet
  refine ⟨Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hDet)), fun _ => ?_⟩
  obtain ⟨phaseGauge,gaugeUnit,phaseRead⟩ := cubePhase_coboundary_of_intervalLaw
    phase pUnit (fun x y => (pHerm.apply y x).symm) interval
  refine ⟨d,chart,fun j => Real.sqrt (r j),phaseGauge,fun j =>
    ⟨Real.sqrt_pos.mpr (rBounds j).1, by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (rBounds j).1.le (rBounds j).2⟩,
    gaugeUnit,fun x y => ?_⟩
  change Q x y = _
  calc
    Q x y = phase x y * (tensor (fun a => Real.sqrt (r a)) x y : ℂ) := decompose x y
    _ = _ := by rw [phaseRead x y]; ring

end SymPlGH.TwoSorted
