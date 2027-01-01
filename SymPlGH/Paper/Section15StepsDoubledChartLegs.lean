module

public import SymPlGH.Paper.Section15StepsLiftsLetterHom
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutRealisable
public import SymPlGH.Paper.Section15StepsCapsUncutColsStrip
public import SymPlGH.Paper.Section15StepsCapsUncutRowsGluing
public import SymPlGH.Paper.Section15StepsStringPassagesProofContract
public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Paper.Section15StepsBundlesObjectShore
public import SymPlGH.Paper.Section15StepsDoubled
public import SymPlGH.Paper.Section15StepsDoubledPlace
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjectionsProductRealisable
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRealisable

/-!
# Lemma 15.61: the chart `χ` on the legs

The chart `χ (e_ψ ⊗ e_φ) = √f Q_ψ P_φ` of Lemma 15.61, read as a map `chartLegs` from the string `F_R F_L` of fine
classes to the string `V Vᵛ` of legs (a matrix `Y` of `End(V)` being the vector `y ⊗ η ↦ y ηᵀ` of `V Vᵛ`):

* `chartLegs_eq_hom`: `χ = √f cap_{Vᵛ V} (ȷ_R ⊗ ȷ_L)`, the cap of the two middle legs after the matrices of the fine
  classes on the legs;
* `chartLegs_hom`: `χ` is a map of carriers, natural for the passages of the coarse classes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)

/-- The string `F_R F_L` of fine classes. -/
abbrev chartWord : List FineLetter := [(true, false), (false, false)]

/-- The cap of the two middle legs `V (Vᵛ V) Vᵛ → V Vᵛ`. -/
def capMidTF : Matrix (strType q [true, false]) (strType q [true, false, true, false]) ℂ :=
  capStr (q := q) [true] [false] false

/-- The juxtaposition `V Vᵛ ⊗ V Vᵛ → V Vᵛ V Vᵛ`. -/
def appendTF : Matrix (strType q [true, false, true, false]) (strType q [true, false] × strType q [true, false]) ℂ :=
  appendMat (q := q) [true, false] [true, false]

/-- **The chart `χ` on the legs**: `χ(e_ψ ⊗ e_φ)(i, j) = √f (Q_ψ P_φ)(i, j)`, `Q_ψ`, `P_φ` the matrices of the fine
classes on the leg (`classDiag`). -/
def chartLegs : Matrix (strType q [true, false]) (stringWire d chartWord) ℂ :=
  Matrix.of fun w x => fineHostRoot pair.rightSupport pair.leftSupport *
    ∑ k : Fin q, classDiag M d true x.1 w.1 k * classDiag M d false x.2.1 k w.2.1

/-- The matrix of a fine class of rows on the leg is the fine row corner `P_φ`. -/
theorem classDiag_false_eq (φ : fineWire d false) : classDiag M d false φ = fineRowCorner S.charts.right φ := by
  ext x z
  rw [fineRowCorner_apply]
  simp only [classDiag, Matrix.diagonal_apply]
  by_cases h : x = z
  · subst h; simp
  · simp [h]

/-- The matrix of a fine class of columns on the leg is the fine column corner `Q_ψ`. -/
theorem classDiag_true_eq (ψ : fineWire d true) : classDiag M d true ψ = fineColumnCorner S.charts.left ψ := by
  ext x z
  rw [fineColumnCorner_apply]
  simp only [classDiag, normEdge, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, star_mul', Fintype.card_fin]
  have hr : star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹ = (q : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
    push_cast
    rfl
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [hr, ← hsq]
    ring
  · rw [mul_zero]

/-- **`χ = √f cap_{Vᵛ V} (ȷ_R ⊗ ȷ_L)`**, on the strings: the matrices of the two fine classes on the legs, juxtaposed,
and the cap of the two middle legs. -/
theorem chartLegs_eq_hom :
    chartLegs M d = fineHostRoot pair.rightSupport pair.leftSupport •
      (capMidTF (q := q) * appendTF (q := q) *
        (classLeg M d true ⊗ₖ classLeg M d false) *
        ((1 : Matrix (fineWire d true) (fineWire d true) ℂ) ⊗ₖ Carrier.rightUnitorMat (fineWire d false))) := by
  ext ⟨i, j, u⟩ ⟨ψ, φ, v⟩
  -- the cap of the middle legs is the sum of the insertions of `e_c ⊗ ē_c`
  have hcap : capMidTF (q := q) = ∑ c : Fin q, funMat (Corner.capIns (q := q) [true] [false] false c) :=
    Corner.capStr_eq_sum M [true] [false] false
  have hB : ∀ (K : Matrix (strType q [true, false] × strType q [true, false])
      (fineWire d true × (fineWire d false × Unit)) ℂ) (z : strType q [true, false, true, false])
      (x : fineWire d true × (fineWire d false × Unit)),
      (appendTF (q := q) * K) z x = K (strAppendEquiv (q := q) [true, false] [true, false] z) x := by
    intro K z x
    simp only [appendTF, appendMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hA : ∀ (y : strType q [true, false] × strType q [true, false]),
      ((classLeg M d true ⊗ₖ classLeg M d false) *
        ((1 : Matrix (fineWire d true) (fineWire d true) ℂ) ⊗ₖ Carrier.rightUnitorMat (fineWire d false))) y
          (ψ, φ, v) = classLeg M d true y.1 ψ * classLeg M d false y.2 φ := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single (ψ, φ)]
    · simp [Matrix.kroneckerMap_apply, Carrier.rightUnitorMat]
    · rintro ⟨ψ', φ'⟩ - hne
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Carrier.rightUnitorMat, Matrix.of_apply]
      by_cases h1 : ψ' = ψ
      · subst h1
        have h2 : φ' ≠ φ := fun h => hne (by rw [h])
        simp [h2, Ne.symm h2]
      · simp [h1]
    · simp
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hcap, Matrix.sum_mul]
  erw [Matrix.smul_apply, Matrix.sum_apply]
  show fineHostRoot pair.rightSupport pair.leftSupport * _ = fineHostRoot pair.rightSupport pair.leftSupport * _
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  erw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Corner.capIns (q := q) [true] [false] false c (i, j, u))]
  · erw [funMat_apply, if_pos rfl, one_mul, hB, hA]
    rfl
  · intro z _ hz
    erw [funMat_apply, if_neg hz, zero_mul]
  · simp

/-- **The chart `χ` on the legs is a map of carriers**: natural for the passages of the coarse classes through the
string `F_R F_L` of fine classes and through `V Vᵛ`. -/
theorem chartLegs_hom :
    Carrier.Hom (wordCarrier M d chartWord) ((shoreKindCharts M).strCarrier [true, false]) (chartLegs M d) := by
  rw [chartLegs_eq_hom]
  refine Carrier.Hom.smul _ ?_
  have hw : wordCarrier M d chartWord =
      (fineCarrier M d true).tensor ((fineCarrier M d false).tensor (CodeFamily.Carrier.unitC (shoreFamily M))) := by
    simp only [chartWord, wordCarrier, objLetterCarrier, Bool.false_eq_true, ite_false]; rfl
  rw [hw]
  have h1 : Carrier.Hom ((fineCarrier M d true).tensor ((fineCarrier M d false).tensor
        (CodeFamily.Carrier.unitC (shoreFamily M)))) ((fineCarrier M d true).tensor (fineCarrier M d false))
      ((1 : Matrix (fineWire d true) (fineWire d true) ℂ) ⊗ₖ Carrier.rightUnitorMat (fineWire d false)) :=
    (Carrier.Hom.id (fineCarrier M d true)).kron (Carrier.hom_rightUnitor (fineCarrier M d false))
  have h2 := (jmathLeg_hom M d true).kron (jmathLeg_hom M d false)
  have h3 : Carrier.Hom (((shoreKindCharts M).strCarrier [true, false]).tensor ((shoreKindCharts M).strCarrier [true, false]))
      ((shoreKindCharts M).strCarrier [true, false, true, false]) (appendTF (q := q)) :=
    appendMat_hom (shoreKindCharts M) [true, false] [true, false]
  have h4 : Carrier.Hom ((shoreKindCharts M).strCarrier [true, false, true, false])
      ((shoreKindCharts M).strCarrier [true, false]) (capMidTF (q := q)) := capStr_hom M [true] [false] false
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

/-- The basis vector `e_ψ ⊗ e_φ` of `F_R ⊗ F_L` for a letter of the string `F_R F_L`. -/
def chartBasis (x : stringWire d chartWord) : Matrix (fineWire d true × fineWire d false) Unit ℂ :=
  Matrix.of fun u _ => if u = (x.1, x.2.1) then 1 else 0

/-- **The entries of the chart on the legs are those of `χ(e_ψ ⊗ e_φ) = √f Q_ψ P_φ`.** -/
theorem chartLegs_apply (w : strType q [true, false]) (x : stringWire d chartWord) :
    chartLegs M d w x = doubledChart S.charts.right S.charts.left (chartBasis M d x) w.1 w.2.1 := by
  have e := doubledChart_single S.charts.right S.charts.left x.1 x.2.1
  rw [chartBasis, e, ← fineHostRoot_eq_sqrt S.charts.right S.charts.left]
  simp only [chartLegs, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, classDiag_true_eq,
    classDiag_false_eq]

/-- **The chart on the legs is an isometry**, from `F_R ⊗ F_L` into `V Vᵛ`. -/
theorem chartLegs_isometry : (chartLegs M d)ᴴ * chartLegs M d = 1 := by
  ext x y
  have h := doubledChart_isometry S.charts.right S.charts.left S.charts.rightForm S.charts.leftForm M.hadamard
    (chartBasis M d x) (chartBasis M d y)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, chartLegs_apply]
  set A := doubledChart S.charts.right S.charts.left (chartBasis M d x) with hA
  set B := doubledChart S.charts.right S.charts.left (chartBasis M d y) with hB
  have e1 : (∑ w : strType q [true, false], star (A w.1 w.2.1) * B w.1 w.2.1) =
      ∑ i, ∑ j, star (A i j) * B i j := by
    show (∑ w : Fin q × (Fin q × Unit), star (A w.1 w.2.1) * B w.1 w.2.1) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp
  have e2 : (Aᴴ * B).trace = ∑ i, ∑ j, star (A i j) * B i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [e1, ← e2, h]
  obtain ⟨x1, x2, ⟨⟩⟩ := x
  obtain ⟨y1, y2, ⟨⟩⟩ := y
  simp only [chartBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : x1 = y1
  · by_cases h2 : x2 = y2
    · subst h1; subst h2
      rw [if_pos (by rfl)]
      exact (Matrix.one_apply_eq (α := ℂ) (n := stringWire d chartWord) (x1, x2, PUnit.unit)).symm
    · rw [if_neg (fun h => h2 (congrArg (fun p => p.2) h).symm)]
      exact (Matrix.one_apply_ne (α := ℂ) (n := stringWire d chartWord)
        (fun h => h2 (congrArg (fun p => p.2.1) h))).symm
  · rw [if_neg (fun h => h1 (congrArg (fun p => p.1) h).symm)]
    exact (Matrix.one_apply_ne (α := ℂ) (n := stringWire d chartWord) (fun h => h1 (congrArg (fun p => p.1) h))).symm

/-- **The chart read on the pair of legs**: `χ̂ (i, j) x = χ(e_x)(i, j)`, the matrices of `End(V)` as vectors of
`V ⊗ Vᵛ`. -/
def chartHat : Matrix (Fin q × Fin q) (stringWire d chartWord) ℂ :=
  Matrix.of fun p x => doubledChart S.charts.right S.charts.left (chartBasis M d x) p.1 p.2

/-- **The chart on the legs is the chart on the pair of legs, read on `V Vᵛ`.** -/
theorem chartLegs_eq_legPair : chartLegs M d = legPair (q := q) * chartHat M d := by
  ext w x
  rw [Matrix.mul_apply, Finset.sum_eq_single (w.1, w.2.1)]
  · simp [legPair, chartHat, chartLegs_apply]
  · intro p _ hp
    simp only [legPair, Matrix.of_apply]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hp (by rw [h1, h2])
  · simp

/-- **`χ̂` is an isometry.** -/
theorem chartHat_isometry : (chartHat M d)ᴴ * chartHat M d = 1 := by
  ext x y
  have h := doubledChart_isometry S.charts.right S.charts.left S.charts.rightForm S.charts.leftForm M.hadamard
    (chartBasis M d x) (chartBasis M d y)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, chartHat, Matrix.of_apply]
  set A := doubledChart S.charts.right S.charts.left (chartBasis M d x) with hA
  set B := doubledChart S.charts.right S.charts.left (chartBasis M d y) with hB
  have e2 : (Aᴴ * B).trace = ∑ i, ∑ j, star (A i j) * B i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [Fintype.sum_prod_type, ← e2, h]
  obtain ⟨x1, x2, ⟨⟩⟩ := x
  obtain ⟨y1, y2, ⟨⟩⟩ := y
  simp only [chartBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : x1 = y1
  · by_cases h2 : x2 = y2
    · subst h1; subst h2
      rw [if_pos (by rfl)]
      exact (Matrix.one_apply_eq (α := ℂ) (n := stringWire d chartWord) (x1, x2, PUnit.unit)).symm
    · rw [if_neg (fun h => h2 (congrArg (fun p => p.2) h).symm)]
      exact (Matrix.one_apply_ne (α := ℂ) (n := stringWire d chartWord)
        (fun h => h2 (congrArg (fun p => p.2.1) h))).symm
  · rw [if_neg (fun h => h1 (congrArg (fun p => p.1) h).symm)]
    exact (Matrix.one_apply_ne (α := ℂ) (n := stringWire d chartWord) (fun h => h1 (congrArg (fun p => p.1) h))).symm

/-- `χ̂` read on a vector is the chart of the corresponding vector of `F_R ⊗ F_L`. -/
theorem chartHat_mulVec (w0 : Matrix (fineWire d true × fineWire d false) Unit ℂ) :
    chartHat M d *ᵥ (fun x : stringWire d chartWord => w0 (x.1, x.2.1) ()) =
      mat_vec (doubledChart S.charts.right S.charts.left w0) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, chartHat, Matrix.of_apply, mat_vec]
  have hb : ∀ x : stringWire d chartWord, doubledChart S.charts.right S.charts.left (chartBasis M d x) =
      fineHostRoot pair.rightSupport pair.leftSupport •
        (fineColumnCorner S.charts.left x.1 * fineRowCorner S.charts.right x.2.1) := by
    intro x
    rw [doubledChart, fineHostMat]
    congr 1
    rw [Finset.sum_eq_single (x.1, x.2.1)]
    · simp [chartBasis]
    · intro u _ hu
      simp [chartBasis, hu]
    · simp
  simp only [hb, doubledChart, fineHostMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  show (∑ x : fineWire d true × (fineWire d false × Unit), _) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique, Finset.sum_eq_single (a, b)]
  · simp only [chartBasis, Matrix.of_apply, if_true, mul_one]
    ring
  · intro u _ hu
    simp [chartBasis, hu]
  · simp

/-- **The chart is onto `𝖢`**: `χ̂ χ̂^* = Σ_c z_c ⊗ z_cᵀ`, the orthogonal projection onto the matrices of `𝖢`. -/
theorem chartHat_mul_conjTranspose {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) : chartHat M d * (chartHat M d)ᴴ = classPairSuper S.charts := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, -⟩ := hpc
  obtain ⟨-, -, hQh, -, -, hfix, hrange, -⟩ := doubledWire_at_place (M := M) sort lnum rnum hl hr a b ha hb
  have hch := (doubledWire_chart pair S.charts M.hadamard).2.2.2.2.2.2.2.2.2.1
  have hiso := chartHat_isometry M d
  set X := chartHat M d with hX
  set Q := classPairSuper S.charts with hQdef
  -- `Q χ̂ = χ̂`
  have h1 : Q * X = X := by
    ext p x
    have hcol : (fun p => X p x) = mat_vec (doubledChart S.charts.right S.charts.left (chartBasis M d x)) :=
      funext fun p => rfl
    have hmem : doubledChart S.charts.right S.charts.left (chartBasis M d x) ∈
        Section15Steps.doubledAlgebra S.charts.right S.charts.left := (hch _).2 ⟨_, rfl⟩
    have k := congrFun ((hfix _).2 hmem) p
    rw [← hcol] at k
    exact k
  -- `χ̂ χ̂^* Q = Q`
  have h2 : X * Xᴴ * Q = Q := by
    ext p k
    obtain ⟨Y, hY, hv⟩ := (hrange (Q *ᵥ Pi.single k 1)).1 ⟨_, rfl⟩
    obtain ⟨w0, rfl⟩ := (hch Y).1 hY
    have hw := chartHat_mulVec M d w0
    have hcolQ : (fun p => Q p k) = Q *ᵥ Pi.single k 1 := by
      funext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have e : (X * Xᴴ) *ᵥ (X *ᵥ fun x : stringWire d chartWord => w0 (x.1, x.2.1) ()) =
        X *ᵥ fun x : stringWire d chartWord => w0 (x.1, x.2.1) () := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hiso, Matrix.mul_one]
    rw [hw, ← hv] at e
    have k2 := congrFun e p
    rw [← hcolQ] at k2
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using k2
  have hPh : (X * Xᴴ)ᴴ = X * Xᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc X * Xᴴ = Q * (X * Xᴴ) := by rw [← Matrix.mul_assoc, h1]
    _ = (X * Xᴴ * Q)ᴴ := by rw [Matrix.conjTranspose_mul, hQh, hPh]
    _ = Q := by rw [h2, hQh]

/-- **The chart of the unit**: `χ(𝟙 ⊗ 𝟙) = √f · 1`, read on the legs: the row sums of `χ` are `√f` times the cup. -/
theorem chartLegs_rowSum (w : strType q [true, false]) :
    ∑ x, chartLegs M d w x =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) * if w.1 = w.2.1 then 1 else 0 := by
  have h := congrFun (chartHat_mulVec M d (doubledUnit (S := pair.rightSupport) (T := pair.leftSupport))) (w.1, w.2.1)
  have hu := doubledChart_unit S.charts.right S.charts.left M.hadamard
  rw [hu] at h
  simp only [Matrix.mulVec, dotProduct, doubledUnit, Matrix.of_apply, mul_one, mat_vec, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chartLegs_apply]
  rfl

theorem legPair_mul_conjTranspose : legPair (q := q) * (legPair (q := q))ᴴ = 1 := by
  ext w w'
  rw [Matrix.mul_apply, Finset.sum_eq_single (w.1, w.2.1)]
  · simp only [legPair, Matrix.conjTranspose_apply, Matrix.of_apply, and_self, if_true, one_mul]
    by_cases h : w'.1 = w.1 ∧ w'.2.1 = w.2.1
    · rw [if_pos h, star_one]
      obtain ⟨a, b, u⟩ := w
      obtain ⟨a', b', u'⟩ := w'
      obtain ⟨h1, h2⟩ := h
      have hu : u = u' := by cases u; cases u'; rfl
      simp only at h1 h2
      subst h1; subst h2; subst hu
      exact (Matrix.one_apply_eq (α := ℂ) (n := strType q [true, false]) _).symm
    · rw [if_neg h, star_zero]
      refine (Matrix.one_apply_ne (α := ℂ) (n := strType q [true, false]) ?_).symm
      intro hh
      exact h ⟨(congrArg (fun p => p.1) hh).symm, (congrArg (fun p => p.2.1) hh).symm⟩
  · intro p _ hp
    simp only [legPair, Matrix.of_apply]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hp (Prod.ext h1.symm h2.symm)
  · simp

/-- **The string `V Vᵛ` returning to the place is the chart's range**: `(V Vᵛ)^c = p 𝒩 ⊗ χ χ^*`. -/
theorem returning_chart {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    returning (shoreKindCharts M) sort pc [true, false] =
      listLeft (shoreFamily M) sort pc ⊗ₖ (chartLegs M d * (chartLegs M d)ᴴ) := by
  have hproj := chartHat_mul_conjTranspose M d hpc
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  obtain ⟨hret, -⟩ := doubledWire_at_place (M := M) sort lnum rnum hl hr a b ha hb
  have hhom : Carrier.Hom (M.L1.tensor M.Lv) ((shoreKindCharts M).strCarrier [true, false]) (legPair (q := q)) := by
    have h := (Carrier.Hom.id M.L1).kron (Carrier.hom_rightUnitor M.Lv).adjoint
    rw [← legPair_eq] at h
    exact h
  have hc := adjRight_carrierHom sort _ _ _ hhom (place (shoreFamily M) sort lnum rnum a b)
  have hu := legPair_mul_conjTranspose (q := q)
  set p := place (shoreFamily M) sort lnum rnum a b with hp
  set lp := legPair (q := q) with hlp
  have hR : adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false]) p =
      ((1 : Matrix _ _ ℂ) ⊗ₖ lp) * adjRight (shoreFamily M) sort (M.L1.tensor M.Lv) p *
        ((1 : Matrix _ _ ℂ) ⊗ₖ lpᴴ) := by
    rw [hc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hu, Matrix.one_kronecker_one,
      Matrix.mul_one]
  have hL : adjLeft (Y := strType q [true, false]) (shoreFamily M) sort p * ((1 : Matrix _ _ ℂ) ⊗ₖ lp) =
      ((1 : Matrix _ _ ℂ) ⊗ₖ lp) * adjLeft (Y := Fin q × Fin q) (shoreFamily M) sort p := by
    rw [adjLeft, adjLeft, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have e1 : returning (shoreKindCharts M) sort p [true, false] =
      ((1 : Matrix _ _ ℂ) ⊗ₖ lp) * returnProj (shoreFamily M) sort (M.L1.tensor M.Lv) p * ((1 : Matrix _ _ ℂ) ⊗ₖ lpᴴ) := by
    show adjLeft (shoreFamily M) sort p * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false]) p = _
    rw [hR, returnProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL]
    simp only [Matrix.mul_assoc]
  rw [e1]
  erw [hret]
  rw [chartLegs_eq_legPair, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc lp,
    ← Matrix.mul_assoc (chartHat M d), hproj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

section Realisable

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

open WordChart

include conj keep positive in
/-- **The cap of the two middle legs is realisable**, from `V Vᵛ V Vᵛ` to `V Vᵛ`. -/
theorem capMidTF_realisable :
    ((shoreKindCharts M).legString [true, false, true, false]).Realisable ((shoreKindCharts M).legString [true, false])
      (capMidTF (q := q)) := by
  have hL : ((shoreKindCharts M).legString [false, true]).Realisable ((shoreKindCharts M).legString [])
      (legCapVec q) := legStringCap_realisable (M := M) C positive conj keep false
  have hLt := hL.tensor (legString_wire (M := M) C positive [false])
  have sp2 := legString_split_realisable M positive [false, true] [false]
  have jn2 := legString_join_realisable M positive [] [false]
  have inner := (sp2.comp hLt).comp jn2
  have sp1 := legString_split_realisable M positive [true] [false, true, false]
  have jn1 := legString_join_realisable M positive [true] [false]
  have outer := (sp1.comp ((legString_wire (M := M) C positive [true]).tensor inner)).comp jn1
  refine outer.of_eq ?_
  have hsub : ∀ {Y Z Z' Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Z']
      [DecidableEq Z'] [Fintype Y'] [DecidableEq Y'] (A : Matrix Z Z' ℂ) (e : Y ≃ Z) (f : Y' ≃ Z'),
      A.submatrix e f = coordRelabel e * A * coordRelabel f.symm := by
    intro Y Z Z' Y' _ _ _ _ _ _ _ _ A e f
    rw [coordRelabel_mul, mul_coordRelabel, Equiv.symm_symm, Matrix.submatrix_submatrix]
    rfl
  unfold capMidTF capStr appendRightMap appendLeftMap
  rw [hsub, hsub]
  simp only [Matrix.mul_assoc]
  rfl

include positive in
/-- **The juxtaposition of two copies of `V Vᵛ` is realisable.** -/
theorem appendTF_realisable :
    (((shoreKindCharts M).legString [true, false]).tensor ((shoreKindCharts M).legString [true, false])).Realisable
      ((shoreKindCharts M).legString [true, false, true, false]) (appendTF (q := q)) := by
  refine (legString_join_realisable M positive [true, false] [true, false]).of_eq ?_
  ext y x
  rw [coordRelabel_apply]
  rfl

include xfer roots conj keep positive in
/-- **The chart `χ` on the legs is realisable**, from the string `F_R F_L` of fine classes to `V Vᵛ`. -/
theorem chartLegs_realisable :
    (stringWC M (d := d) chartWord).Realisable ((shoreKindCharts M).legString [true, false]) (chartLegs M d) := by
  have hw : stringWC M (d := d) chartWord =
      (fineWordAt M d true).tensor ((fineWordAt M d false).tensor (emptyWord (R := FramedCyclicPresentation.localPalette D period))) := by
    rw [stringWC_cons, stringWC_cons, stringWC_nil]; rfl
  rw [hw]
  have r1 := (fineWordAt_wire M xfer (d := d) true).tensor ((fineWordAt_wire M xfer (d := d) false).unitRight_symm)
  have j1 := jmathLeg_realisable M xfer conj keep d roots positive true
  have j2 := jmathLeg_realisable M xfer conj keep d roots positive false
  rw [fineWord_eq_fineWordAt] at j1 j2
  have r2 := j1.tensor j2
  have r3 := appendTF_realisable M positive
  have r4 := capMidTF_realisable M conj keep positive
  -- `√f` is a number of the field
  have hcard : Fintype.card (Fin q) = q := Fintype.card_fin q
  obtain ⟨rq, hrq⟩ := roots q le_rfl
  obtain ⟨ra, hra⟩ := roots (Fintype.card (Fin q) / pair.rightSupport.card)
    (by rw [hcard]; exact Nat.div_le_self _ _)
  obtain ⟨rb, hrb⟩ := roots (Fintype.card (Fin q) / pair.leftSupport.card)
    (by rw [hcard]; exact Nat.div_le_self _ _)
  have hemb : D.presentation.field.complexEmbedding (rq * ra⁻¹ * rb⁻¹) =
      fineHostRoot pair.rightSupport pair.leftSupport := by
    rw [map_mul, map_mul, map_inv₀, map_inv₀, hrq, hra, hrb, fineHostRoot]
    simp only [hadamardClassScale, Fintype.card_fin, balancedCopyScale]
    push_cast
    ring
  have hne : rq * ra⁻¹ * rb⁻¹ ≠ 0 := by
    intro h0
    have h1 := hemb
    rw [h0, map_zero] at h1
    exact fineHostRoot_ne_zero S.charts.right S.charts.left M.hadamard h1.symm
  have hall := (((r1.comp r2).comp r3).comp r4).smul hne
  rw [hemb] at hall
  refine hall.of_eq ?_
  rw [chartLegs_eq_hom]
  congr 1
  have hu : coordRelabel (Equiv.prodPUnit (fineWire d false)).symm = Carrier.rightUnitorMat (fineWire d false) := by
    ext y ⟨x, u⟩
    simp [coordRelabel_apply, Carrier.rightUnitorMat, eq_comm]
  rw [hu]
  simp only [Matrix.mul_assoc]
  rfl

end Realisable

end SymPlGH.Paper.Section15Steps
