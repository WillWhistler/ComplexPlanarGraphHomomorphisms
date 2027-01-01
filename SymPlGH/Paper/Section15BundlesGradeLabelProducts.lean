module

public import SymPlGH.Paper.Section15BundlesGradeLabelObjects
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Paper.Section15GradeLabelSelfPassage

@[expose] public section

/-!
# Section 15.11, Lemma 15.67 (5c): the product and the unit of the label wire of the grades

The label wire of the grades of a side, the object `𝒜 ⊂ F F^∨ = End(F)` of grade zero read in the basis
`e_γ = r^{-1/2} vec P_γ` of its labels (`gradeLabelRange`), carries the copying product `e_γ ⊗ e_γ' ↦ [γ = γ'] e_γ`
and the unit `Σ_γ e_γ`, a special dagger Frobenius algebra (`gradeLabel_laws`). Up to the factor `r^{-1/2}` the
product is the multiplication of matrices, the contraction of the two middle letters of `F F^∨ F F^∨` by the cup
(`gradeLabelMul_F0`); up to the factor `r^{1/2}` the unit is the cup of `F F^∨` (`gradeLabelBundle_unit_F0`): nonzero
multiples of maps of `𝔉₀`.

* `F0Map.of_raw`: a map `ι'^* g ι` between objects of grade zero, `g` a map of `𝔉₁` between their strings, is a map
  of `𝔉₀` (`g` cut by the projections onto the two objects);
* `gradeLabelMul`, `gradeLabelUnit`, `gradeLabel_laws`: the product, the unit and their laws;
* `gradeLabelMul_F0`, `gradeLabelBundle_mul_F0`, `gradeLabelBundle_unit_F0`: they are nonzero multiples of maps of
  `𝔉₀`;
* `gradeLabel_self`, `gradeLabelBundle_self`: the product is unchanged when preceded by the passage of the object
  through itself, which is the symmetry `σ_{b b}` of the label wire (`gradeLabelCross_eq`);
* `gradeLabelBundle_productData`: the four together.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Objects

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- The projection onto an object of grade zero is a map of `𝔉₁` of its string. -/
theorem GradeZeroRange.fineMap_proj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X : GradeZeroRange M d sort pc FP) : FineMap M d sort pc FP X.word X.word (X.incl * X.inclᴴ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := X.range_facts xfer conj keep
  exact FineMap.objProj X.word (GradeZeroString.ofActual d X.word (gradeZeroProj_actual d X.word)) _ h1 h2 h3 h4 h5

/-- **A map `ι'^* g ι` between objects of grade zero, for a map `g` of `𝔉₁` between their strings, is a map of
`𝔉₀`**: `g` cut by the projections onto the two objects carries the one range into the other. -/
theorem F0Map.of_raw (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X X' : GradeZeroRange M d sort pc FP) {g : Matrix (stringWire d X'.word) (stringWire d X.word) ℂ}
    (hg : FineMap M d sort pc FP X.word X'.word g) : F0Map X X' (X'.inclᴴ * g * X.incl) := by
  have hE := X.fineMap_proj xfer conj keep
  have hE' := X'.fineMap_proj xfer conj keep
  have iE : (X.incl * X.inclᴴ) * (X.incl * X.inclᴴ) = X.incl * X.inclᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.inclᴴ, X.iso, Matrix.one_mul]
  have iE' : (X'.incl * X'.inclᴴ) * (X'.incl * X'.inclᴴ) = X'.incl * X'.inclᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X'.inclᴴ, X'.iso, Matrix.one_mul]
  refine ⟨(X'.incl * X'.inclᴴ) * (g * (X.incl * X.inclᴴ)), (hE.comp hg).comp hE', ?_, ?_⟩
  · rw [Matrix.mul_assoc (X'.incl * X'.inclᴴ), Matrix.mul_assoc g, iE,
      ← Matrix.mul_assoc (X'.incl * X'.inclᴴ) (X'.incl * X'.inclᴴ), iE']
  · simp only [Matrix.mul_assoc]
    rw [X.iso, Matrix.mul_one, ← Matrix.mul_assoc X'.inclᴴ X'.incl, X'.iso, Matrix.one_mul]

variable (d) in
/-- **The multiplication of matrices on `F F^∨`**: the cup of the two middle letters of `F F^∨ F F^∨`. -/
def labelContract (b : Bool) :
    Matrix (fineWire d b × (fineWire d b × Unit))
      (fineWire d b × (fineWire d b × (fineWire d b × (fineWire d b × Unit)))) ℂ :=
  show Matrix (stringWire d ([(b, false)] ++ ([] ++ [(b, true)])))
    (stringWire d ([(b, false)] ++ ([(b, true), (b, !true)] ++ [(b, true)]))) ℂ from
  ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
      (((strCup d b true)ᴴ ⊗ₖ (1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ)).submatrix
        (stringAppendEquiv d [] [(b, true)]) (stringAppendEquiv d [(b, true), (b, !true)] [(b, true)]))).submatrix
    (stringAppendEquiv d [(b, false)] ([] ++ [(b, true)]))
    (stringAppendEquiv d [(b, false)] ([(b, true), (b, !true)] ++ [(b, true)]))

theorem labelContract_fineMap (b : Bool) :
    FineMap M d sort pc FP ([(b, false)] ++ ([(b, true), (b, !true)] ++ [(b, true)]))
      ([(b, false)] ++ ([] ++ [(b, true)])) (labelContract d b) :=
  FineMap.juxt (FineMap.id [(b, false)]) (FineMap.juxt (FineMap.adjoint (FineMap.cup b true)) (FineMap.id [(b, true)]))

theorem labelContract_apply (b : Bool) (x w x1 y1 x2 y2 : fineWire d b) :
    labelContract d b (x, (w, ())) (x1, (y1, (x2, (y2, ())))) =
      if x = x1 ∧ y1 = x2 ∧ w = y2 then 1 else 0 := by
  show (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (x, ()) (x1, ()) *
      (star (if y1 = x2 then (1 : ℂ) else 0) * (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (w, ())
        (y2, ())) = _
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  by_cases h1 : x = x1 <;> by_cases h2 : y1 = x2 <;> by_cases h3 : w = y2 <;> simp [h1, h2, h3]

theorem gradeLabelIso_apply (b : Bool) (x y : fineWire d b) (a : Fin (fineCount d b)) :
    gradeLabelIso d b (x, (y, ())) a = ((Real.sqrt (fineRank d b) : ℝ) : ℂ)⁻¹ * fineLabel d b a x y := by
  unfold gradeLabelIso
  rw [Matrix.submatrix_apply, d.B_eq_atomColMat b]
  try rfl

/-- The sum `Σ_{x,w,y} conj P_a(x,w) P_c(x,y) P_c'(y,w) = [a = c = c'] r`. -/
theorem label_triple_sum (b : Bool) (a c c' : Fin (fineCount d b)) :
    ∑ x : fineWire d b, ∑ w : fineWire d b, ∑ y : fineWire d b,
      star (fineLabel d b a x w) * (fineLabel d b c x y * fineLabel d b c' y w) =
      if c = a ∧ c' = a then ((fineRank d b : ℕ) : ℂ) else 0 := by
  have hm := (d.D b).codeAtom_mul c c'
  have hmul : ∀ x w, ∑ y, fineLabel d b c x y * fineLabel d b c' y w =
      (if c = c' then fineLabel d b c x w else 0) := fun x w => by
    have e := congrFun (congrFun hm x) w
    simp only [Matrix.mul_apply] at e
    simp only [fineLabel]
    rw [e]
    split_ifs <;> simp
  simp only [← Finset.mul_sum, hmul]
  have htr := d.codeAtom_trace_eq b c
  have hh := (d.D b).codeAtom_hermitian a
  have hma := (d.D b).codeAtom_mul a c
  by_cases hcc : c = c'
  · subst hcc
    simp only [ite_true, mul_ite, mul_zero]
    have e : ∑ x : fineWire d b, ∑ w : fineWire d b, star (fineLabel d b a x w) * fineLabel d b c x w =
        if c = a then ((fineRank d b : ℕ) : ℂ) else 0 := by
      have e1 : ∀ x w, star (fineLabel d b a x w) = fineLabel d b a w x := fun x w => by
        have := congrFun (congrFun hh.eq w) x
        simpa [Matrix.conjTranspose_apply, fineLabel] using this
      simp only [e1]
      have e2 : ∑ x : fineWire d b, ∑ w : fineWire d b, fineLabel d b a w x * fineLabel d b c x w =
          ((d.D b).codeAtom a * (d.D b).codeAtom c).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, fineLabel]
        rw [Finset.sum_comm]
      rw [e2, hma]
      by_cases hac : a = c
      · subst hac; simp [htr]
      · simp [hac, Ne.symm hac]
    rw [e]
    by_cases hca : c = a <;> simp [hca]
  · simp [hcc]
    intro h1 h2
    exact absurd (h1.trans h2.symm) hcc

/-- The entries of `ι^* g (ι ⊗ ι)`. -/
theorem labelContract_sandwich (b : Bool) (a c1 c2 : Fin (fineCount d b)) :
    ∑ q : fineWire d b × (fineWire d b × (fineWire d b × (fineWire d b × Unit))),
      (∑ p : fineWire d b × (fineWire d b × Unit), star (gradeLabelIso d b p a) * labelContract d b p q) *
        (gradeLabelIso d b (q.1, (q.2.1, ())) c1 * gradeLabelIso d b (q.2.2.1, (q.2.2.2.1, ())) c2) =
      (((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹ * (if c1 = a ∧ c2 = a then 1 else 0) := by
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, labelContract_apply, gradeLabelIso_apply]
  set β : ℂ := (((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹ with hβ
  have hβs : star β = β := by rw [hβ, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hr : (0 : ℝ) < fineRank d b := by exact_mod_cast (d.D b).size_pos (d.root b)
  have hβ2 : β * β * ((fineRank d b : ℕ) : ℂ) = 1 := by
    rw [hβ, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hr.ne')
  have inner : ∀ x x1 x2 x3 : fineWire d b, (∑ x4 : fineWire d b, ∑ x5 : fineWire d b,
      star (β * fineLabel d b a x4 x5) * if x4 = x ∧ x1 = x2 ∧ x5 = x3 then (1 : ℂ) else 0) =
      if x1 = x2 then star (β * fineLabel d b a x x3) else 0 := fun x x1 x2 x3 => by
    by_cases h : x1 = x2
    · subst h
      simp [ite_and, Finset.sum_ite_eq']
    · simp [h]
  simp only [inner, ite_mul, zero_mul]
  have step : ∀ x x1 : fineWire d b, (∑ x2 : fineWire d b, ∑ x3 : fineWire d b,
      if x1 = x2 then star (β * fineLabel d b a x x3) * (β * fineLabel d b c1 x x1 * (β * fineLabel d b c2 x2 x3))
        else 0) = ∑ x3 : fineWire d b,
        star (β * fineLabel d b a x x3) * (β * fineLabel d b c1 x x1 * (β * fineLabel d b c2 x1 x3)) :=
    fun x x1 => by
    rw [Finset.sum_eq_single x1]
    · simp
    · intro x2 _ hx2
      exact Finset.sum_eq_zero fun x3 _ => if_neg (Ne.symm hx2)
    · intro h; exact absurd (Finset.mem_univ x1) h
  simp only [step]
  have e3 := label_triple_sum (d := d) b a c1 c2
  calc ∑ x : fineWire d b, ∑ x1 : fineWire d b, ∑ x3 : fineWire d b,
        star (β * fineLabel d b a x x3) * (β * fineLabel d b c1 x x1 * (β * fineLabel d b c2 x1 x3))
      = β * β * β * ∑ x : fineWire d b, ∑ x3 : fineWire d b, ∑ x1 : fineWire d b,
        star (fineLabel d b a x x3) * (fineLabel d b c1 x x1 * fineLabel d b c2 x1 x3) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x1 _ => ?_
        rw [star_mul', hβs]
        ring
    _ = β * (if c1 = a ∧ c2 = a then 1 else 0) := by
        rw [e3]
        split_ifs
        · rw [mul_comm (β * β) β, mul_assoc, hβ2, mul_one]
        · simp

variable (d) in
/-- **The product of the label wire of the grades**: copying, `e_γ ⊗ e_γ' ↦ [γ = γ'] e_γ`. -/
abbrev gradeLabelMul (b : Bool) : Matrix (Fin (fineCount d b)) (Fin (fineCount d b) × Fin (fineCount d b)) ℂ :=
  (coordinateCopy (C := Fin (fineCount d b)))ᴴ

variable (d) in
/-- **The unit of the label wire of the grades**: `Σ_γ e_γ`. -/
abbrev gradeLabelUnit (b : Bool) : Matrix (Fin (fineCount d b)) Unit ℂ :=
  onesCol (Fin (fineCount d b))

/-- **The label wire of the grades is a special dagger Frobenius algebra.** -/
theorem gradeLabel_laws (b : Bool) : SpecialDaggerFrobeniusMatrix (gradeLabelMul d b) (gradeLabelUnit d b) 1 :=
  coordinateCopy_specialDaggerFrobenius

/-- **The product of the label wire of the grades is a multiple of a map of `𝔉₀`**: `r^{-1/2} m = ι^* g (ι ⊗ ι)`
with `g` the multiplication of matrices on `F F^∨`. -/
theorem gradeLabelMul_F0 (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) :
    F0Map ((gradeLabelRange M d sort pc FP xfer conj keep b).juxt xfer conj keep
        (gradeLabelRange M d sort pc FP xfer conj keep b)) (gradeLabelRange M d sort pc FP xfer conj keep b)
      ((((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹ • gradeLabelMul d b) := by
  have h := F0Map.of_raw xfer conj keep ((gradeLabelRange M d sort pc FP xfer conj keep b).juxt xfer conj keep
    (gradeLabelRange M d sort pc FP xfer conj keep b)) (gradeLabelRange M d sort pc FP xfer conj keep b)
    (g := labelContract d b) (labelContract_fineMap b)
  refine (congrArg _ ?_).mpr h
  ext a ⟨c1, c2⟩
  show (((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹ * star (coordinateCopy (C := Fin (fineCount d b)) (c1, c2) a) =
    ∑ q : fineWire d b × (fineWire d b × (fineWire d b × (fineWire d b × Unit))),
      (∑ p : fineWire d b × (fineWire d b × Unit), star (gradeLabelIso d b p a) * labelContract d b p q) *
        (gradeLabelIso d b (q.1, (q.2.1, ())) c1 * gradeLabelIso d b (q.2.2.1, (q.2.2.2.1, ())) c2)
  rw [labelContract_sandwich]
  congr 1
  simp [coordinateCopy, Prod.mk.injEq]

variable (d) in
/-- The cup of `F F^∨`, as a map from the empty string. -/
def labelCupMat (b : Bool) : Matrix (fineWire d b × (fineWire d b × Unit)) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2.1 then 1 else 0

theorem labelCupMat_fineMap (b : Bool) :
    FineMap M d sort pc FP [] [(b, false), (b, !false)] (labelCupMat d b) :=
  FineMap.cup b false

theorem labelCup_sandwich (b : Bool) (a : Fin (fineCount d b)) :
    ∑ u : Unit, (∑ p : fineWire d b × (fineWire d b × Unit), star (gradeLabelIso d b p a) * labelCupMat d b p u) *
      (1 : Matrix Unit Unit ℂ) u () = ((Real.sqrt (fineRank d b) : ℝ) : ℂ) := by
  simp only [Fintype.univ_unit, Finset.sum_singleton, Matrix.one_apply_eq, mul_one, Fintype.sum_prod_type,
    labelCupMat, Matrix.of_apply, gradeLabelIso_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  have hh := (d.D b).codeAtom_hermitian a
  have hd : ∀ y, star (fineLabel d b a y y) = fineLabel d b a y y := fun y => by
    have := congrFun (congrFun hh.eq y) y
    simpa [Matrix.conjTranspose_apply, fineLabel] using this
  have hr : (0 : ℝ) < fineRank d b := by exact_mod_cast (d.D b).size_pos (d.root b)
  simp only [star_mul', hd, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← Finset.mul_sum]
  have htr := d.codeAtom_trace_eq b a
  have e : ∑ y : fineWire d b, fineLabel d b a y y = ((fineRank d b : ℕ) : ℂ) := by
    rw [← htr]; rfl
  rw [e]
  have hs : ((Real.sqrt (fineRank d b) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  field_simp
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  push_cast
  ring

/-- **The product of the label wire of the grades is unchanged when preceded by its passage through itself**: the
passage is the symmetry `σ_{b b}` of the label wire, which fixes the copying tensor (Lemma 15.27(iii)). -/
theorem gradeLabel_self (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) :
    gradeLabelMul d b * (gradeLabelRange M d sort pc FP xfer conj keep b).cross
      (gradeLabelRange M d sort pc FP xfer conj keep b) = gradeLabelMul d b := by
  have hc : (gradeLabelRange M d sort pc FP xfer conj keep b).cross (gradeLabelRange M d sort pc FP xfer conj keep b) =
      d.codeFamily.cross b b := gradeLabelCross_eq b
  rw [hc]
  obtain ⟨-, hs, hfix, -⟩ := fine_gradeLabels d
  have e2 := congrArg Matrix.conjTranspose (hfix b)
  rw [Matrix.conjTranspose_mul, (hs b).1] at e2
  have hpt : ∀ (a' : Fin (fineCount d b)) (p' : Fin (fineCount d b) × Fin (fineCount d b)),
      gradeLabelMul d b a' p' = (copyMatrix (d.codeFamily.X b))ᴴ a' p' := fun a' p' => by
    obtain ⟨i, j⟩ := p'
    simp [gradeLabelMul, coordinateCopy, copyMatrix, Matrix.conjTranspose_apply, Prod.ext_iff, and_comm]
  ext a p
  have h := congrFun (congrFun e2 a) p
  erw [Matrix.mul_apply] at h ⊢
  rw [hpt]
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun k _ => by rw [hpt]

end Objects

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The product of the bundle of the label wire of the grades is a nonzero multiple of a map of `𝔉₀`.** -/
theorem gradeLabelBundle_mul_F0 (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map ((gradeLabelBundle M xfer roots conj keep positive d hpc b).juxt
      (gradeLabelBundle M xfer roots conj keep positive d hpc b)).X
      (gradeLabelBundle M xfer roots conj keep positive d hpc b).X (c • gradeLabelMul d b) := by
  have hr : (0 : ℝ) < fineRank d b := by exact_mod_cast (d.D b).size_pos (d.root b)
  exact ⟨(((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹, inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'),
    gradeLabelMul_F0 xfer conj keep b⟩

/-- **The unit of the bundle of the label wire of the grades is a nonzero multiple of a map of `𝔉₀`**: `r^{1/2} u`
is the cup of `F F^∨`. -/
theorem gradeLabelBundle_unit_F0 (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      (gradeLabelBundle M xfer roots conj keep positive d hpc b).X (c • gradeLabelUnit d b) := by
  have hr : (0 : ℝ) < fineRank d b := by exact_mod_cast (d.D b).size_pos (d.root b)
  refine ⟨((Real.sqrt (fineRank d b) : ℝ) : ℂ), by exact_mod_cast (Real.sqrt_pos.mpr hr).ne', ?_⟩
  have h := F0Map.of_raw xfer conj keep (unitBundle M xfer roots conj keep positive d hpc).X
    (gradeLabelBundle M xfer roots conj keep positive d hpc b).X (g := labelCupMat d b) (labelCupMat_fineMap b)
  refine (congrArg _ ?_).mpr h
  ext a u
  show ((Real.sqrt (fineRank d b) : ℝ) : ℂ) * 1 =
    ∑ u : Unit, (∑ p : fineWire d b × (fineWire d b × Unit), star (gradeLabelIso d b p a) * labelCupMat d b p u) *
      (1 : Matrix Unit Unit ℂ) u ()
  rw [labelCup_sandwich, mul_one]

/-- **The product of the bundle of the label wire of the grades is unchanged when preceded by the passage of the
object through itself.** -/
theorem gradeLabelBundle_self (hpc : IsPlace M bundleSort pc) (b : Bool) :
    gradeLabelMul d b * (gradeLabelBundle M xfer roots conj keep positive d hpc b).X.cross
      (gradeLabelBundle M xfer roots conj keep positive d hpc b).X = gradeLabelMul d b :=
  gradeLabel_self xfer conj keep b

/-- **The data of the label wire of the grades for its bundle with a product** (Lemma 15.67): the product and the
unit are nonzero multiples of maps of `𝔉₀`, the product is unchanged when preceded by the self-passage of the
object, and they form a special dagger Frobenius algebra. -/
theorem gradeLabelBundle_productData (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (∃ c : ℂ, c ≠ 0 ∧ F0Map ((gradeLabelBundle M xfer roots conj keep positive d hpc b).juxt
      (gradeLabelBundle M xfer roots conj keep positive d hpc b)).X
      (gradeLabelBundle M xfer roots conj keep positive d hpc b).X (c • gradeLabelMul d b)) ∧
    (∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      (gradeLabelBundle M xfer roots conj keep positive d hpc b).X (c • gradeLabelUnit d b)) ∧
    gradeLabelMul d b * (gradeLabelBundle M xfer roots conj keep positive d hpc b).X.cross
      (gradeLabelBundle M xfer roots conj keep positive d hpc b).X = gradeLabelMul d b ∧
    SpecialDaggerFrobeniusMatrix (gradeLabelMul d b) (gradeLabelUnit d b) 1 :=
  ⟨gradeLabelBundle_mul_F0 M xfer roots conj keep positive d hpc b,
    gradeLabelBundle_unit_F0 M xfer roots conj keep positive d hpc b,
    gradeLabelBundle_self M xfer roots conj keep positive d hpc b, gradeLabel_laws b⟩

end Bundles

end SymPlGH.Paper.Section15Steps
