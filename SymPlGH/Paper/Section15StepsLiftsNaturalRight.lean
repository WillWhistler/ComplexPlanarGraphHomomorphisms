module

public import SymPlGH.Paper.Section15StepsLiftsInverseProof
public import SymPlGH.Paper.Section15StepsLiftsCrossBraid

/-!
# Section 15.11, Lemma 15.49 ((10e)): naturality of `c_{X,Y}` in the second argument

From the naturality in the first argument (`liftCross_natural_left`) and Lemma 15.48: for a lift `f^♮` that commutes
with the passages through every string, `c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`.

* `liftCross_natural_right_of_inverse`: the algebra, from the two inverse relations.
* `liftCross_natural_right`: **Lemma 15.49, naturality in the second argument** (`liftCross_natural_right_statement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shore
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Xo₁ Yo : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁)
    (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Naturality in the second argument, from the inverse relations** (Lemma 15.49): with
`c_{Y,X₁} c_{X₁,Y} = 1` and `c_{X,Y} c_{Y,X} = 1` (Lemma 15.48) and the naturality in the first argument,
`c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`. -/
theorem liftCross_natural_right_of_inverse (Y : PlaceLift (pc := pc) Xo cX) (Y₁ : PlaceLift (pc := pc) Xo₁ cX₁)
    (Y₂ : PlaceLift (pc := pc') Yo cY) (hL4₂ : rule_L4 Y₂) (fl : Matrix Y₁.Λ.L Y.Λ.L ℂ)
    (hbim : BimodHom sort Y.Λ.bim Y₁.Λ.bim fl)
    (hcomm : ∀ T, Y₁.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T)
    (m : ℕ) (ρ : Matrix (G × strType q (realPow m)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y m ρ ν)
    (m₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow m₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ) (hρ₁ : IsRealisation Y₁ m₁ ρ₁ ν₁)
    (n : ℕ) (ρ₂ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν₂ : ℝ)
    (hinv₁ : liftCross Y₂ Y₁ m₁ ρ₁ ν₁ * liftCross Y₁ Y₂ n ρ₂ ν₂ = balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l)
    (hinv : liftCross Y Y₂ n ρ₂ ν₂ * liftCross Y₂ Y m ρ ν = balanceWith sort Y₂.Λ.bim.r Y.Λ.bim.l) :
    liftCross Y₂ Y₁ m₁ ρ₁ ν₁ * ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * liftCross Y₂ Y m ρ ν := by
  set c₁ := liftCross Y₂ Y₁ m₁ ρ₁ ν₁
  set c := liftCross Y₂ Y m ρ ν
  obtain ⟨hc₁g, -, -, -⟩ := liftCross_laws Y₂ Y₁ hL4₂ m₁ ρ₁ ν₁ hρ₁
  obtain ⟨-, hcc, -, -⟩ := liftCross_laws Y₂ Y hL4₂ m ρ ν hρ
  have hnat := liftCross_natural_left Y Y₁ Y₂ fl hcomm n ρ₂ ν₂
  -- `c₁` is fixed by its initial projection, `c` by its final projection
  have hc₁fix : c₁ * balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l = c₁ := by
    rw [← hc₁g]
    refine mul_gram_of_idem c₁ ?_
    rw [hc₁g]; exact balanceWith_idem Y₂.Λ.bim.isRightActionOf Y₁.Λ.bim.isLeftActionOf
  have hcfix : balanceWith sort Y.Λ.bim.r Y₂.Λ.bim.l * c = c := by
    rw [← hcc]
    have k := mul_gram_of_idem cᴴ (by
      rw [conjTranspose_conjTranspose, hcc]; exact balanceWith_idem Y.Λ.bim.isRightActionOf Y₂.Λ.bim.isLeftActionOf)
    have k' := congrArg conjTranspose k
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at k'
    exact k'
  have hb1 : balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l * ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * balanceWith sort Y₂.Λ.bim.r Y.Λ.bim.l :=
    balanceWith_pass_right _ _ _ fl (fun η => (hbim η).1)
  have hb2 : balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * balanceWith sort Y.Λ.bim.r Y₂.Λ.bim.l :=
    balanceWith_pass_left _ _ _ fl (fun η => (hbim η).2)
  calc c₁ * ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl)
      = c₁ * ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * balanceWith sort Y₂.Λ.bim.r Y.Λ.bim.l := by
        rw [Matrix.mul_assoc, ← hb1, ← Matrix.mul_assoc, hc₁fix]
    _ = c₁ * (liftCross Y₁ Y₂ n ρ₂ ν₂ * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ))) * c := by
        rw [← hinv, hnat]; simp only [Matrix.mul_assoc]
    _ = (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * c := by
        rw [← Matrix.mul_assoc c₁, hinv₁, hb2, Matrix.mul_assoc, hcfix]

end Shore

section Statement
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **Lemma 15.49 ((10e)), naturality in the second argument**: for a map `f : X → X₁` of `𝔉₀` and its lift,
`c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations of `X` and `X₁` read out of their strings. It follows from
the naturality in the first argument (L2) and from Lemma 15.48 for the pairs `(X₁, Y)` and `(Y, X)`, with a family
of readouts at the place of `Y`. -/
theorem liftCross_natural_right
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    {X X₁ : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') {J : Readout M d sort} {ν : List FineLetter → ℝ}
    {J' : Readout M d sort} {ν' : List FineLetter → ℝ} (hJ' : StringReadout FPc' J' ν')
    (hL2 : rule_L2 Y Y₁) (hL4₂ : rule_L4 Y₂)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (il : Matrix (Ys X.word).Λ.L Y.Λ.L ℂ) (hil : IsLiftOf Y (Ys X.word) X.incl il)
    (hrange : realisation_range_statement FPc Y (Ys X.word) il J ν)
    (il₁ : Matrix (Ys X₁.word).Λ.L Y₁.Λ.L ℂ) (hil₁ : IsLiftOf Y₁ (Ys X₁.word) X₁.incl il₁)
    (hrange₁ : realisation_range_statement FPc Y₁ (Ys X₁.word) il₁ J ν)
    (hinv₁ : liftCross_inverse_statement FPc FPc' Y₁ Y₂ J J' ν ν')
    (hinv : liftCross_inverse_statement FPc' FPc Y₂ Y J' J ν' ν) :
    liftCross_natural_right_statement FPc FPc' Y Y₁ Y₂ J ν := by
  intro hpc hpc' hJ f fl hf hfl
  obtain ⟨-, hUR, -⟩ := hrange hpc hJ hil
  obtain ⟨-, hUR₁, -⟩ := hrange₁ hpc hJ hil₁
  exact liftCross_natural_right_of_inverse Y Y₁ Y₂ hL4₂ fl hfl.1 (hL2.2.2 f fl hf hfl) _ _ _ hUR.1 _ _ _ hUR₁.1
    (wordLen X'.word) (realOf J' Y₂) (ν' X'.word) (hinv₁ hpc hpc' hJ hJ') (hinv hpc' hpc hJ' hJ)

/-- **Lemma 15.49 ((10e) Naturality and the Yang–Baxter relation)**: the passages `c_{X,Y}` commute with the lift
`f^♮` of a map of `𝔉₀` in either argument, and with `R^c_{X,T}`, `R^{c'}_{Y,T}` they satisfy the Yang–Baxter
relation (15.liftyb) for every string `T` of legs. -/
theorem liftCross_natural_yb
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    {X X₁ : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') {J : Readout M d sort} {ν : List FineLetter → ℝ}
    {J' : Readout M d sort} {ν' : List FineLetter → ℝ} (hJ' : StringReadout FPc' J' ν')
    (hL2 : rule_L2 Y Y₁) (hL4₂ : rule_L4 Y₂)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (il : Matrix (Ys X.word).Λ.L Y.Λ.L ℂ) (hil : IsLiftOf Y (Ys X.word) X.incl il)
    (hrange : realisation_range_statement FPc Y (Ys X.word) il J ν)
    (il₁ : Matrix (Ys X₁.word).Λ.L Y₁.Λ.L ℂ) (hil₁ : IsLiftOf Y₁ (Ys X₁.word) X₁.incl il₁)
    (hrange₁ : realisation_range_statement FPc Y₁ (Ys X₁.word) il₁ J ν)
    (hinv₁ : liftCross_inverse_statement FPc FPc' Y₁ Y₂ J J' ν ν')
    (hinv : liftCross_inverse_statement FPc' FPc Y₂ Y J' J ν' ν)
    (n : ℕ) (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (νY : ℝ)
    (hpc : IsPlace M sort pc) (hL1 : rule_L1 Y) (hL4 : rule_L4 Y)
    (hanc : ∀ T : List Bool, anchorRule Y (realPow n ++ T) (T ++ realPow n) (realisedPassage Y₂ ρ νY T)) :
    liftCross_natural_statement Y Y₁ Y₂ n ρ νY ∧ liftCross_natural_right_statement FPc FPc' Y Y₁ Y₂ J ν ∧
      liftCross_yb_statement Y Y₂ n ρ νY :=
  ⟨fun _ f fl hf hfl => liftCross_natural_left_of_L2 Y Y₁ Y₂ hL2 f fl hf hfl n ρ νY,
    liftCross_natural_right Y Y₁ Y₂ hJ' hL2 hL4₂ Ys il hil hrange il₁ hil₁ hrange₁ hinv₁ hinv,
    liftCross_yb_of_rules Y Y₂ n ρ νY hpc hL1 hL4 hanc⟩

end Statement

end SymPlGH.Paper.Section15Steps
