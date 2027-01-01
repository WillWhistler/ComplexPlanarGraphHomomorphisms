module

public import SymPlGH.Paper.Section15ConjLiftsConcrete
public import SymPlGH.Paper.Section15StepsLiftsNaturalRight
public import SymPlGH.Paper.Section15StepsLiftsCrossStatements
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteFinal
public import SymPlGH.Paper.Section15StepsLiftsYBConcrete

/-!
# Section 15.11, Lemmas 15.49 and 15.66: the passages `c_{X,Y}` are natural for the maps with the conjugate passages

Lemma 15.49 ((10e) Naturality), for the lifts of the maps of `F0MapC` (the maps of `𝔉₀` with the conjugate passages
`ū` of Step 1, Lemma 15.66):

* `liftCross_natural_statementC`, `liftCross_natural_right_statementC`: naturality of `c_{X,Y}` in the first and in the
  second argument;
* `liftCross_natural_left_of_L2C`, `liftCross_natural_holdsC`, `liftCross_natural_rightC`: from rule (L2);
* `Corner.bothSides_liftCross_naturalC`, `Corner.bothSides_liftNatural_right_ofC`, `Corner.bothSides_liftNatural_rightC`,
  `Corner.bothSides_liftNatural_ybC`: at the passages of Lemma 15.39.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **Lemma 15.49, naturality in the first argument, for the maps with the conjugate passages**: for every map
`f : X → X₁` of `F0MapC` with its lift `f^♮`, `c_{X₁,Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Y}`. -/
def liftCross_natural_statementC {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRange M d sort pc FP} {X' : GradeZeroRange M d sort pc' FP'}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (n : ℕ)
    (ρ₂ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν₂ : ℝ) : Prop :=
  IsUnitRealisation Y₂ (X'.inclᴴ *ᵥ fun _ => 1) n ρ₂ ν₂ →
  ∀ f fl, F0MapC X X₁ f → IsLiftOf Y Y₁ f fl →
    liftCross Y₁ Y₂ n ρ₂ ν₂ * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * liftCross Y Y₂ n ρ₂ ν₂

/-- **Lemma 15.49, naturality in the second argument, for the maps with the conjugate passages**: for every map
`f : X → X₁` of `F0MapC` with its lift `f^♮`, `c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations of `X` and
`X₁` read out of their strings by `J`. -/
def liftCross_natural_right_statementC {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T)
    {X X₁ : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (J : Readout M d sort) (ν : List FineLetter → ℝ) : Prop :=
  IsPlace M sort pc → IsPlace M sort pc' → StringReadout FPc J ν →
  ∀ f fl, F0MapC X X₁ f → IsLiftOf Y Y₁ f fl →
    liftCross Y₂ Y₁ (wordLen X₁.word) (realOf J Y₁) (ν X₁.word) * ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * liftCross Y₂ Y (wordLen X.word) (realOf J Y) (ν X.word)

/-- **Lemma 15.49, naturality in the first argument**, for maps of `F0MapC` and rule (L2) for them. -/
theorem liftCross_natural_left_of_L2C {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRange M d sort pc FP} {X' : GradeZeroRange M d sort pc' FP'}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (hL2 : rule_L2C Y Y₁) (f : Matrix X₁.Xo X.Xo ℂ)
    (fl : Matrix Y₁.Λ.L Y.Λ.L ℂ) (hf : F0MapC X X₁ f) (hfl : IsLiftOf Y Y₁ f fl) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) :
    liftCross Y₁ Y₂ n ρ ν * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * liftCross Y Y₂ n ρ ν :=
  liftCross_natural_left Y Y₁ Y₂ fl (hL2.2.2 f fl hf hfl) n ρ ν

/-- **Lemma 15.49, naturality in the first argument, for the maps with the conjugate passages**, at a place, for the
passages `FPc` of Lemma 15.39, the conjugate passages satisfying (15.passingnat). -/
theorem liftCross_natural_holdsC
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc)
    (hpassC : ∀ i j : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [(i, false), (j, false)]
      [(j, false), (i, false)] ((strPass d i j).map (starRingEnd ℂ)))
    {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRange M d sort pc (fun T => FPc (padded T))} {X' : GradeZeroRange M d sort pc' FP'}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (n : ℕ)
    (ρ₂ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ)
    (ν₂ : ℝ) : liftCross_natural_statementC Y Y₁ Y₂ n ρ₂ ν₂ :=
  fun _ f fl hf hfl =>
    liftCross_natural_left_of_L2C Y Y₁ Y₂ (rule_L2_shoreC xfer conj keep hpc h39 hpassC Y Y₁) f fl hf hfl n ρ₂ ν₂

/-- **Lemma 15.49 ((10e)), naturality in the second argument**: for a map `f : X → X₁` of `F0MapC` and its lift,
`c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations of `X` and `X₁` read out of their strings. It follows from
the naturality in the first argument (L2) and from Lemma 15.48 for the pairs `(X₁, Y)` and `(Y, X)`, with a family
of readouts at the place of `Y`. -/
theorem liftCross_natural_rightC
    {pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    {X X₁ : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') {J : Readout M d sort} {ν : List FineLetter → ℝ}
    {J' : Readout M d sort} {ν' : List FineLetter → ℝ} (hJ' : StringReadout FPc' J' ν')
    (hL2 : rule_L2C Y Y₁) (hL4₂ : rule_L4 Y₂)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (il : Matrix (Ys X.word).Λ.L Y.Λ.L ℂ) (hil : IsLiftOf Y (Ys X.word) X.incl il)
    (hrange : realisation_range_statement FPc Y (Ys X.word) il J ν)
    (il₁ : Matrix (Ys X₁.word).Λ.L Y₁.Λ.L ℂ) (hil₁ : IsLiftOf Y₁ (Ys X₁.word) X₁.incl il₁)
    (hrange₁ : realisation_range_statement FPc Y₁ (Ys X₁.word) il₁ J ν)
    (hinv₁ : liftCross_inverse_statement FPc FPc' Y₁ Y₂ J J' ν ν')
    (hinv : liftCross_inverse_statement FPc' FPc Y₂ Y J' J ν' ν) :
    liftCross_natural_right_statementC FPc FPc' Y Y₁ Y₂ J ν := by
  intro hpc hpc' hJ f fl hf hfl
  obtain ⟨-, hUR, -⟩ := hrange hpc hJ hil
  obtain ⟨-, hUR₁, -⟩ := hrange₁ hpc hJ hil₁
  exact liftCross_natural_right_of_inverse Y Y₁ Y₂ hL4₂ fl hfl.1 (hL2.2.2 f fl hf hfl) _ _ _ hUR.1 _ _ _ hUR₁.1
    (wordLen X'.word) (realOf J' Y₂) (ν' X'.word) (hinv₁ hpc hpc' hJ hJ') (hinv hpc' hpc hJ' hJ)

end Shore

section Concrete

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} {sort : Fin (N + 1) → Bool}

namespace Corner

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

include hR hC in
/-- **Lemma 15.49, naturality in the first argument, for the maps with the conjugate passages**, at the passages of
Lemma 15.39. -/
theorem bothSides_liftCross_naturalC {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {pc' : (shoreFamily M).Tup sort → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' FP'} (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (n : ℕ)
    (ρ₂ : Matrix ((shoreFamily M).Tup sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν₂ : ℝ) :
    liftCross_natural_statementC Y Y₁ Y₂ n ρ₂ ν₂ :=
  liftCross_natural_holdsC xfer conj keep hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc)
    (fun i j => stringNatural_passConj_bothSides M xfer roots conj keep positive d sort hpc i j) Y Y₁ Y₂ n ρ₂ ν₂

include hR hC in
/-- **Lemma 15.49 ((10e)), naturality in the second argument**, at the passages of Lemma 15.39: for a map
`f : X → X₁` of `F0MapC`, `c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations read out of the strings by the
readouts at the places; from Lemma 15.48 for the pairs `(X₁, Y)` and `(Y, X)` (with the same inputs as
`bothSides_liftCross_inverse_of`). -/
theorem bothSides_liftNatural_right_ofC (lxfer : LocalToFine D period M.X hl hr)
    (hexL : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p),
      (∀ X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)),
        Nonempty (Lifted X)) ∧
      ∀ L : List FineLetter, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) L))
    (hrng : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) X.word)
      (il : Matrix Yw.Λ.L Y.Λ.L ℂ),
      realisation_range_statement (bothSidesFP M xfer roots conj keep positive d sort hp) Y Yw il
        (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) (placeScale pair))
    (hPR : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X),
      PassagesRealised Y (wordLen X.word)
        (realOf (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) Y)
        (placeScale pair X.word))
    (hL35 : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X), rule_L3 Y (bothSidesFP M xfer roots conj keep positive d sort hp) ∧ rule_L5 Y)
    (hLU : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p) {L : List FineLetter}
      (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) L),
      ∃ u, IsLiftedVector Yw (fun _ => 1) u)
    (hUP : ∀ {p p' : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p) (hp' : IsPlace M sort p') (b : Bool)
      (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) [(b, false)]) (n : ℕ),
      LiftPassesUnchanged Pw (realPow n) (realUnitPow M sort p' n))
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') :
    liftCross_natural_right_statementC (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) := by
  let Ys := fun L : List FineLetter => ((hexL hpc).2 L).some
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc Y (Ys X.word)
  obtain ⟨il₁, hil₁⟩ := isLiftOf_incl_exists xfer conj keep hpc Y₁ (Ys X₁.word)
  exact liftCross_natural_rightC Y Y₁ Y₂
    (bothSides_stringReadout M xfer roots conj keep positive d hpc' (hexL hpc').2)
    (bothSides_rule_L2C M xfer roots conj keep positive d hR hC hpc Y Y₁)
    (rule_L4_shore lxfer xfer roots conj keep positive hpc' Y₂) Ys il hil (hrng hpc Y (Ys X.word) il) il₁ hil₁
    (hrng hpc Y₁ (Ys X₁.word) il₁)
    (bothSides_liftCross_inverse_of M xfer roots conj keep positive d hR hC lxfer hexL hrng hPR hL35 hLU hUP hpc hpc'
      Y₁ Y₂)
    (bothSides_liftCross_inverse_of M xfer roots conj keep positive d hR hC lxfer hexL hrng hPR hL35 hLU hUP hpc' hpc
      Y₂ Y)

include hR hC in
/-- **Lemma 15.49 ((10e)), naturality in the second argument**, at the passages of Lemma 15.39: for a map
`f : X → X₁` of `F0MapC` and its lift, `c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations read out of the
strings by the readouts at the places. -/
theorem bothSides_liftNatural_rightC (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') :
    liftCross_natural_right_statementC (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) :=
  bothSides_liftNatural_right_ofC M xfer roots conj keep positive d hR hC lxfer
    (fun hp => bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp)
    (fun {p} hp {X} Y Yw il => realisation_range_holds M xfer roots conj keep d sort
      (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hp) Y Yw il)
    (fun {p} hp {X} Y => range_passagesRealised M xfer roots conj keep d sort positive hp _ Y)
    (fun {p} hp {X} Y => ⟨bothSides_rule_L3 M lxfer xfer roots conj keep positive d hp Y,
      bothSides_rule_L5 M lxfer xfer roots conj keep positive d hp Y⟩)
    (fun {p} hp {L} Yw => liftedString_unit_exists hp (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hp) Yw)
    (fun hp hp' b Pw n => bothSides_letter_realUnitPow_passed M xfer roots conj keep positive d hR hC hp hp' b Pw n)
    hpc hpc' Y Y₁ Y₂

include hR hC in
/-- **Lemma 15.49 ((10e) Naturality and the Yang–Baxter relation)**, at the passages of Lemma 15.39: the passages
`c_{X,Y}` commute with the lift `f^♮` of a map of `F0MapC` in either argument, and with `R^c_{X,T}`, `R^{c'}_{Y,T}` they
satisfy the Yang–Baxter relation for every string `T` of legs; the realisations are read out of the strings by the
readouts at the places. -/
theorem bothSides_liftNatural_ybC (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') :
    liftCross_natural_statementC Y Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) ∧
      liftCross_natural_right_statementC (bothSidesFP M xfer roots conj keep positive d sort hpc)
        (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
        (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
      liftCross_yb_statement Y Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) :=
  ⟨bothSides_liftCross_naturalC M xfer roots conj keep positive d hR hC hpc Y Y₁ Y₂ _ _ _,
    bothSides_liftNatural_rightC M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₁ Y₂,
    bothSides_liftYB M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₂⟩

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
