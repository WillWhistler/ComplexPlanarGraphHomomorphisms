module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3Concrete
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteAssembly
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations
public import SymPlGH.Paper.Section15StepsLiftsRulesConcrete
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableRange
public import SymPlGH.Paper.Section15StepsLiftsLiftedVectorExists
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsHolds
public import SymPlGH.Paper.Section15StepsSingleLiftsEveryPlace
public import SymPlGH.Paper.Section15StepsSingleLiftsRealUnits
public import SymPlGH.Paper.Section15StepsHostPlacesRows
public import SymPlGH.Paper.Section15StepsHostPlacesCols
public import SymPlGH.Paper.Section15StepsAssemblyCapsUncut
public import SymPlGH.Paper.Section15StepsCapsUncutRowsStrip
public import SymPlGH.Paper.Section15StepsCapsUncutColsStrip
public import SymPlGH.Paper.Section15StepsCapsUncutRowsMirrorCup
public import SymPlGH.Paper.Section15StepsCapsUncutColsFinal

/-!
# Section 15.11, Lemmas 15.48 and 15.49 at the passages of Lemma 15.39

At places `p_c`, `p_{c'}` of a list of numbers of both kinds, for the passages `bothSidesFP` of Lemma 15.39 and the
realisations read out of the strings by the readouts at the places (Lemma 15.46):

* `Corner.bothSides_letter_realUnitPow_passed`: Lemma 15.52, last sentence, the lift of a single wire passes the
  products of the realised units of every place unchanged;
* `Corner.bothSides_liftCross_inverse`: **Lemma 15.48 ((10d) The two passages are inverse to each other)**,
  `c_{Y,X} c_{X,Y} = 1` on `X^♮ ⊗_𝒩 Y^♮`;
* `Corner.bothSides_liftNatural_right`: **Lemma 15.49, naturality in the second argument**,
  `c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`.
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
/-- **Lemma 15.52, last sentence**, at the passages of Lemma 15.39: the lift of `F_L` or `F_R` at the place `c`
passes every product `𝗎_{c'} ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_{c'}` of the realised units of every place `c'` unchanged, by every place
(Lemma 15.51) and the cups of a leg (Lemma 15.52). -/
theorem bothSides_letter_realUnitPow_passed {p p' : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
    (hp' : IsPlace M sort p') (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) [(b, false)]) (n : ℕ) :
    LiftPassesUnchanged Pw (realPow n) (realUnitPow M sort p' n) := by
  have hSH := bothSidesFP_seedHost M xfer roots conj keep positive d sort hp
  have hL1 : rule_L1 Pw := bothSides_rule_L1_string M xfer roots conj keep positive d hR hC hp Pw
  have hHR := bothSides_hostPlacesRows M xfer roots conj keep positive d sort hp
  have hHC := bothSides_hostPlacesCols M xfer roots conj keep positive d sort hp
  have hEP : everyPlace_statement b Pw := everyPlace hp hSH hHR hHC b Pw hL1
    (bothSides_rule_L3_string M xfer roots conj keep positive d hR hC hp Pw)
  have hrows := capsUncutRows_of_strip M xfer roots conj keep positive d sort hp
    (stripPass_capStr_commutes M xfer roots conj keep positive)
  have hcols := capsUncutCols_of_strip M xfer roots conj keep positive d sort hp
    (stripPassC_capStr_commutes M xfer roots conj keep positive)
  obtain ⟨hcup, hcup', -⟩ := (bothSides_capsUncut M xfer roots conj keep positive d hR hC hp hrows hcols hHR hHC
    (fun b Pw => bothSides_rule_L3_string M xfer roots conj keep positive d hR hC hp Pw) hSH).2 b Pw
  exact letter_realUnitPow_passed hp b Pw hL1 hEP hcup hcup' hp' n

include hR hC in
/-- **Lemma 15.48 ((10d) The two passages are inverse to each other)** at the passages of Lemma 15.39: for any two
objects `X`, `Y` of grade zero, lifted at any two places `c` and `c'`, with the realisations read out of their strings
by the readouts at the places, `c_{Y,X} c_{X,Y} = 1` on `X^♮ ⊗_𝒩 Y^♮` (15.liftsymm). -/
theorem bothSides_liftCross_inverse (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') :
    liftCross_inverse_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (bothSidesFP M xfer roots conj keep positive d sort hpc') Y₁ Y₂
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc))
      (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc'))
      (placeScale pair) (placeScale pair) :=
  bothSides_liftCross_inverse_of M xfer roots conj keep positive d hR hC lxfer
    (fun hp => bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp)
    (fun {p} hp {X} Y Yw il => realisation_range_holds M xfer roots conj keep d sort
      (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hp) Y Yw il)
    (fun {p} hp {X} Y => range_passagesRealised M xfer roots conj keep d sort positive hp _ Y)
    (fun {p} hp {X} Y => ⟨bothSides_rule_L3 M lxfer xfer roots conj keep positive d hp Y,
      bothSides_rule_L5 M lxfer xfer roots conj keep positive d hp Y⟩)
    (fun {p} hp {L} Yw => liftedString_unit_exists hp (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hp) Yw)
    (fun hp hp' b Pw n => bothSides_letter_realUnitPow_passed M xfer roots conj keep positive d hR hC hp hp' b Pw n)
    hpc hpc' Y₁ Y₂

include hR hC in
/-- **Lemma 15.49 ((10e)), naturality in the second argument**, at the passages of Lemma 15.39: for a map
`f : X → X₁` of `𝔉₀` and its lift, `c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations read out of the
strings by the readouts at the places. -/
theorem bothSides_liftNatural_right (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') :
    liftCross_natural_right_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) :=
  bothSides_liftNatural_right_of M xfer roots conj keep positive d hR hC lxfer
    (fun hp => bothSides_lifts_exist M xfer roots conj keep positive d hR hC hp)
    (fun {p} hp {X} Y Yw il => realisation_range_holds M xfer roots conj keep d sort
      (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hp) Y Yw il)
    (fun {p} hp {X} Y => range_passagesRealised M xfer roots conj keep d sort positive hp _ Y)
    (fun {p} hp {X} Y => ⟨bothSides_rule_L3 M lxfer xfer roots conj keep positive d hp Y,
      bothSides_rule_L5 M lxfer xfer roots conj keep positive d hp Y⟩)
    (fun {p} hp {L} Yw => liftedString_unit_exists hp (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hp) Yw)
    (fun hp hp' b Pw n => bothSides_letter_realUnitPow_passed M xfer roots conj keep positive d hR hC hp hp' b Pw n)
    hpc hpc' Y Y₁ Y₂

end Corner

end SymPlGH.Paper.Section15Steps
