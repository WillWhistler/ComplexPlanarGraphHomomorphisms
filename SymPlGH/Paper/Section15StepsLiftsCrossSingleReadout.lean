module

public import SymPlGH.Paper.Section15StepsLiftsAnchorProduct
public import SymPlGH.Paper.Section15StepsLiftsVectorPasses
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjections
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjectionsProductRealisable
public import SymPlGH.Paper.Section15StepsLiftsCupsPass

/-!
# Section 15.11, Lemma 15.47 ((10c)), second part, at the readout of the strings

The passage `u_{Y,P}` of a lift of grade zero through a lifted single wire, made with the realisation of the wire read
out by the strings (`ρ = J A_P`), is a partial isometry onto `P ⊗_𝒩 Y^♮` that commutes with the actions, respects the
lifted product and carries the two lifted units across. The inputs of Lemma 15.47 are discharged: the lift of `Y`
passes the realised unit `𝗎_c` (Lemma 15.46, last sentence, from the cups of Lemma 15.45 and the place, a realisable
central projection), the lifted unit of `Y` passes every string (Lemma 15.43, (L2)), and the lifted product read through
the realisations is realisable.

* `liftCross_single_readout`: Lemma 15.47, second part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)

include xfer roots conj keep in
/-- **Lemma 15.47, second part, at the readout of the strings**: for the lift `Y` of an object of grade zero at a
place `c'` (with the rules (L1), (L3), (L4), (L5) and the passage through the empty string) and the lift `P` of a
single wire at a place `c`, with the realisation `ρ = J_W A_P` read out by the strings, the passage `u_{Y,P}` is a
partial isometry onto `P ⊗_𝒩 Y^♮`, commutes with the actions, respects the lifted product and carries the two lifted
units across. -/
theorem liftCross_single_readout (positive : 0 < q) (hper : 0 < period) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (h39' : FinePasses39 M d sort pc' FPc')
    (hseed' : ∀ T : List Bool, ((FPc' T).seed : CodeFamily.Tup (shoreFamily M) sort × strType q T → ℂ) =
      Corner.stringSeedAt M sort pc' T)
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y : Lifted X')
    (hL1 : rule_L1 Y) (hL3 : rule_L3 Y FPc') (hL4 : rule_L4 Y) (hL5 : rule_L5 Y)
    (hR0 : liftPassage_empty_statement Y) (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (ul : Matrix Pw.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ) (lam : ℂ) (ν : ℝ) :
    liftCross_single_statement Y b Pw P2 U μl ul (realOfString (stringJ M d sort pc FP lam) Pw) ν := by
  intro hreal hprod hμ hul
  have hcp := realisableCentralProjection_place M xfer roots conj keep positive hpc
  have hcp' := realisableCentralProjection_place M xfer roots conj keep positive hpc'
  obtain ⟨hcup, hcup', -, -⟩ := lift_cups Y FPc' hL3 hL5 hR0 hcp' hseed' xfer positive hper conj keep
  have hunit : LiftPassesUnchanged Y (realPow 1) (realUnitPow M sort pc 1) :=
    realUnitPow_passed Y hL1 hR0 pc (fun η => hcp.1 η) (realUnit_passed Y hL1 hL4 hR0 hcup hcup' pc hcp) 1
  have hvec : ∀ uY, IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY → LiftedVectorPasses Y uY (realPow 1) :=
    fun uY huY => liftedVectorPasses_gradeZero xfer conj keep hpc' h39' Y (realPow 1) uY huY
  have hfr := realisedProduct_readout_realisable M xfer roots conj keep d sort positive hpc lam b Pw P2 U μl hprod hμ
  exact liftCross_single_of_L5 Y b Pw P2 U μl ul _ ν hpc hL1 hL4 hL5 hR0 hunit hvec hfr hreal hprod hμ hul

end SymPlGH.Paper.Section15Steps
