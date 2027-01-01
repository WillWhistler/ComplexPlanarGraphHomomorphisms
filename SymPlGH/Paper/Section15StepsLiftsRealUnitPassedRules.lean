module

public import SymPlGH.Paper.Section15StepsLiftsCupsPass
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15StepsLiftsConcatRuleShore
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjections

/-!
# Section 15.11, Lemma 15.46, last sentence: the lifts pass the realised units, from the rules

Let `X'` be an object of grade zero lifted at a place `c'`, with the passages `FPc'` of Lemma 15.39 (their properties
`FinePasses39`, their seeds and host). The lift satisfies (L1) (`rule_L1_shore`) and (L4) (`rule_L4_shore`), and its
passage through the empty string is the identification (`liftPassage_empty_of_place`). With (L3) and (L5) it passes the
two cups of a leg (Lemma 15.45, `lift_cups`); every place `p_c` is a realisable central projection
(`realisableCentralProjection_place`); so the lift passes the realised unit `𝗎_c` unchanged (`realUnit_passed`), and
every product of realised units (`realUnitPow_passed`).

* `realUnit_passed_of_rules`, `realUnitPow_passed_of_rules`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {d : FineCodeData M.X S.charts.right S.charts.left}

/-- **Lemma 15.46, last sentence, from the rules (L3) and (L5)**: the lift of an object of grade zero at a place `c'`,
for the passages of Lemma 15.39 with their seeds, that satisfies (L3) and (L5), passes the realised unit `𝗎_c` of
every place `c` unchanged. -/
theorem realUnit_passed_of_rules (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (h39' : FinePasses39 M d sort pc' FPc')
    (hSH' : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc' FPc')
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y' : Lifted X')
    (hL3 : rule_L3 Y' FPc') (hL5 : rule_L5 Y') :
    LiftPassesUnchanged Y' realString (realUnit (shoreKindCharts M) sort pc) := by
  obtain ⟨⟨x, -⟩⟩ := M.nonemptyS
  have positive : 0 < q := Fin.pos x
  have hper : 0 < period := Nat.pos_of_neZero period
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  have hL1 : rule_L1 Y' := rule_L1_shore xfer conj keep hpc' h39' Y'
  have hL4 : rule_L4 Y' := rule_L4_shore lxfer xfer roots conj keep positive hpc' Y'
  have hR0 : liftPassage_empty_statement Y' := by
    obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc'
    exact liftPassage_empty_shore M hsl hsr ha hb Y'
  have hcen' : RealisableCentralProjection M sort pc' :=
    realisableCentralProjection_place M xfer roots conj keep positive hpc'
  have hcen : RealisableCentralProjection M sort pc :=
    realisableCentralProjection_place M xfer roots conj keep positive hpc
  obtain ⟨hcup, hcup', -, -⟩ := lift_cups Y' FPc' hL3 hL5 hR0 hcen' hSH'.1 xfer positive hper conj keep
  exact realUnit_passed Y' hL1 hL4 hR0 hcup hcup' pc hcen

/-- **Lemma 15.46, last sentence, for the products of the realised units, from the rules (L3) and (L5)**: the lift
passes every product `𝗎_c ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_c` unchanged. -/
theorem realUnitPow_passed_of_rules (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (h39' : FinePasses39 M d sort pc' FPc')
    (hSH' : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc' FPc')
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y' : Lifted X')
    (hL3 : rule_L3 Y' FPc') (hL5 : rule_L5 Y') (k : ℕ) :
    LiftPassesUnchanged Y' (realPow k) (realUnitPow M sort pc k) := by
  obtain ⟨⟨x, -⟩⟩ := M.nonemptyS
  have positive : 0 < q := Fin.pos x
  have h1 := realUnit_passed_of_rules lxfer xfer roots conj keep hpc hpc' h39' hSH' Y' hL3 hL5
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  have hL1 : rule_L1 Y' := rule_L1_shore xfer conj keep hpc' h39' Y'
  have hR0 : liftPassage_empty_statement Y' := by
    obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc'
    exact liftPassage_empty_shore M hsl hsr ha hb Y'
  have hcen : RealisableCentralProjection M sort pc :=
    realisableCentralProjection_place M xfer roots conj keep positive hpc
  exact realUnitPow_passed Y' hL1 hR0 pc hcen.1 h1 k

end SymPlGH.Paper.Section15Steps
