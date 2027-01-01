module

public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassed
public import SymPlGH.Paper.Section15StepsBundlesPairCross
public import SymPlGH.Paper.Section15BundlesHostPassages
public import SymPlGH.Paper.Section15StepsBundlesEqual
public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHat

/-!
# Section 15.11, Lemma 15.68: the realised units of the host pass the lift at the first numbers

The unit `𝟙` of the list algebra is a realisable central projection (`realisableCentralProjection_frameUnit`). So the
lift `X^♮_1` of a bundle at the first numbers of `𝒪 ⊗ 𝒪'` (`BundleData.first`), a lift of an object of grade zero at
a place with the passages of Lemma 15.39, satisfies (L4) (`bundleFirst_rule_L4`) and passes the products of the
realised units `𝗎_𝟙 ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_𝟙` unchanged (`bundleFirst_uncut_passed`). At the unit the junction actions are
the identity, so `𝗎_𝟙` is the cup inside a cup and the product of `k` of them is the insertion of the vector
`powNestedVec k` (`realUnitPow_frameUnit_eq`).

* `realisableCentralProjection_frameUnit`, `realUnit_passed_of_central`, `realUnitPow_passed_of_central`;
* `bundleFirst_rule_L4`, `bundleFirst_uncut_passed`;
* `junctionAt_frameUnit`, `realUnit_frameUnit`, `powNestedVec`, `realUnitPow_frameUnit_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The action of the unit at a junction is the identity. -/
theorem junctionAt_frameUnit (S S' : List Bool) {T : List Bool} (h : S ++ S' = T) :
    junctionAt (shoreKindCharts M) sort S S' h ((shoreFamily M).frameUnit sort) = 1 := by
  subst h
  exact junctionAction_unit (shoreKindCharts M) sort S S'

/-- **At the unit, the realised unit is the cup inside a cup**: the actions of `𝟙` at the junctions are the
identity. -/
theorem realUnit_frameUnit :
    realUnit (shoreKindCharts M) sort ((shoreFamily M).frameUnit sort) = nestedCup (shoreFamily M) sort := by
  rw [realUnit, junctionAt_frameUnit, junctionAt_frameUnit, Matrix.one_mul, Matrix.one_mul]

/-- The vector `∑ ēₓ ⊗ eᵧ ⊗ ēᵧ ⊗ eₓ ⊗ ⋯` of `(Vᵛ V Vᵛ V)^k`: `k` cups inside cups, side by side. -/
def powNestedVec : (k : ℕ) → strType q (realPow k) → ℂ
  | 0 => fun _ => 1
  | k + 1 => fun t => nestedCupVec (strAppendEquiv realString (realPow k) t).1 *
      powNestedVec k (strAppendEquiv realString (realPow k) t).2

/-- **The products of the realised units at the unit** are the insertions of `k` cups inside cups side by side:
`𝗎_𝟙 ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_𝟙 = ins(powNestedVec k)`. -/
theorem realUnitPow_frameUnit_eq :
    ∀ k, realUnitPow M sort ((shoreFamily M).frameUnit sort) k = insertVec (shoreFamily M) sort (powNestedVec k)
  | 0 => by
    ext ⟨g, t⟩ η
    simp [realUnitPow, insertVec, powNestedVec]
  | k + 1 => by
    rw [show realUnitPow M sort ((shoreFamily M).frameUnit sort) (k + 1) =
        concatMaps (M := M) (sort := sort) (realUnit (shoreKindCharts M) sort ((shoreFamily M).frameUnit sort))
          (realUnitPow M sort ((shoreFamily M).frameUnit sort) k) from rfl,
      realUnitPow_frameUnit_eq k, realUnit_frameUnit, nestedCup]
    ext a η
    rw [concatMaps_insertVec]
    simp only [insertVec, Matrix.of_apply, powNestedVec, ite_mul, zero_mul]
    rfl

end Strings

section Unit

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {d : FineCodeData M.X S.charts.right S.charts.left}

variable (M) in
/-- **The unit of the list algebra is a realisable central projection.** -/
theorem realisableCentralProjection_frameUnit (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q) {N : ℕ}
    (sort : Fin N → Bool) : RealisableCentralProjection M sort ((shoreFamily M).frameUnit sort) := by
  refine ⟨fun η => ?_, frameProd_unit_left_any sort _, ?_, ?_⟩
  · rw [frameProd_unit_left_any, frameProd_unit_right_any]
  · rw [listLeft_unit, Matrix.conjTranspose_one]
  · have h := (listChart_wire (M := M) xfer positive sort).tensor (legString_wire (M := M) C positive [])
    unfold KindCharts.Realisable
    rw [listLeft_unit]
    exact h

/-- **Lemma 15.46, last sentence, at a realisable central projection, from the rules (L3) and (L5)**: the lift of an
object of grade zero at a place `c'`, for the passages of Lemma 15.39 with their seeds, that satisfies (L3) and
(L5), passes the realised unit `𝗎_y` of every realisable central projection `y` unchanged. -/
theorem realUnit_passed_of_central (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin (N + 1) → Bool} {y pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hy : RealisableCentralProjection M sort y) (hpc' : IsPlace M sort pc')
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (h39' : FinePasses39 M d sort pc' FPc')
    (hSH' : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc' FPc')
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y' : Lifted X')
    (hL3 : rule_L3 Y' FPc') (hL5 : rule_L5 Y') :
    LiftPassesUnchanged Y' realString (realUnit (shoreKindCharts M) sort y) := by
  obtain ⟨⟨x, -⟩⟩ := M.nonemptyS
  have positive : 0 < q := Fin.pos x
  have hper : 0 < period := Nat.pos_of_neZero period
  have hL1 : rule_L1 Y' := rule_L1_shore xfer conj keep hpc' h39' Y'
  have hL4 : rule_L4 Y' := rule_L4_shore lxfer xfer roots conj keep positive hpc' Y'
  have hR0 : liftPassage_empty_statement Y' := by
    obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc'
    exact liftPassage_empty_shore M hsl hsr ha hb Y'
  have hcen' : RealisableCentralProjection M sort pc' :=
    realisableCentralProjection_place M xfer roots conj keep positive hpc'
  obtain ⟨hcup, hcup', -, -⟩ := lift_cups Y' FPc' hL3 hL5 hR0 hcen' hSH'.1 xfer positive hper conj keep
  exact realUnit_passed Y' hL1 hL4 hR0 hcup hcup' y hy

/-- **Lemma 15.46, last sentence, for the products of the realised units of a realisable central projection**. -/
theorem realUnitPow_passed_of_central (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin (N + 1) → Bool} {y pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hy : RealisableCentralProjection M sort y) (hpc' : IsPlace M sort pc')
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (h39' : FinePasses39 M d sort pc' FPc')
    (hSH' : letI : Nonempty pair.rightSupport := M.nonemptyS; Corner.FinePassesSeedHost M d sort pc' FPc')
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y' : Lifted X')
    (hL3 : rule_L3 Y' FPc') (hL5 : rule_L5 Y') (k : ℕ) :
    LiftPassesUnchanged Y' (realPow k) (realUnitPow M sort y k) := by
  have h1 := realUnit_passed_of_central lxfer xfer roots conj keep hy hpc' h39' hSH' Y' hL3 hL5
  have hL1 : rule_L1 Y' := rule_L1_shore xfer conj keep hpc' h39' Y'
  have hR0 : liftPassage_empty_statement Y' := by
    obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc'
    exact liftPassage_empty_shore M hsl hsr ha hb Y'
  exact realUnitPow_passed Y' hL1 hR0 y hy.1 h1 k

end Unit

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}

/-- **(L4) for the lift of a bundle at the first numbers** (Lemma 15.68): the lift `X^♮_1` carries every realisable
idempotent of `(𝒪 ⊗ 𝒪') ⊗ T` commuting with the two actions. -/
theorem bundleFirst_rule_L4 (lxfer : LocalToFine D period M.X hl hr) {pc : (shoreFamily M).Tup bundleSort → ℂ}
    (hpc : IsPlace M bundleSort pc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    rule_L4 (BundleData.first M xfer roots conj keep positive d B) :=
  rule_L4_shore lxfer xfer roots conj keep positive (pairPlace₁ M hpc) _

/-- **The lift of a bundle at the first numbers passes the realised units of the unit** (Lemma 15.68): the lift
`X^♮_1` passes every product `𝗎_𝟙 ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_𝟙` of the realised units of the unit of `𝒪 ⊗ 𝒪'` unchanged. -/
theorem bundleFirst_uncut_passed (lxfer : LocalToFine D period M.X hl hr) {pc : (shoreFamily M).Tup bundleSort → ℂ}
    (hpc : IsPlace M bundleSort pc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (k : ℕ) :
    LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B) (realPow k)
      (realUnitPow M bundleSort4 ((shoreFamily M).frameUnit bundleSort4) k) :=
  realUnitPow_passed_of_central lxfer xfer roots conj keep
    (realisableCentralProjection_frameUnit M xfer positive bundleSort4) (pairPlace₁ M hpc)
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d
      (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) bundleSort4
      (pairPlace₁ M hpc))
    (Corner.bothSidesFP_seedHost M xfer roots conj keep positive d bundleSort4 (pairPlace₁ M hpc))
    (BundleData.first M xfer roots conj keep positive d B)
    (Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d (pairPlace₁ M hpc) _)
    (Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d (pairPlace₁ M hpc) _) k

end Bundles

end SymPlGH.Paper.Section15Steps
