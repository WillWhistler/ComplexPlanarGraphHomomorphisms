module

public import SymPlGH.Paper.Section15StepsLiftsCrossSingle
public import SymPlGH.Paper.Section15StepsLiftsRuleMaps

/-!
# Section 15.11, group D8: Lemmas 15.47 and 15.49 for the lifts of the objects of grade zero

* `liftCross_statement_of_rules` (Lemma 15.47): `c_{X,Y}` is a partial isometry onto `Y^♮ ⊗_𝒩 X^♮` that commutes
  with the two actions, with `R_{X,T_Y} (1 ⊗ ρ_Y) = (ρ_Y ⊗ 1) c_{X,Y}`, and carries both lifted units across.
* `liftCross_natural_holds` (Lemma 15.49, first argument): at a place, for the passages of Lemma 15.39,
  `c_{X₁,Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Y}` for every map `f` of `𝔉₀`.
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

section Statements

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin N → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Lemma 15.47 from the rules of the first lift**: for lifts of objects `X`, `Y` of grade zero at `c` and
`c'`, the lift of `X` having the projection rule (L4), passing the realised units `𝗎_{c'}`, and its lifted unit
passing the string `T_Y` (L2), and a realisation `ρ_Y` of the lift of `Y` that carries its lifted unit to a
positive multiple of the realised units, `c_{X,Y}` is a partial isometry from `X^♮ ⊗_𝒩 Y^♮` onto
`Y^♮ ⊗_𝒩 X^♮` that commutes with the two actions, `R_{X,T_Y} (1 ⊗ ρ_Y) = (ρ_Y ⊗ 1) c_{X,Y}`, and it carries
both lifted units across. -/
theorem liftCross_statement_of_rules
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d sort pc FP} {X' : GradeZeroRange M d sort pc' FP'} (Y₁ : Lifted X) (Y₂ : Lifted X')
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (hL4 : rule_L4 Y₁)
    (hunit : LiftPassesUnchanged Y₁ (realPow n) (realUnitPow M sort pc' n))
    (hvec : ∀ u₁, IsLiftedVector Y₁ (X.inclᴴ *ᵥ fun _ => 1) u₁ → LiftedVectorPasses Y₁ u₁ (realPow n)) :
    liftCross_statement Y₁ Y₂ n ρ ν := by
  intro hreal
  obtain ⟨h1, h2, h3, h4⟩ := liftCross_laws Y₁ Y₂ hL4 n ρ ν hreal.1
  exact ⟨h1, h2, h3, h4, fun u₁ u₂ hu₁ hu₂ =>
    ⟨liftCross_carries_right_unit Y₁ Y₂ hL4 n ρ ν _ hreal hunit u₂ hu₂,
      liftCross_carries_left_unit Y₁ Y₂ n ρ ν hreal.1 u₁ (hvec u₁ hu₁)⟩⟩

/-- **Lemma 15.49, naturality in the first argument**, at a place of the distinguished classes, for the
passages `FPc` of Lemma 15.39: for every map `f : X → X₁` of `𝔉₀` with its lift `f^♮`,
`c_{X₁,Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Y}`. -/
theorem liftCross_natural_holds
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc)
    {X X₁ : GradeZeroRange M d sort pc (fun T => FPc (padded T))} {X' : GradeZeroRange M d sort pc' FP'}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (n : ℕ) (ρ₂ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ)
    (ν₂ : ℝ) : liftCross_natural_statement Y Y₁ Y₂ n ρ₂ ν₂ :=
  fun _ f fl hf hfl =>
    liftCross_natural_left_of_L2 Y Y₁ Y₂ (rule_L2_shore xfer conj keep hpc h39 Y Y₁) f fl hf hfl n ρ₂ ν₂

end Statements

end SymPlGH.Paper.Section15Steps
