module

public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15StepsSingleLiftsStatements
public import SymPlGH.Paper.Section15StepsLiftsWireCross

/-!
# Section 15.11, Lemma 15.52, last sentence: the lift of a single wire passes the realised units of every place

The rules (L4) and (L5) fail for the lift of a single wire; what it keeps is every place (Lemma 15.51) and the cups of
the legs (Lemma 15.52). These suffice for the realised units:

* `realUnit_passed_of_junctions`: a lift with (L1), the passage through the empty string, the two cups of a leg and
  the projection rule for the actions of `p_{c'}` at every junction passes the realised unit `𝗎_{c'}` unchanged;
* `letter_realUnitPow_passed`: the lift of a single wire, with (L1), every place (Lemma 15.51) and the two cups of a
  leg (Lemma 15.52), passes every product `𝗎_{c'} ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_{c'}` of the realised units of every place unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **The realised unit is passed, from the projection rule at the junctions** (Lemma 15.52, last sentence): a lift
with (L1), passing the identity of `𝒩` and the two cups of a leg unchanged, for which the passage through every
string commutes with the action of `p_{c'}` at every junction, passes the realised unit `𝗎_{c'}` unchanged. -/
theorem realUnit_passed_of_junctions {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hR0 : liftPassage_empty_statement Y)
    (hcup : LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort))
    (hcup' : LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort))
    (y : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hj : ∀ S S' : List Bool, relRule Y (S ++ S') (junctionAction (shoreKindCharts M) sort S S' y)) :
    LiftPassesUnchanged Y realString (realUnit (shoreKindCharts M) sort y) := by
  have j₁ : relRule Y realString
      (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y) :=
    hj [false] [true, false, true]
  have j₃ : relRule Y realString
      (junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) :=
    hj [false, true, false] [true]
  have j₁₃ : relRule Y realString
      (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y *
        junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) := by
    unfold relRule at j₁ j₃ ⊢
    rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y *
          junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
          junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
            junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, j₁, Matrix.mul_assoc, j₃, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact passes_of_relRule Y j₁₃ (nestedCup_passed Y hL1 hR0 hcup hcup')

/-- **Lemma 15.52, last sentence: the lift of a single wire passes the realised units of every place**: the lift `P`
of `F_L` or `F_R` at the place `c`, with (L1), every place (Lemma 15.51) and passing the two cups of a leg unchanged
(Lemma 15.52), passes every product `𝗎_{c'} ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_{c'}` of the realised units of every place `c'`
unchanged. -/
theorem letter_realUnitPow_passed (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)]) (hL1 : rule_L1 Pw)
    (hEP : everyPlace_statement b Pw)
    (hcup : LiftPassesUnchanged Pw [false, true] (cupMap (shoreFamily M) sort))
    (hcup' : LiftPassesUnchanged Pw [true, false] (cupMap' (shoreFamily M) sort))
    {y : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hy : IsPlace M sort y) (n : ℕ) :
    LiftPassesUnchanged Pw (realPow n) (realUnitPow M sort y n) := by
  have hR0 : liftPassage_empty_statement Pw := liftPassage_empty_of_place hpc Pw
  have hcen := (isPlace_letterFacts M sort y hy).2.1
  have h1 := realUnit_passed_of_junctions Pw hL1 hR0 hcup hcup' y (hEP y hy).2.2
  exact realUnitPow_passed Pw hL1 hR0 y hcen h1 n

end SymPlGH.Paper.Section15Steps
