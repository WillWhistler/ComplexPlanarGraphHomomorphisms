module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsPlaces

/-!
# Lemma 15.45 (10a): realisable central projections act alike on the two sides of a lift over a variable `K`

The declarations of `Section15StepsLiftsPlaces` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Opened (cableBlocks cableBlocks_succ)
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}

/-- **Lemma 15.45, first statement: every realisable central projection acts in the same way from the
left and from the right on the lift**, by the projection rule (L4) for the empty string, where the
passage `R_{X,∅}` is the identity of `X^♮`. -/
theorem lift_placesGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (hL4 : rule_L4Gen Y) (hR0 : liftPassage_empty_statementGen Y)
    (y : CodeFamily.Tup (shoreFamily M) sort → ℂ) (hy : RealisableCentralProjectionGen M K sort y) :
    Y.Λ.bim.l y = Y.Λ.bim.r y := by
  obtain ⟨hcen, hidem, -, hreal⟩ := hy
  obtain ⟨-, -, hRl, hRr, -⟩ := Y.isPass []
  set R := Y.R [] with hRdef
  set ι := emptyIns (M := M) (sort := sort) (q := q) with hι
  set l := Y.Λ.bim.l
  set r := Y.Λ.bim.r
  have hLR := listLeft_eq_listRight_of_central sort y hcen
  have hEr : adjLeft (Y := strType q []) (shoreFamily M) sort y =
      adjRight (shoreFamily M) sort (K.strCarrier []) y := by
    change listLeft (shoreFamily M) sort y ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      adjRight (shoreFamily M) sort (CodeFamily.Carrier.unitC (shoreFamily M)) y
    rw [adjRight_unitC, hLR]
  have hrel : relRuleGen Y [] (adjLeft (Y := strType q []) (shoreFamily M) sort y) := by
    refine hL4 [] _ hreal ?_ fun η => ⟨?_, adjLeft_adjRight_comm _ _ _ _ _⟩
    · rw [← adjLeft_mul, hidem]
    · rw [← adjLeft_mul, ← adjLeft_mul, hcen η]
  have hrel' : (adjLeft (Y := strType q []) (shoreFamily M) sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * R =
      R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier []) y) := by
    rw [← hEr]; exact hrel.symm
  have hRl' : R * (l y ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
      (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ)) =
      (adjLeft (Y := strType q []) (shoreFamily M) sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * R := hRl y
  have hRr' : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort (K.strCarrier []) y) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
        (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ) ⊗ₖ r y) * R := hRr y
  have hW : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort * l y =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
        (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ) ⊗ₖ r y) *
        (R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort) := by
    rw [Matrix.mul_assoc, ← kron_one_onesSecond, ← Matrix.mul_assoc, Matrix.mul_assoc R,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show l y ⊗ₖ ι = (l y ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
        (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hRl', hrel', hRr']
    simp only [Matrix.mul_assoc]
  have h0 : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort =
      (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort :=
    hR0
  rw [h0] at hW
  have hcomm : ∀ η, r y * l η = l η * r y := fun η => (Y.Λ.bim.comm η y).symm
  have hW' : (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
      onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort * l y =
      (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
      onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort * r y := by
    rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show ι ⊗ₖ r y = (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ r y) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      Matrix.mul_assoc _ ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ r y),
      balanceWith_commute_right hcomm, Matrix.mul_assoc, Matrix.mul_assoc, kron_one_onesFirst]
    simp only [Matrix.mul_assoc]
  have hV : (actionMap (F := shoreFamily M) sort l * (ιᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) *
      ((ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ιᴴ ⊗ₖ _), ← Matrix.mul_assoc (ιᴴ ⊗ₖ _), ← Matrix.mul_kronecker_mul,
      emptyIns_iso, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul, ← Matrix.mul_assoc]
    exact listAction_balance_left_inverse sort l Y.Λ.bim.isLeftActionOf
  calc l y = (actionMap (F := shoreFamily M) sort l * (ιᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) *
        ((ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
          onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort) * l y := by rw [hV, Matrix.one_mul]
    _ = (actionMap (F := shoreFamily M) sort l * (ιᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) *
        ((ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
          onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort) * r y := by rw [Matrix.mul_assoc _ _ (l y), hW', ← Matrix.mul_assoc]
    _ = r y := by rw [hV, Matrix.one_mul]

end Shores

end SymPlGH.Paper.Section15Steps
