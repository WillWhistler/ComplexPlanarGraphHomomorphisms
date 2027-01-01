module

public import SymPlGH.Paper.Section44SupplyW
public import SymPlGH.Paper.Section44SumGenAll

/-!
# The listed data at the lift detectors at the stable length of Step 5 (Theorem 44.4)

`liftListedData_of_inputsP` with the listed data at the stable length of Step 5
(`liftListedData_of_inputsPW`), from the column inputs at leaf bound `3 · 2^{t+1}`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Detectors

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

open SymPlGH.Decision.Compile.Bal.Graded (LiftListedDataPW)
open SymPlGH.Paper.PrintedRows (sumGenAllPrinted)

universe u v

section Lift

open SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Fine SymPlGH.Assembly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {Dc : ChainData d act} {Pk : Type} {S : Pk → Dc.ProbeSide} [Dc.FamilyLaws S] (B : FamBridge Dc S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (Dc.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

/-- **The listed data of the sorted odd branch at the lift detectors from the column inputs, at the stable
length of Step 5**: the hypothesis `LiftListedDataPW` of `oddSupplyAt_of_liftPW`, from column inputs at the detector data of the total-zero lifts and the
realization of the ambient given by `G₀`. -/
theorem liftListedData_of_inputsPW (x : OddInts) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀) (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (mate : SelfMate (d := d) X)
    (I : OddColumnInputs x c w (liftDetectorData B ru X hru fix hut law symm hn gram)
      (aAmbientRealization G₀ (lobj X)))
    (hk : F₀.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F₀.k)
    (hΞ : Fintype.card Ξ ≤ 2 * oddTableQ x.1 x.2.1) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hx : OddFitsP paperLengthsP x)
    (hleaf : x.2.2.1 = 3 * 2 ^ (I.cc.1 + 1)) (hxn : x.1 = w.n)
    (hleg : ∀ b, Fintype.card (I.Gw.obj (I.D.letter b)).bim.ι ≤ oddTableK (oddTableQ x.1 x.2.1) * oddTableQ x.1 x.2.1) :
    LiftListedDataPW B ru X hru fix hut law symm hn gram x (printedPeriodOf I.cc.1) c w L G₀ rows fin mate := fun hne =>
  oddListData_of_inputs_printedW sumGenAllPrinted x c w L (aAmbient_rows (lobj X) rows) (aAmbient_finiteDimensional (lobj X) fin)
    (liftDetectorData B ru X hru fix hut law symm hn gram) (liftAmbient_sums B.real ru X hru fix hut law)
    (liftCentralDuals B.real ru X hru fix hut law symm mate) (aAmbientRealization G₀ (lobj X)) I hk hk0 hΞ hmom hwn
    hcexp hm hx (aAmbient_unit_ne_zero (lobj X) hne) (w' := 3 * 2 ^ I.cc.1) (by rw [hleaf, pow_succ]; ring) rfl hxn hleg

end Lift

end SymPlGH.Decision.Compile.Bal.OddCol
