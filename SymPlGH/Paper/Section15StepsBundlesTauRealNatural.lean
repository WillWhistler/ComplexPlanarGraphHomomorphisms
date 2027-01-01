module

public import SymPlGH.Paper.Section15StepsBundlesTauReal
public import SymPlGH.Paper.Section15StepsBundlesPhiNatural
public import SymPlGH.Paper.Section15StepsBundlesObjectBraid

/-!
# Section 15.11, Lemma 15.56 (v): the passages of the further lists through the readouts

A map commutes with the passages of the further lists `ℛ` when `CommutesPass` holds for the two passages of `ℛ`
through its source and its target. The passage of `ℛ` through a string `T` of legs with the lists `𝒩` adjoined is
`Φ_T = longStrPass` (by `ρ` through `𝒩`, then through `T`); through a string `W` of fine classes it is
`ρ_W^* = (listRhoPass t (wordCarrier W))^*`, letter by letter; through `H ⊗ W ⊗ M` it is `Φ_H`, then `ρ_W^*`, then
`Φ_M` (`hwmPass`).

* `hwmPass`: the passage of `ℛ` through `H ⊗ W ⊗ M`.
* `ReadoutNatural`: a family of readouts `J_W : H ⊗ W ⊗ M → 𝒩 ⊗ (Vᵛ V Vᵛ V)^n` commutes with the passages of `ℛ`.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N Pt : ℕ} (s : Fin N → Bool) (t : Fin Pt → Bool)

/-- **The passage of the further lists through `H ⊗ W ⊗ M`**: `Φ_H`, then `ρ_W^*` through the string `W` of fine
classes, then `Φ_M`. -/
abbrev hwmPass (L : List FineLetter) :
    Matrix ((((shoreFamily M).Tup s × strType q [false]) × (stringWire d L × ((shoreFamily M).Tup s × strType q [true]))) ×
        (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (((shoreFamily M).Tup s × strType q [false]) ×
        (stringWire d L × ((shoreFamily M).Tup s × strType q [true])))) ℂ :=
  successiveCarrierPassage (longStrPass (shoreKindCharts M) s t [false])
    (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
      (longStrPass (shoreKindCharts M) s t [true]))

/-- **A family of readouts commutes with the passages of the further lists**: for every string `W` of fine classes,
`(J_W ⊗ 1)(Φ_H then ρ_W^* then Φ_M) = Φ_{(Vᵛ V Vᵛ V)^n} (1 ⊗ J_W)`. -/
def ReadoutNatural (J : Readout M d s) : Prop :=
  ∀ L : List FineLetter,
    CommutesPass (hwmPass M d s t L) (longStrPass (shoreKindCharts M) s t (realPow (wordLen L))) (J L)

end Shores

end SymPlGH.Paper.Section15Steps
