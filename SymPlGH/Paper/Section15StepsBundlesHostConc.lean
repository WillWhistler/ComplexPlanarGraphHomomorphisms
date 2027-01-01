module

public import SymPlGH.Paper.Section15StepsBundlesEmbed

/-!
# Section 15.11, group D10: the concatenations of the host over the longer lists

For the proof of Lemma 15.56, (iii): `Γ` carries the three concatenations from which the host modules of the lift are
built (Lemma 15.43(iv)) over `𝒩' = 𝒩 ⊗ ℛ` to the concatenations over `𝒩` beside the product of `ℛ`.

* `longOut_hostConc`: `ε : M ⊗ H → E`, the host `E = (V Vᵛ)^c`.
* `longOut_leftConc`: the left action `𝒩 ⊗ H → H`.
* `longOut_rightConc`: the right action `M ⊗ 𝒩 → M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section HostConc

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M
local notation "s'" => CodeFamily.appendSort t s

/-- **The concatenation `ε : M ⊗ H → E` of the host over the longer lists, carried by `Γ`.** -/
theorem longOut_hostConc :
    longOut Fs s t ((shoreKindCharts M).strCarrier (padded [])) * strConcatTo Ks s' [true] [false] (padded []) rfl =
      (longConcat Fs s t ((shoreKindCharts M).strCarrier [true]) ((shoreKindCharts M).strCarrier [false])).submatrix
          (fun p : ((Fs).Tup s × strType q (padded [])) × (Fs).Tup t =>
            ((p.1.1, strAppendEquiv [true] [false] p.1.2), p.2)) id *
        (longOut Fs s t ((shoreKindCharts M).strCarrier [true]) ⊗ₖ longOut Fs s t ((shoreKindCharts M).strCarrier [false])) :=
  longOut_strConcat Ks s t [true] [false]

/-- **The left action `𝒩 ⊗ H → H` over the longer lists, carried by `Γ`.** -/
theorem longOut_leftConc :
    longOut Fs s t ((shoreKindCharts M).strCarrier [false]) * strConcatTo Ks s' [] [false] [false] rfl =
      (longConcat Fs s t ((shoreKindCharts M).strCarrier []) ((shoreKindCharts M).strCarrier [false])).submatrix
          (fun p : ((Fs).Tup s × strType q [false]) × (Fs).Tup t =>
            ((p.1.1, strAppendEquiv [] [false] p.1.2), p.2)) id *
        (longOut Fs s t ((shoreKindCharts M).strCarrier []) ⊗ₖ longOut Fs s t ((shoreKindCharts M).strCarrier [false])) :=
  longOut_strConcat Ks s t [] [false]

/-- **The right action `M ⊗ 𝒩 → M` over the longer lists, carried by `Γ`.** -/
theorem longOut_rightConc :
    longOut Fs s t ((shoreKindCharts M).strCarrier [true]) * strConcatTo Ks s' [true] [] [true] rfl =
      (longConcat Fs s t ((shoreKindCharts M).strCarrier [true]) ((shoreKindCharts M).strCarrier [])).submatrix
          (fun p : ((Fs).Tup s × strType q [true]) × (Fs).Tup t =>
            ((p.1.1, strAppendEquiv [true] [] p.1.2), p.2)) id *
        (longOut Fs s t ((shoreKindCharts M).strCarrier [true]) ⊗ₖ longOut Fs s t ((shoreKindCharts M).strCarrier [])) :=
  longOut_strConcat Ks s t [true] []

end HostConc

end SymPlGH.Paper.Section15Steps
