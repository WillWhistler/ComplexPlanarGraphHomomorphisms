module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadout

/-!
# Section 15.11, group D8: the readout of a single fine letter (Lemma 15.46), over charts `K`

The action `ȷ : D → E_c` of a fine wire on the leg (Lemma 15.46, proof): for `F_L` the multiplication of the
leg `V` by the indicator function of a fine class of rows, a diagonal matrix of `V Vᵛ`; for `F_R` the same for
the fine classes of columns transported by the edge. With the lists adjoined, `ȷ(d)` is the vector `𝟙 ⊗ ȷ(d)`
cut by the place. The readout of a letter is `J = ε (1_H ⊗ ȷ ⊗ 1_M) : H ⊗ D ⊗ M → 𝒩 ⊗ Vᵛ V Vᵛ V`.

* `classDiag b φ`: the matrix on `V` of the fine class `φ` of the side `b`.
* `jmathVec l φ`: `ȷ(e_φ)` as a vector of `V Vᵛ`, the same for a dual letter (turned into a letter by the
  cups of the fine classes).
* `jmath l`: `ȷ : D → 𝒩 ⊗ V Vᵛ`, cut by the place.
* `letterReadout l`: `J = ε_{Vᵛ V Vᵛ, V} (ε_{Vᵛ, V Vᵛ} (1_H ⊗ ȷ) ⊗ 1_M)`.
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
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

  (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The action `ȷ` of a fine letter on the leg**, with the lists adjoined: `𝟙 ⊗ ȷ(e_φ)` cut by the place,
a map `D → 𝒩 ⊗ T` to the string `T = [true, false]` of `K`, for the action `jl b : D → T` of the fine wire of the
side `b` on the leg. -/
def jmathGen (l : FineLetter) : Matrix (G × strType q [true, false]) (fineWire d l.1) ℂ :=
  returning K sort pc [true, false] *
    Matrix.of fun (z : G × strType q [true, false]) (φ : fineWire d l.1) =>
      (shoreFamily M).frameUnit sort z.1 * jl l.1 z.2 φ

/-- **The readout of a single fine letter** `J = ε (1_H ⊗ ȷ ⊗ 1_M) : H ⊗ D ⊗ M → 𝒩 ⊗ Vᵛ V Vᵛ V`. -/
def letterReadoutGen (l : FineLetter) :
    Matrix (G × strType q realString)
      ((G × strType q [false]) × (fineWire d l.1 × (G × strType q [true]))) ℂ :=
  (strConcatTo K sort [false, true, false] [true] realString rfl *
    ((strConcatTo K sort [false] [true, false] [false, true, false] rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmathGen M K d sort pc jl l)) ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))).submatrix id
    (Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true])).symm

end SymPlGH.Paper.Section15Steps
