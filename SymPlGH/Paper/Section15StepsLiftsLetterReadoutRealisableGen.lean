module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutRealisable
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutGen

/-!
# Section 15.11, group D8: the readout of a fine letter is realisable, over charts `K` (Lemma 15.46, proof)

The readout `J = ε (1_H ⊗ ȷ ⊗ 1_M)` of a fine letter at charts `K` of Part D over the family of the shores is
realisable when the identities of the list wire and of the strings of legs of `K` are, the concatenations with
lists adjoined and the unit of the list algebra are, the projection onto the strings returning to the place is,
and the action `jl b` of the fine wire of each side `b` on the leg is realisable to the string `[true, false]` of
`K`; at the shore `jl = jmathLeg` (`jmathGen_shore`, `letterReadoutGen_shore`).

* `ConcatsRealisableGen`, `UnitRealisableGen`: the concatenations with lists adjoined and the unit of the list
  algebra are realisable, at `K`.
* `jmath_realisableGen`: `ȷ` with the lists adjoined, cut by the place, is realisable.
* `letterReadout_realisableGen`: the readout of a single fine letter is realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator

section Realisable

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)

/-- **The concatenations of strings with lists adjoined are realisable**, at the charts `K`. -/
def ConcatsRealisableGen : Prop :=
  ∀ T T' : List Bool, (((K.listChart sort).tensor (K.legString T)).tensor
    ((K.listChart sort).tensor (K.legString T'))).Realisable
      ((K.listChart sort).tensor (K.legString (T ++ T'))) (strConcat K sort T T')

/-- **The unit of the list algebra is realisable** as a state of the list wire of `K`. -/
def UnitRealisableGen : Prop :=
  (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable (K.listChart sort)
    (Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit sort z)

end Realisable

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (d : FineCodeData M.X S.charts.right S.charts.left)

/-- At the charts of the shore and the action `jmathLeg` of the fine wires on the leg, `ȷ` is the action of the
shore. -/
theorem jmathGen_shore {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (l : FineLetter) : jmathGen M (shoreKindCharts M) d sort pc (jmathLeg M d) l = jmath M d sort pc l := rfl

/-- At the charts of the shore and the action `jmathLeg` of the fine wires on the leg, the readout of a letter is
the readout of the shore. -/
theorem letterReadoutGen_shore {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (l : FineLetter) :
    letterReadoutGen M (shoreKindCharts M) d sort pc (jmathLeg M d) l = letterReadout M d sort pc l := rfl

include xfer in
/-- **The action `ȷ` of a fine letter, with the lists adjoined and cut by the place, is realisable**
(Lemma 15.46, proof), from the fine wire of the letter to `𝒩 ⊗ V Vᵛ`, when the unit of the list algebra, the
projection `(V Vᵛ)^c` onto the strings returning to the place and the action `ȷ` on the leg are. -/
theorem jmath_realisableGen {N : ℕ} (sort : Fin (N + 1) → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hunit : UnitRealisableGen K sort)
    (hret : K.Realisable sort [true, false] [true, false] (returning K sort pc [true, false]))
    (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
    (hleg : ∀ b, (fineWord M d b).Realisable (K.legString [true, false]) (jl b))
    (l : FineLetter) :
    (fineWord M d l.1).Realisable ((K.listChart sort).tensor (K.legString [true, false]))
      (jmathGen M K d sort pc jl l) := by
  have h1 := (fineWord_wire M xfer d l.1).unitLeft
  have h2 := hunit.tensor (hleg l.1)
  refine ((h1.comp h2).comp hret).of_eq ?_
  unfold jmathGen
  congr 1
  ext z φ
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [coordRelabel_apply, Matrix.kroneckerMap_apply]

include xfer in
/-- **The readout of a single fine letter is realisable** (Lemma 15.46, proof):
`J = ε_{Vᵛ V Vᵛ, V} (ε_{Vᵛ, V Vᵛ} (1_H ⊗ ȷ) ⊗ 1_M)` from `H ⊗ D ⊗ M` to `𝒩 ⊗ Vᵛ V Vᵛ V`, when the identities of the
list wire and of the strings of legs are realisable. -/
theorem letterReadout_realisableGen {N : ℕ} (sort : Fin (N + 1) → Bool)
    (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hLC : (K.listChart sort).Realisable (K.listChart sort) 1)
    (hLS : ∀ T : List Bool, (K.legString T).Realisable (K.legString T) 1)
    (hunit : UnitRealisableGen K sort) (hconc : ConcatsRealisableGen K sort)
    (hret : K.Realisable sort [true, false] [true, false] (returning K sort pc [true, false]))
    (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
    (hleg : ∀ b, (fineWord M d b).Realisable (K.legString [true, false]) (jl b))
    (l : FineLetter) :
    (((K.listChart sort).tensor (K.legString [false])).tensor
        ((fineWord M d l.1).tensor ((K.listChart sort).tensor (K.legString [true])))).Realisable
      ((K.listChart sort).tensor (K.legString realString))
      (letterReadoutGen M K d sort pc jl l) := by
  have hH := Realisable.one_tensor_one hLC (hLS [false])
  have hM := Realisable.one_tensor_one hLC (hLS [true])
  have a := Realisable.assocL hH (fineWord_wire M xfer d l.1) hM
  have j := hH.tensor (jmath_realisableGen M K xfer d sort pc hunit hret jl hleg l)
  have e1 := (j.comp (hconc [false] [true, false])).tensor hM
  have e2 := hconc [false, true, false] [true]
  refine ((a.comp e1).comp e2).of_eq ?_
  unfold letterReadoutGen
  rw [← mul_coordRelabel, Matrix.mul_assoc]
  rfl

end SymPlGH.Paper.Section15Steps
