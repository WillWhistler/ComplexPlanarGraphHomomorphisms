module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineMulActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartCollapse
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine product on the fine host letter read at the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the fine host `C = D_R ⊗ D_L` with the product
`(μ_(D_R) ⊗ μ_(D_L))(I ⊗ τ ⊗ I)`), Lemma 15.17 (the base change: the realisation
`F_B(f) = 1_B ⊗ f` at the last pair of slots), Lemma 15.16 (the chart product as a composite of
the carrier maps).

At the cell, the opened product of the fine host is the twisted product of the opened coordinate products of `D_R`,
`D_L` through the opened mixed exchange (`cellFineMul_eq_twist`). Each factor is the opening of a natural member and
reads at the last two slots as `1 ⊗ g`; the associators read as `1 ⊗` the coordinate associators; the whiskerings
read through the tensor rules, and the left tensor rule of `1 ⊗ g` through a unitary passage is `1 ⊗ 1 ⊗ g`. So the
opened product reads as `1 ⊗ μ₀`, `μ₀ = openedMul copyᴴ τ copyᴴ` the product of the fine host on its labels
(`pairRead_cellFineMul`), and the fine product on the fine host letter reads at the cell as `1 ⊗ μ₀`
(`cellRead_fineMulW`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.BBY Notation.JFDY_OActY_etc Notation.PBY
  Notation.JRY

/-- The base word of the letter `D_R`. -/
abbrev dRW : ReadWords.Words (JRY) := Word.letter (Sum.inr true)

/-- The base word of the letter `D_L`. -/
abbrev dLW : ReadWords.Words (JRY) := Word.letter (Sum.inr false)

open scoped Notation.dRY_dLY Notation.tauY_cpLY_etc

end RNatCell

end SymPlGH.Evaluation.Odd.Record
