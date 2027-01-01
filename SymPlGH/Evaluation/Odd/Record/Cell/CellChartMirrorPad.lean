module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockChartMirror
public import SymPlGH.Evaluation.Odd.Structure.BlockChartRead
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of each block of the cell is its own mirror, unscaled and in the middle pair
(Lemma 15.17)

See Lemma 15.17.

The chart `RNatCell.cellChart b` of the block `b` into the middle pair `[dᵛ, d]` is the scaled chart of
`RNatCell.cellVacChartW_mirror_true`/`_false` divided by the real scale `k'` of the unit of the other vacuum,
followed by the unitary `RNatCell.cellPadUnitors` of the letters `W Wᵛ` into the one-letter words. Hence it is its
own mirror for the Frobenius cap of its own vacuum and the cap of `W Wᵛ` transported into the one-letter words
(`RNatCell.cellPadCap`): `RNatCell.cellChart_mirror`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.HostY_2 Notation.sY Notation.dB
  Notation.LObjY Notation.EDagY Notation.PassY_2 Notation.NativeY Notation.AWY


/-- **The cap of `W Wᵛ` in the one-letter words** `[dᵛ] [d]`: the Frobenius cap of `W Wᵛ` after the adjoints of the
unitors on both legs. -/
abbrev cellPadCap : (wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true])
    ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  ((AWY).adjoint (cellPadUnitors Y) ⊗ₘ (AWY).adjoint (cellPadUnitors Y)) ≫ Y.cellPairMulW ≫
    (AWY).adjoint Y.cellPairUnitW

/-- The scale `k'` of the unit of a vacuum is nonzero. -/
theorem vacUnitScale_ne (b : Bool) : RangeClosure.k' ((VacY) b).s ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((VacY) b).closure.k_mul_k'

/-- **The chart of the first block is its own mirror**, unscaled and in the middle pair. -/
theorem cellChart_mirror_true :
    ((AWY).adjoint (cellChart Y true) ▷ blockWord Y true) ≫ ((VacY) true).alg.mul ≫
        (AWY).adjoint ((VacY) true).alg.unit =
      ((wireListWord Y [false] ⊗ wireListWord Y [true]) ◁ cellChart Y true) ≫ Y.cellPadCap := by
  have m := Y.cellVacChartW_mirror_true
  have hu := ((VacY) false).alg_unit
  have hp := rightUnitorInv_tensor_unitary (AWY) (FreeMonoidalCategory.of (Sum.inl false) :
    Detectors.Alpha.AWords (LObjY)) (FreeMonoidalCategory.of (Sum.inl true))
  have r := blockChart_mirror_unscaled_true (AWY) (vacUnitScale_ne Y false) (Complex.conj_ofReal _) hu
    (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false) Y.jHostChartL (cellPadUnitors Y) hp
    (((VacY) true).alg.mul ≫ (AWY).adjoint ((VacY) true).alg.unit) (Y.cellPairMulW ≫ (AWY).adjoint Y.cellPairUnitW)
    m
  kernel_exact r

/-- **The chart of the second block is its own mirror**, unscaled and in the middle pair. -/
theorem cellChart_mirror_false :
    ((AWY).adjoint (cellChart Y false) ▷ blockWord Y false) ≫ ((VacY) false).alg.mul ≫
        (AWY).adjoint ((VacY) false).alg.unit =
      ((wireListWord Y [false] ⊗ wireListWord Y [true]) ◁ cellChart Y false) ≫ Y.cellPadCap := by
  have m := Y.cellVacChartW_mirror_false
  have hu := ((VacY) true).alg_unit
  have hp := rightUnitorInv_tensor_unitary (AWY) (FreeMonoidalCategory.of (Sum.inl false) :
    Detectors.Alpha.AWords (LObjY)) (FreeMonoidalCategory.of (Sum.inl true))
  have r := blockChart_mirror_unscaled_false (AWY) (vacUnitScale_ne Y true) (Complex.conj_ofReal _) hu
    (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false) Y.jHostChartL (cellPadUnitors Y) hp
    (((VacY) false).alg.mul ≫ (AWY).adjoint ((VacY) false).alg.unit) (Y.cellPairMulW ≫ (AWY).adjoint Y.cellPairUnitW)
    m
  kernel_exact r

/-- **The chart of each block is its own mirror**, unscaled and in the middle pair (Lemma 15.17):
its adjoint bent through the Frobenius cap of its vacuum is the chart bent through the cap of `W Wᵛ` in the one-letter
words. -/
theorem cellChart_mirror : ∀ b : Bool,
    ((AWY).adjoint (cellChart Y b) ▷ blockWord Y b) ≫ ((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit =
      ((wireListWord Y [false] ⊗ wireListWord Y [true]) ◁ cellChart Y b) ≫ Y.cellPadCap
  | true => Y.cellChart_mirror_true
  | false => Y.cellChart_mirror_false

/-- **The unscaled Frobenius form of the vacuum `b`**: the unscaled product `(ι ⊗ ι) m ι^*` followed by the adjoint of
the unscaled unit `η ι^*`. -/
abbrev cellVacForm₀ (b : Bool) : blockWord Y b ⊗ blockWord Y b ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  ((((VacY) b).ιW ⊗ₘ ((VacY) b).ιW) ≫ (Detectors.Alpha.wordChain (LiftsY) b).mul ≫ (AWY).adjoint ((VacY) b).ιW) ≫
    (AWY).adjoint (cellUnitWord Y b)

/-- **The Frobenius form of a vacuum is its unscaled form** (the scales `k = c^(-1/2)`, `k' = c^(1/2)` are real and
inverse). -/
theorem cellVacForm_eq (b : Bool) :
    ((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit = Y.cellVacForm₀ b := by
  have r := form_of_scaled (AWY) ((VacY) b).alg_mul ((VacY) b).alg_unit ((VacY) b).closure.k_mul_k'
    (Complex.conj_ofReal _)
  kernel_exact r

/-- **The chart of each block is its own mirror for the unscaled form of its vacuum.** -/
theorem cellChart_mirror₀ (b : Bool) :
    ((AWY).adjoint (cellChart Y b) ▷ blockWord Y b) ≫ Y.cellVacForm₀ b =
      ((wireListWord Y [false] ⊗ wireListWord Y [true]) ◁ cellChart Y b) ≫ Y.cellPadCap := by
  have h1 := Y.cellChart_mirror b
  have h2 := Y.cellVacForm_eq b
  kernel_exact (congrArg (((AWY).adjoint (cellChart Y b) ▷ blockWord Y b) ≫ ·) h2).symm.trans h1

end RNatCell

end SymPlGH.Evaluation.Odd.Record
