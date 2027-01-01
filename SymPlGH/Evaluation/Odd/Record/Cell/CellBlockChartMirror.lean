module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacChartCupMirror
public import SymPlGH.Decision.Spaces.Pair.ChartCupMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCupIntertwine
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Structure.BlockChartMirror
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the twisted vacuum of the cell intertwines the Frobenius cups, as maps of words (Lemma 15.17)

See Lemma 15.17.

At the cell, the chart of the two vacuum letters into `W Wᵛ` (`RNatCell.cellVacChartW`, the inclusions of the letters
of the lifts into the probes followed by the chart of the host letters) intertwines the cup of the Frobenius algebra
`W Wᵛ` (`RNatCell.cellPairUnitW`, `RNatCell.cellPairMulW`) with the unscaled cup `η₀ m₀†` of the twisted host on the
other leg (`RNatCell.cellVacChartW_cup_intertwine`, from `RNatCell.cellVacChart_cup_intertwine`), and so the caps
(`RNatCell.cellVacChartW_cap_intertwine`): the input `hI` of `blockChart_mirror_true` and `blockChart_mirror_false`
at the cell.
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

/-- The chart of the two vacuum letters into `W Wᵛ`, as a map of words. -/
abbrev cellVacChartW : blockWord Y true ⊗ blockWord Y false ⟶
    (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
      Detectors.Alpha.AWords (LObjY)) :=
  (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false) ≫ Y.jHostChartL

/-- The unit of the Frobenius algebra `W Wᵛ`, as a map of words. -/
abbrev cellPairUnitW : 𝟙_ _ ⟶ (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
      Detectors.Alpha.AWords (LObjY)) :=
  InducedCategory.homMk (InducedCategory.homMk (BimCat.dualEnd (WY) (sY)).unit)

/-- The product of the Frobenius algebra `W Wᵛ`, as a map of words. -/
abbrev cellPairMulW : ((FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
      Detectors.Alpha.AWords (LObjY)) ⊗ (FreeMonoidalCategory.of (Sum.inl false) ⊗
        FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY))) ⟶
      (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
        Detectors.Alpha.AWords (LObjY)) :=
  InducedCategory.homMk (InducedCategory.homMk (BimCat.dualEnd (WY) (sY)).mul)

/-- **The chart of the vacuum letters intertwines the cups**, as maps of words. -/
theorem cellVacChartW_cup_intertwine :
    Y.cellPairUnitW ≫ (AWY).adjoint Y.cellPairMulW ≫ (_ ◁ (AWY).adjoint Y.cellVacChartW) =
      (Unit₀Y) ≫ (AWY).adjoint (Mul₀Y) ≫ (Y.cellVacChartW ▷ _) := by
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  kernel_exact Y.cellVacChart_cup_intertwine

/-- **The chart of the vacuum letters intertwines the caps**, as maps of words. -/
theorem cellVacChartW_cap_intertwine :
    (_ ◁ Y.cellVacChartW) ≫ Y.cellPairMulW ≫ (AWY).adjoint Y.cellPairUnitW =
      ((AWY).adjoint Y.cellVacChartW ▷ _) ≫ (Mul₀Y) ≫ (AWY).adjoint (Unit₀Y) := by
  kernel_exact cap_intertwine_of_cup (AWY) Y.cellPairUnitW Y.cellPairMulW (Unit₀Y) (Mul₀Y) Y.cellVacChartW
    Y.cellVacChartW_cup_intertwine

/-- **The host cap of the cell intertwined by the chart of the vacuum letters**, with the scaled products and units
of the two vacua. -/
theorem cellVacChartW_hostCap :
    (_ ◁ Y.cellVacChartW) ≫ Y.cellPairMulW ≫ (AWY).adjoint Y.cellPairUnitW =
      ((AWY).adjoint Y.cellVacChartW ▷ _) ≫ twist _ _ (PassY).nativeTwist ≫
        (((VacY) true).alg.mul ⊗ₘ ((VacY) false).alg.mul) ≫
        ((AWY).adjoint ((VacY) true).alg.unit ⊗ₘ (AWY).adjoint ((VacY) false).alg.unit) ≫ (λ_ _).hom := by
  have h0 := Y.cellVacChartW_cap_intertwine
  have hs := hostCap_of_scaled (AWY) (PassY).nativeTwist ((VacY) true).alg_mul ((VacY) false).alg_mul
    ((VacY) true).alg_unit ((VacY) false).alg_unit ((VacY) true).closure.k_mul_k' ((VacY) false).closure.k_mul_k'
    (Complex.conj_ofReal _) (Complex.conj_ofReal _)
  kernel_exact h0.trans (congrArg (fun g => ((AWY).adjoint Y.cellVacChartW ▷ _) ≫ g) hs.symm)

/-- **The scaled chart of the first block is its own mirror**, as maps of words (Lemma 15.17): the
chart of the vacuum letters after the unit of the second vacuum, bent through the cap of the first vacuum, is its
adjoint bent through the cap of `W Wᵛ`. -/
theorem cellVacChartW_mirror_true :
    ((AWY).adjoint ((ρ_ _).inv ≫ (_ ◁ ((VacY) false).alg.unit) ≫ Y.cellVacChartW) ▷ _) ≫
        ((VacY) true).alg.mul ≫ (AWY).adjoint ((VacY) true).alg.unit =
      (_ ◁ ((ρ_ _).inv ≫ (_ ◁ ((VacY) false).alg.unit) ≫ Y.cellVacChartW)) ≫ Y.cellPairMulW ≫
        (AWY).adjoint Y.cellPairUnitW := by
  have hI := Y.cellVacChartW_hostCap
  have hB := ((VacY) false).alg.mul_unit
  have hφ := (NativeY).twist.unitL'
  have hφB := unitL_adjoint_of_scaled (AWY) ((VacY) false).alg.unit (PassY).nativeTwist one_ne_zero
    (by simpa only [one_smul] using hφ)
  kernel_exact blockChart_mirror_true (AWY) ((VacY) true).alg.unit ((VacY) false).alg.unit ((VacY) true).alg.mul
    ((VacY) false).alg.mul (PassY).nativeTwist Y.cellVacChartW (Y.cellPairMulW ≫ (AWY).adjoint Y.cellPairUnitW) hB
    hφB hI

/-- **The scaled chart of the second block is its own mirror**, as maps of words (Lemma 15.17). -/
theorem cellVacChartW_mirror_false :
    ((AWY).adjoint ((λ_ _).inv ≫ (((VacY) true).alg.unit ▷ _) ≫ Y.cellVacChartW) ▷ _) ≫
        ((VacY) false).alg.mul ≫ (AWY).adjoint ((VacY) false).alg.unit =
      (_ ◁ ((λ_ _).inv ≫ (((VacY) true).alg.unit ▷ _) ≫ Y.cellVacChartW)) ≫ Y.cellPairMulW ≫
        (AWY).adjoint Y.cellPairUnitW := by
  have hI := Y.cellVacChartW_hostCap
  have hA := ((VacY) true).alg.mul_unit
  have hφ := (NativeY).twist.unitR
  have hφA : (_ ◁ ((VacY) true).alg.unit) ≫ (PassY).nativeTwist =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (((VacY) true).alg.unit ▷ _) := by
    simpa only [Category.assoc] using hφ
  kernel_exact blockChart_mirror_false (AWY) ((VacY) true).alg.unit ((VacY) false).alg.unit ((VacY) true).alg.mul
    ((VacY) false).alg.mul (PassY).nativeTwist Y.cellVacChartW (Y.cellPairMulW ≫ (AWY).adjoint Y.cellPairUnitW) hA
    hφA hI

end RNatCell

end SymPlGH.Evaluation.Odd.Record
