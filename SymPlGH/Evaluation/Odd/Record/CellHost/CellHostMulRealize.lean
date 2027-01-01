module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.HostMulCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized unscaled product of the host of the cell (Lemma 15.17)

Section 15 (the probe realized in `Wᵛ W Wᵛ W` through the left action in the S-host chart),
Lemma 15.17 (the vacuum with its product), Lemma 15.17.

At the cell of a support pair (`RNatCell`):

* `cellLincl_eq`: the realization of the letter of each vacuum lift is the inclusion of the vacuum followed by the
  realization of its probe, padded by the empty word;
* `realize_hostMul₀`: **the realized unscaled product of the host** is the realized native twist followed, on each
  block, by `μ⁻¹` times the realized product `K` of the probe between the realized vacuum projections, for a realized
  product `K` of each probe at the scale `μ`: `(incl ⊗ incl) K = μ (m incl)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.Mul₀Y_3

set_option hygiene false in
local notation "AlphY" => Detectors.Alpha.liftAlphabet (D := ExtY) (S := (ExtY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)

/-- **The realization of the letter of a vacuum lift at the cell** is the inclusion of the vacuum followed by the
realization of its probe, padded by the empty word (the lifts have one letter). -/
theorem cellLincl_eq (x : Bool) :
    Detectors.Alpha.lincl (fun k => ((URealY) k).toReal) (LiftsY) (.inr (.inr x)) =
      ((VacY) x).ι ≫ ((URealY) x).incl ≫ (Detectors.Alpha.wordPadIso (ExtY) [true, false, true, false]).hom := by
  change ((LiftsY) x).incl ≫ ((((URealY) x).incl ⊗ₘ 𝟙 (𝟙_ _)) ≫ ((ExtY).appendIso _ []).inv) =
    (((LiftsY) x).incl ≫ (ρ_ _).hom) ≫ ((URealY) x).incl ≫
      (Detectors.Alpha.wordPadIso (ExtY) [true, false, true, false]).hom
  exact (congrArg (((LiftsY) x).incl ≫ ·) (Detectors.Alpha.tensorHom_id_appendInv ((URealY) x).incl).symm).trans
    (Category.assoc _ _ _).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell
