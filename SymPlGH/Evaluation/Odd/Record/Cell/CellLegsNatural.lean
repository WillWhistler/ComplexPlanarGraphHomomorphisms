module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsTwistPins
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartLam
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The moved legs of a chart are natural for the passages of the extra words (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The right unitors of the letters of the wire carry their slot conjugates, so the legs of a chart carrying its slot
conjugates, moved to `d = Wᵛ` and to `dᵛ = W` (`RNatCell.cellLegRW`, `RNatCell.cellLegLW`), carry them
(`RNatCell.conjNatE_cellLegRW`, `RNatCell.conjNatE_cellLegLW`). With the bridges of the realized codes they are then
natural for the passages of the extra words (`RNatCell.cellNatural_cellLegRW`, `RNatCell.cellNatural_cellLegLW`), the
inputs of `RNatCell.obimod_legRWJ` and `RNatCell.obimod_legLWJ`. The chart `Λ ≫ χ` of the host letters carries its
slot conjugates when `Λ` carried to the wire twin does (`RNatCell.conjNatE_jHostChartLam`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.ExtCY_2

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

/-- **The realized inverse right unitor at a letter of the wire carries its slot conjugates.** -/
theorem conjNatE_realize_rightUnitor_inv_wire (b : Bool) :
    ConjNatE (Y := Y) ((AlphY).realize
      (ρ_ (show Detectors.Alpha.AWords (LObjY) from FreeMonoidalCategory.of (Sum.inl b))).inv.hom) := by
  have e := Detectors.Alpha.Realized.realize_rightUnitor_inv (AlphY)
    (FreeMonoidalCategory.of (Sum.inl b) : Detectors.Alpha.AWords (LObjY))
  refine ConjNatE.of_eq e ?_
  have h := appendIso_nil_rightUnitor (Y := Y) b
  have e2 : ((ExtCY).appendIso [b] [] ≪≫ ρ_ ((ExtCY).wordObj [b])).inv = 𝟙 _ :=
    Iso.inv_ext ((Category.comp_id _).trans h)
  exact ConjNatE.comp (ConjNatE.of_eq (Detectors.Alpha.Realized.realize_id (AlphY) _).symm (conjNatE_rproj _))
    (ConjNatE.of_eq e2 (conjNatE_id [b]))

/-- **The right leg of a chart carrying its slot conjugates, moved to `d`, carries them.** -/
theorem conjNatE_cellLegRW {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (Y.cellLegRW χ).hom) := by
  unfold cellLegRW
  exact conjNatE_homComp _ _ (conjNatE_homWhiskerRight _ H (conjNatE_realize_rightUnitor_wire true))
    (conjNatE_homComp _ _ (conjNatE_cellLegR hχ) (conjNatE_realize_rightUnitor_inv_wire true))

/-- **The left leg of a chart carrying its slot conjugates, moved to `dᵛ`, carries them.** -/
theorem conjNatE_cellLegLW {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (Y.cellLegLW χ).hom) := by
  unfold cellLegLW
  exact conjNatE_homComp _ _ (conjNatE_homWhiskerLeft H _ (conjNatE_realize_rightUnitor_wire false))
    (conjNatE_homComp _ _ (conjNatE_cellLegL hχ) (conjNatE_realize_rightUnitor_inv_wire false))

variable (Y)
variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
