module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeClosed
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProbeLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The moved legs of the chart of the host letters through `Λ` are natural (Lemma 15.17)

Lemma 15.17 (`Λ` the projection onto the crossed commutant), Lemmas 15.16 and 15.17.

`Λ` carried to the wire twin of the two probes, `I^* Λ I`, is an actual idempotent (`RNatCell.cellLamH_idem`: `I` is an
isometry and `Λ` is idempotent), so it carries its slot conjugates (`RNatCell.conjNatE_cellLamH`), and so does the
chart `Λ ≫ χ` of the host letters. With the bridges of the realized codes, its two legs moved to `d` and `dᵛ` are
natural for the passages of the extra words (`RNatCell.cellNatural_cellLegRW_jHostChartLam`,
`RNatCell.cellNatural_cellLegLW_jHostChartLam`).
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF Notation.LamPY
  Notation.IY Notation.AlphY

/-- **`Λ` carried to the wire twin of the two probes is idempotent**: `I` is an isometry and `Λ` is idempotent. -/
theorem cellLamH_idem (c : FineCut Y.d.conjMirror) : Y.cellLamH ≫ Y.cellLamH = Y.cellLamH := by
  have hI : (IY) ≫ (AWY).adjoint (IY) = 𝟙 _ :=
    InducedCategory.hom_ext (tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso)
  have hL := cellLambdaW_idem_Y Y c
  unfold cellLamH
  simp only [Category.assoc, reassoc_of% hI, reassoc_of% hL]

/-- **`Λ` carried to the wire twin of the two probes carries its slot conjugates**: it is an actual idempotent. -/
theorem conjNatE_cellLamH (c : FineCut Y.d.conjMirror) :
    ConjNatE (Y := Y) ((AlphY).realize Y.cellLamH.hom) :=
  conjNatE_realize_idem (cellLamH_actual Y) (congrArg (fun f => f.hom) (cellLamH_idem Y c))

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
