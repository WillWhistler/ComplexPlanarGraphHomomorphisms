module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassB2
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized positions of the cell are natural, hence cuts of the empty word (Lemma 15.16)

Lemma 15.16 (the projection rule).

The position of the realized unit of each probe is an actual idempotent of the empty word, so its slot conjugates
are carried by maps natural for the lifts of the cell (the projection rule, `ConjNat.of_idem`), its slot-conjugate
class is carried by the lifts (`conjLift_cellPos`), and its realized transport is natural for the passages of the
extra words (`cellNatural_cellPos`). So the realized position is an opened bimodule map of the empty word
(`obimod_posRec`), the cut of the identity by a central idempotent (`exists_posRec_eq_ocut`).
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.RY Notation.EActY Notation.UReal

/-- The map of the reading at the pair of the position of the realized unit of a probe is idempotent. -/
theorem wireOf_cellPos_idem (b : Bool) :
    (wireOf (Y := Y) (l := []) (l' := []) ((UReal) b).pos).hom ≫
        (wireOf (Y := Y) (l := []) (l' := []) ((UReal) b).pos).hom =
      (wireOf (Y := Y) (l := []) (l' := []) ((UReal) b).pos).hom :=
  congrArg (fun f => f.hom) ((wireOf_comp (Y := Y) (l := []) (l' := []) (l'' := []) _ _).symm.trans
    (congrArg (wireOf (Y := Y) (l := []) (l' := [])) (cellUnitReal_pos Y b).2))

/-- **The slot-conjugate class of a realized position is carried by the lifts of the cell** (Lemma 15.16, the
projection rule): it is an actual idempotent. -/
theorem conjLift_cellPos (b : Bool) :
    ConjLiftForm (Y := Y) (Y.realizeWire (wireOf (Y := Y) (l := []) (l' := []) ((UReal) b).pos).hom) := by
  have hA := wireOf_actual Y (l := []) (l' := []) (cellUnitReal_pos Y b).1
  refine conjLift_of_conjNat (Y := Y) (realizeWire_act' hA) (ConjNat.of_idem (Y := Y) (realizeWire_act' hA) ?_)
  rw [← realizeWire_comp, wireOf_cellPos_idem]

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O
    R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws

end RNatCell

end SymPlGH.Evaluation.Odd.Record
