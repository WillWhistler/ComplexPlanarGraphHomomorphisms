module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the strands of the cell through the words of the vacua are natural (Section 15)

Lemmas 15.16 and 15.17.

The strand of a vacuum lift passes the unscaled unit `u_b` of the vacuum `b` beside any word as the unitors, so the
anchor `u_x ⊗ u_b → u_b ⊗ u_x` of the passage of the strand `x` through the word of the vacuum `b` is literal; with the
maps back of the two units (the Grams `|S_x|`, `|S_b|`, nonzero) the passage carries its slot conjugates
(`conjLift_strandPass_block`, B2 as for a word in the wire). At bridged realized codes the passage is therefore natural
for the passages of the extra words (`cellNatural_strandPass_block_bridged`), and so is the identity of the strand word
of a lift (`cellNatural_strandId_bridged`).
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
open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O
    R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.EActY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.StrandY_4 Notation.Rn Notation.RLaws Notation.RY

set_option maxHeartbeats 440000 in
/-- **B2 at the passage of a strand of the cell through the word of a vacuum** (Section 15): the
anchors `u_x ⊗ u_b → u_b ⊗ u_x` of the unscaled units, passed literally by the strand, carry their slot conjugates,
with the maps back of the two units. -/
theorem conjLift_strandPass_block (x b : Bool) :
    ConjLiftForm (Y := Y) (Y.realizeWire ((StrandY x).pass (blockWord Y b))) := by
  have hanc : ((λ_ _).inv ≫ (vacUnit₀ Y x ⊗ₘ vacUnit₀ Y b)) ≫ (StrandY x).pass (blockWord Y b) =
      (λ_ _).inv ≫ (vacUnit₀ Y b ⊗ₘ vacUnit₀ Y x) :=
    Detectors.Alpha.anchor_of_unitPass (cellStrand_unit₀_pass Y x _) (vacUnit₀ Y b)
  have hback' : ((λ_ _).inv ≫ (vacUnit₀ Y b ⊗ₘ vacUnit₀ Y x)) ≫
      ((vacUnitRetr Y b ⊗ₘ vacUnitRetr Y x) ≫ (λ_ _).hom) =
      ((cellVacSupport Y.M b : ℂ) * (cellVacSupport Y.M x : ℂ)) • 𝟙 _ :=
    tensor_states_back₂ (vacUnit₀_back Y b) (vacUnit₀_back Y x)
  have hract : (RY).act (Y.realizeWire ((vacUnitRetr Y b ⊗ₘ vacUnitRetr Y x) ≫ (λ_ _).hom)) :=
    realizeWire_act' ((EActY).comp_mem (actual_tensorHom_mem (EActY) (vacUnitRetr_actual Y b)
      (vacUnitRetr_actual Y x)) ((EActY).leftUnitor_mem _))
  exact conjLift_of_conjAnchor Y (realizeWire_act' (cellStrand_pass_actual Y x _)) _ _
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire hanc))
    (conjAnc_of_retract (conjNat_tensorStates (cutState_vacUnit₀ Y x).conj_nat (cutState_vacUnit₀ Y b).conj_nat)
      (conjNat_tensorStates (cutState_vacUnit₀ Y b).conj_nat (cutState_vacUnit₀ Y x).conj_nat) hract
      (mul_ne_zero (cellVacSupport_ne Y b) (cellVacSupport_ne Y x)) (realizeWire_back hback'))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
