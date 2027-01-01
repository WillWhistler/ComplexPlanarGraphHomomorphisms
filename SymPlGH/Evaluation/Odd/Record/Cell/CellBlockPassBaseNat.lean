module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBaseNatWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The base cable of the whole host is natural for the slot twists of the passages of its blocks (Lemma 15.16)

Lemmas 15.16 and 15.17 (the passages of the vacua through the letters, the
braid relation), Lemmas 13.27 and 15.16.

The passage `g_B b x` of the vacuum `b` of the host through a letter `x` of the wire is the passage of the strand of
the lift `b` through the word of the letter, so the lifts carry the slot conjugates of its realization (B2 at the
passage of a strand, `RNatCell.conjLift_blockPass`). With the bridge of the host cable of the whole host to the lifts
and the old slot moves, the base cable at the datum with the wire is natural for every slot twist of the realized
passage `cellBlockPass b x` (`RNatCell.natW_otwist_cellBlockPass`): the braid relation of the host strands with the
strand of the block, read at the record.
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
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.AlphY Notation.FullCY Notation.RY Notation.HostY
  Notation.KW Notation.PW Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2
  Notation.StrandY_2 Notation.VacY Notation.PassY_2

/-- **B2 is carried along an identification of the index of a family of maps**: the lifts carry the slot conjugates
of a member of the family when they carry those of an equal-indexed one. -/
theorem conjLift_congr_index {α : Type} {s t : α → (RY).𝒜} (F : ∀ a, s a ⟶ t a) {a a' : α} (h : a = a')
    (hc : ConjLiftForm (Y := Y) (F a)) : ConjLiftForm (Y := Y) (F a') := by
  subst h
  exact hc

/-- **B2 at the passage of a strand of the cell through the word of a list in the reading** (Section 15). -/
theorem conjLift_strandPass_list (x : Bool) (l : List Bool) :
    ConjLiftForm (Y := Y) (Y.realizeWire ((StrandY x).pass (wireListWord Y l))) :=
  conjLift_congr_index Y (fun W => Y.realizeWire ((StrandY x).pass W)) (wireListWord_eq Y l).symm
    (conjLift_strandPass Y x l)

/-- **B2 at the passage of a vacuum of the host through a word** is B2 at the passage of the strand of its lift
through the word. -/
theorem conjLift_vacPass (b : Bool) (T : Detectors.Alpha.AWords (LObjY))
    (h : ConjLiftForm (Y := Y) (Y.realizeWire ((StrandY b).pass T))) :
    ConjLiftForm (Y := Y) (Y.realizeWire (U := blockWord Y b ⊗ T) (W := T ⊗ blockWord Y b) ((PassY).pass b T)) :=
  h

/-- **B2 at the passage of a vacuum of the host through a letter of the wire** (Section 15): the lifts
carry the slot conjugates of the realization of `g_B b x`. -/
theorem conjLift_blockPass (b x : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (blockPassMap Y b x)) :=
  conjLift_vacPass Y b (wireListWord Y [x]) (conjLift_strandPass_list Y b [x])

variable (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.p₀_NatW

variable (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y (PW) b)) (hper : 1 < period)
  {Uc : Matrix (Fin q) (Fin q) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j) (hNe : CellNatural Y N R' X E (CellWordCode.eOf (KW)))

set_option maxHeartbeats 240000 in
include hN hper h₁ h₂ hUL hNe in
/-- **The base cable at the datum with the wire is natural for the slot twists of the record cable of a vacuum lift
through a word of the wire** (Lemmas 13.27, 15.16 and 15.17), when that cable is an opened bimodule map. -/
theorem natW_otwist_liftCable (b : Bool) (l : List Bool)
    (hφ : (Rn).OBimod (RLaws) (liftCable Y N R' X E hK hO b l)) (k : (Rn).Perms) :
    NatW (RecordDatum.otwist (RLaws) k (liftCable Y N R' X E hK hO b l)) :=
  (exists_oldSlotMove Y N R' X E k).elim fun g₀ hg₀ =>
    (Y.exists_conj_treeSquare (PW) (wholeHostCab_bridge Y) (cellStrand_pass_actual Y b (wireListWord Y l)) g₀
      ((conjLift_strandPass_list Y b l).2.1 g₀)).elim fun ψ hψ =>
      baseNat_otwist_realNatAt Y N R' X E hK hO (KW) (PW) (p₀)
        (fun b => cellWirePass₀_cellWireLetter Y N R' X E hK hO (KW) (PW) UL b)
        (obimod_cellHostE Y N R' X E hK hO (KW) hNe)
        (fun d => X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL d))
        k g₀ hg₀ (cellStrand_pass_actual Y b (wireListWord Y l))
        (jSrc Y N R' X E (StrandY b).obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) (StrandY b).obj)
        (cellWord_wireListWord_tensor Y N R' X E (StrandY b).obj (wireListWord Y l))
        (cellWord_wireListWord_tensor Y N R' X E (wireListWord Y l) (StrandY b).obj)
        (cellWordEquiv_wireListWord_tensor Y N R' X E (StrandY b).obj (wireListWord Y l))
        (cellWordEquiv_wireListWord_tensor Y N R' X E (wireListWord Y l) (StrandY b).obj) hφ ψ hψ.1 hψ.2

include hN hper h₁ h₂ hUL hNe in
/-- **The base cable at the datum with the wire is natural for the slot twists of the realized passage of a vacuum of
the host through a letter of the wire** (Lemmas 13.27, 15.16 and 15.17), when that passage is natural for the
passages of the extra words. -/
theorem natW_otwist_cellBlockPass (b x : Bool) (hNB : CellNatural Y N R' X E (blockPassMap Y b x))
    (k : (Rn).Perms) : NatW (RecordDatum.otwist (RLaws) k (cellBlockPass Y N R' X E hK hO b x)) :=
  natW_otwist_liftCable Y N R' X E hK hO UL hN hper h₁ h₂ hUL hNe b [x]
    (obimod_cellBlockPass Y N R' X E hK hO b x hNB) k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
