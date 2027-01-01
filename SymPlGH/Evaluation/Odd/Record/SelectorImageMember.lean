module

public import SymPlGH.Evaluation.Odd.Record.SelectorDescend
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelector
public import SymPlGH.Evaluation.Odd.Record.CompositeCountsTraces
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The selector with a right image over the field lies in the scalar letter algebra (Lemma 15.17)

See Lemma 15.17.

If the right image of a reader under a central selector is over the field, some element of the scalar letter
algebra gives the same image (`RNatCell.CellBentData.mem_of_selector_image`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix
namespace SymPlGH.Evaluation.Odd.Record

/-- A complex matrix over the field `L` is the image of a matrix over `L`. -/
theorem MatOverL.lift_entries {L : ExactFieldPresentation} {I J : Type} {V : Matrix I J ℂ}
    (hV : MatOverL L V) : ∃ V' : Matrix I J L.K, V'.map L.complexEmbedding = V := by
  choose f hf using hV
  exact ⟨Matrix.of f, Matrix.ext hf⟩

namespace RecordDatum
/-- A reference image over `L` descends to a left multiplication by an element over `L`. -/
theorem descend_ref_image {L : ExactFieldPresentation} (R : RecordDatum L)
    {Y U B : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (m : Matrix R.Reg (R.Reg × R.Reg) ℂ) (hm : ∀ i a b, L.complexEmbedding (R.mul i (a,b)) = m i (a,b))
    (P : Matrix (Y × R.Reg) (R.Reg × Y) ℂ) (hP : MatOverL L P)
    (V T : Matrix (R.Reg × U) B ℂ) (hV : MatOverL L V) (hT : MatOverL L T) (z : R.Reg → ℂ)
    (hc : leftMulM m z = rightMulM m z)
    (hp : MatrixPassNatural P P (leftMulM m z))
    (he : T = (leftMulM m z ⊗ₖ (1 : Matrix U U ℂ)) * V) :
    ∃ g, R.IsCentral g ∧ MatrixPassNatural P P (leftMulM m (fun i => L.complexEmbedding (g i))) ∧
      T = (R.leftMulC g ⊗ₖ (1 : Matrix U U ℂ)) * V := by
  obtain ⟨P',rfl⟩ := hP.lift_entries
  obtain ⟨V',rfl⟩ := hV.lift_entries
  obtain ⟨T',rfl⟩ := hT.lift_entries
  have eq : R.mul.map L.complexEmbedding = m := Matrix.ext fun i ⟨a,b⟩ => hm i a b
  obtain ⟨g,hg,hgp,hge⟩ := descend_selector_image R P' V' T' z (by rwa [eq]) (by rwa [eq]) (by rw [eq, ← he])
  refine ⟨g,hg,?_,hge.symm⟩
  have hh : R.leftMulC g = leftMulM m (fun i => L.complexEmbedding (g i)) := by
    ext i j
    simp only [leftMulC, leftMul, leftMulM, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hm]
  rwa [← hh]
end RecordDatum

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Evaluation.Odd.Structure (leftMulM)
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rb_3 Notation.lawsb_3


include Np in
set_option maxHeartbeats 1500000 in
/-- A selector image of a cell bent datum is a left multiplication by a member applied to `V`. -/
theorem CellBentData.mem_of_selector_image (I : CellBentData Y Np R' X E)
    (hP : ∀ s, (N.family.code s).P = 1) {sJ sZ : Bool ⊕ N.τ}
    (f : Matrix (N.family.code sJ).H (N.family.code sZ).H ℂ)
    (hE : MatrixPassNatural ((frobPairCarrier period N.V' N.W' 0).pass sJ)
      ((frobPairCarrier period N.V' N.W' 0).pass sZ) fᴴ)
    (hEl : ∀ t, MatrixPassNatural (N.family.T sJ t) (N.family.T sZ t) fᴴ)
    (i : Fin (Fintype.card (Cd.X sJ))) (j : Fin (Fintype.card (Cd.X sZ)))
    {U B : Type} [Fintype U] [DecidableEq U]
    (V T : Matrix ((Rb).Reg × U) B ℂ) (hV : MatOverL X.L V) (hT : MatOverL X.L T)
    (he : T = ((show Matrix (Rb).Reg (Rb).Reg ℂ from
      leftMulM R'.toSlotFrame.mul (CentreSelector.g R' i j f)) ⊗ₖ (1 : Matrix U U ℂ)) * V) :
    ∃ g, ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).mem g ∧ T = ((Rb).leftMulC g ⊗ₖ (1 : Matrix U U ℂ)) * V := by
  have hp : MatOverL X.L (X.pairPass 0) := X.pairPassB_mem E 0
  obtain ⟨g,hg,hpass,him⟩ := RecordDatum.descend_ref_image (Rb) R'.toSlotFrame.mul X.emb_mul_eq
    (X.pairPass 0) hp V T hV hT (CentreSelector.g R' i j f)
    (CentreSelector.slot_central R' i j hP f hEl)
    (ResolvedChargedData.pairPass_leftMulM_positionMapSum_cup X fᴴ hE i j) he
  exact ⟨g, I.mem_of_passWirePair hg (X.bendWire_cut_wirePair E hg hpass), him⟩
end RNatCell
end HostData
end SymPlGH.Evaluation.Odd.Record
