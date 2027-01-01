module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The record cable of the host of the cell as the cable of the lifts (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.16 (the passage of the host is the cable of the strands), Lemma 15.16 (the
projection rule for the vacua is the rule for the lifts).

The record cable of the host of the cell through a word of the wire is the realized projection of the host beside the
word, followed by the record cable of the two vacuum lifts beside the realized identities of the strand words
(`RNatCell.letterCable_eq_strandCable`). So the cable of the host is natural for an opened bimodule map of the word as
soon as the record cables of the two lifts through the word are (`RNatCell.hostCable_natural_of_lifts`), for a
projection natural for the passages of the extra words and right-linear realizations of the identity of the strand
word of the lift `true` and of its record cable: the maps beside the word are moved by the interchange law.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.StrandY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.BraidedY

without_info_trees
open scoped Notation.cwe

without_info_trees
open scoped Notation.cwd

without_info_trees
open scoped Notation.rwY

without_info_trees
open scoped Notation.RA

without_info_trees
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



/-- The record word of the host of the cell is the juxtaposition of the record words of the two strands. -/
theorem cellHostWord_strands :
    cwd (StrandY true).obj ++ cwd (StrandY false).obj = cellHostWord Y N R' X E (BraidedY).hostDetector.obj :=
  List.map_append.symm

section Host

without_info_trees
variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}
  (K : CellWordCode Y (BraidedY).hostDetector.obj e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj ⟶
    Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj}
  (Pp : LetterPasses (AlphY) (BraidedY).hostDetector.obj e.hom Pi mu.hom u.hom)
  (hP : ∀ b, (Pp.pass b).map = ((BraidedY).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom)
  (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E (BraidedY).hostDetector.obj ++ [c])
    ([c] ++ cellHostWord Y N R' X E (BraidedY).hostDetector.obj))
  (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)

set_option maxHeartbeats 380000 in
/-- The realized projection of the host beside the word of a list is the opened tensor product of the realized host
with the identity of the record word of the list. -/
theorem hostE_whiskerRight_wireList (l : List Bool) (heW : (e ▷ wireListWord Y l).hom ∈ (EActY).actual) :
    RA (e ▷ wireListWord Y l) heW (jSrc Y N R' X E (BraidedY).hostDetector.obj (wireListWord Y l))
      (jSrc Y N R' X E (BraidedY).hostDetector.obj (wireListWord Y l)) =
      RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.oid (RLaws) (cwd (wireListWord Y l))) := by
  have h1W : InducedCategory.Hom.hom (𝟙 (wireListWord Y l)) ∈ (EActY).actual := (EActY).id_mem _
  have t₁ := realNatAt_congr Y N R' X E hK hO (MonoidalCategory.tensorHom_id e (wireListWord Y l)).symm heW
    (actual_tensorHom_cell Y (CellWordCode.he K) h1W)
    (jSrc Y N R' X E (BraidedY).hostDetector.obj (wireListWord Y l))
    (jSrc Y N R' X E (BraidedY).hostDetector.obj (wireListWord Y l))
  have t₂ := otensor_realNatAt_cast Y N R' X E hK hO (CellWordCode.he K) h1W rfl rfl rfl rfl
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have t₃ := congrArg (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K))
    (realNat_id_wireList Y N R' X E hK hO l)
  exact t₁.trans (t₂.symm.trans t₃)

set_option maxHeartbeats 360000 in
include hP hpass in
/-- **The record cable of the host of the cell through a word of the wire is the realized projection beside the word
followed by the record cable of the two vacuum lifts** (Lemmas 15.16 and 15.17), the lift `false` passing first,
beside the realized identities of the strand words, along the identification of the record word of the host with the
juxtaposition of the record words of the strands. -/
theorem letterCable_eq_strandCable (l : List Bool) :
    RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass (cwd (wireListWord Y l)) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.ocast (Rn) (congrArg (· ++ cwd (wireListWord Y l)) (cellHostWord_strands Y N R' X E))
          (congrArg (cwd (wireListWord Y l) ++ ·) (cellHostWord_strands Y N R' X E))
          (RecordDatum.strandCable (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _))
            (liftCable Y N R' X E hK hO true l)
            (realNat Y N R' X E hK hO (𝟙 (StrandY false).obj) ((EActY).id_mem _))
            (liftCable Y N R' X E hK hO false l)))
        (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
          (RecordDatum.oid (RLaws) (cwd (wireListWord Y l)))) := by
  have he : e ≫ e = e := K.laws.2.2.2.1
  have hpT := cellStrand_pass_actual Y true (wireListWord Y l)
  have hpF := cellStrand_pass_actual Y false (wireListWord Y l)
  have hcW : ((α_ (StrandY true).obj (StrandY false).obj (wireListWord Y l)).hom ≫
      ((StrandY true).obj ◁ (StrandY false).pass (wireListWord Y l)) ≫
      (α_ (StrandY true).obj (wireListWord Y l) (StrandY false).obj).inv ≫
      ((StrandY true).pass (wireListWord Y l) ▷ (StrandY false).obj) ≫
      (α_ (wireListWord Y l) (StrandY true).obj (StrandY false).obj).hom).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).comp_mem ((EActY).whiskerLeft_mem _ hpF)
      ((EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _)
        ((EActY).comp_mem ((EActY).whiskerRight_mem _ hpT) ((EActY).associator_mem _ _ _))))
  have heW : (e ▷ wireListWord Y l).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ (CellWordCode.he K)
  have hcab : treeHostCab Y Pp (WireTree.ofList l) = (e ▷ wireListWord Y l) ≫
      ((α_ (StrandY true).obj (StrandY false).obj (wireListWord Y l)).hom ≫
      ((StrandY true).obj ◁ (StrandY false).pass (wireListWord Y l)) ≫
      (α_ (StrandY true).obj (wireListWord Y l) (StrandY false).obj).inv ≫
      ((StrandY true).pass (wireListWord Y l) ▷ (StrandY false).obj) ≫
      (α_ (wireListWord Y l) (StrandY true).obj (StrandY false).obj).hom) :=
    treeHostCab_eq_lifts Y Pp he hP (WireTree.ofList l)
  have L1 := letterCable_hostCable Y N R' X E hK hO K Pp pass hpass l
  have L3 := realNatAt_congr Y N R' X E hK hO hcab (hostCable_actual Y K Pp l) ((EActY).comp_mem heW hcW)
    (jSrc Y N R' X E (BraidedY).hostDetector.obj (wireListWord Y l))
    (jSrc Y N R' X E (wireListWord Y l) (BraidedY).hostDetector.obj)
  have L3' := (ocomp_realNatAt Y N R' X E hK hO heW hcW
    (jSrc Y N R' X E (BraidedY).hostDetector.obj (wireListWord Y l))
    (jSrc Y N R' X E (BraidedY).hostDetector.obj (wireListWord Y l))
    (jSrc Y N R' X E (wireListWord Y l) (BraidedY).hostDetector.obj)).symm
  -- the projection beside the word
  have L4 := hostE_whiskerRight_wireList Y N R' X E hK hO K l heW
  -- the cable of the strands in the coordinates of the juxtaposed words
  have L5 := realNatAt_cablePass_jSrc Y N R' X E hK hO hpF hpT hcW
  exact L1.trans (L3.trans (L3'.trans (congrArg₂ (RecordDatum.ocomp (RLaws)) L5 L4)))

include hP hpass in
/-- **The cable of the host of the cell through a word of the wire is natural for an opened bimodule map of the word
when the record cables of the two vacuum lifts through the word are** (Section 15): for a projection
natural for the passages of the extra words, with the realized identity of the strand word of the lift `true` and
its record cable right-linear. The maps beside the word are moved by the interchange law. -/
theorem hostCable_natural_of_lifts (hNe : CellNatural Y N R' X E e) (l : List Bool)
    {J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l))} (hJ : (Rn).OBimod (RLaws) J)
    (hPA : (Rn).OLin (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)))
    (hLA : (Rn).OLin (RLaws) (liftCable Y N R' X E hK hO true l))
    (nat : ∀ x, RecordDatum.CableNat (RLaws) (liftCable Y N R' X E hK hO x l) J) :
    RecordDatum.CableNat (RLaws)
      (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass (cwd (wireListWord Y l))) J := by
  have hS : RecordDatum.CableNat (RLaws)
      (RecordDatum.strandCable (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _))
        (liftCable Y N R' X E hK hO true l)
        (realNat Y N R' X E hK hO (𝟙 (StrandY false).obj) ((EActY).id_mem _))
        (liftCable Y N R' X E hK hO false l)) J :=
    RecordDatum.cableNat_strands hJ hPA
      (leftLinear_realNatAt Y N R' X E hK hO (g := 𝟙 (StrandY true).obj) ((EActY).id_mem _) _ _) hLA
      (leftLinear_realNatAt Y N R' X E hK hO (g := 𝟙 (StrandY false).obj) ((EActY).id_mem _) _ _)
      (leftComm_realNatAt Y N R' X E hK hO (g := 𝟙 (StrandY false).obj) ((EActY).id_mem _) _ _)
      (leftComm_realNatAt Y N R' X E hK hO (cellStrand_pass_actual Y false (wireListWord Y l)) _ _)
      (nat true) (nat false)
  have hE := obimod_cellHostE Y N R' X E hK hO K hNe
  have h := RecordDatum.cableNat_ocomp_otensor hJ hE.2.2 hE.1
    (RecordDatum.cableNat_ocast_host (cellHostWord_strands Y N R' X E) hS)
  have hq := letterCable_eq_strandCable Y N R' X E hK hO K Pp hP pass hpass l
  exact (congrArg (fun F => RecordDatum.CableNat (RLaws) F J) hq).mpr h

end Host

end RNatCell

end SymPlGH.Evaluation.Odd.Record
