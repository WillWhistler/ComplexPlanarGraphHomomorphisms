module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableNat
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The record cables of the vacuum lifts of the cell absorb and recover the projections of the strands (Lemma 15.16)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`), Lemma 15.16 (the passage of the host
is the cable of the strands of its two vacua; the strands are unitary passages).

At the cell, for a lift `x` with strand word `S_x`, its realized projection `e_x` (the realization of the identity of
`S_x`) and its record cable `p` through a word of the wire (`RNatCell.liftCable`):

* `RNatCell.liftCable_absorb_left`, `RNatCell.liftCable_absorb_right`: **`p (e_x ⊗ 1) = p` and `(1 ⊗ e_x) p = p`**;
* `RNatCell.liftCable_partialIso`: **`p p^* = e_x ⊗ 1`**, from the unitarity of the strand;
* `RNatCell.cellHostE_under_strands`: **the realized projection of the host lies under `e_true ⊗ e_false`**, along the
  identification of the record word of the host with the juxtaposition of the strand words.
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




/-- The realized identity of a strand word beside a word of the wire is the realization of the identity of the
juxtaposition, in the coordinates of the juxtaposed record words. -/
theorem otensor_realNat_id_oid (x : Bool) (l : List Bool) :
    RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _))
        (RecordDatum.oid (RLaws) (cwd (wireListWord Y l))) =
      RA (𝟙 (StrandY x).obj ⊗ₘ 𝟙 (wireListWord Y l))
        (actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _))
        (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) :=
  have eW : realNat Y N R' X E hK hO (𝟙 (wireListWord Y l)) ((EActY).id_mem _) =
      RecordDatum.oid (RLaws) (cwd (wireListWord Y l)) :=
    (realNat_eq_realNatAt Y N R' X E hK hO _ _).trans (realNat_id_wireList Y N R' X E hK hO l)
  (congrArg (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _)))
    eW.symm).trans (otensor_realNat_eq_realNatAt Y N R' X E hK hO ((EActY).id_mem _) ((EActY).id_mem _))

/-- The opened identity of a word of the wire beside the realized identity of a strand word. -/
theorem otensor_oid_realNat_id (x : Bool) (l : List Bool) :
    RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwd (wireListWord Y l)))
        (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _)) =
      RA (𝟙 (wireListWord Y l) ⊗ₘ 𝟙 (StrandY x).obj)
        (actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _))
        (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj) (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj) :=
  have eW : realNat Y N R' X E hK hO (𝟙 (wireListWord Y l)) ((EActY).id_mem _) =
      RecordDatum.oid (RLaws) (cwd (wireListWord Y l)) :=
    (realNat_eq_realNatAt Y N R' X E hK hO _ _).trans (realNat_id_wireList Y N R' X E hK hO l)
  (congrArg (fun A => RecordDatum.otensor (RLaws) A
      (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _))) eW.symm).trans
    (otensor_realNat_eq_realNatAt Y N R' X E hK hO ((EActY).id_mem _) ((EActY).id_mem _))

/-- **The record cable of a lift absorbs the realized projection of its strand before it**: `p (e_x ⊗ 1) = p`. -/
theorem liftCable_absorb_left (x : Bool) (l : List Bool) :
    RecordDatum.ocomp (RLaws) (liftCable Y N R' X E hK hO x l)
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _))
          (RecordDatum.oid (RLaws) (cwd (wireListWord Y l)))) =
      liftCable Y N R' X E hK hO x l := by
  have hp := cellStrand_pass_actual Y x (wireListWord Y l)
  have hT : InducedCategory.Hom.hom (𝟙 (StrandY x).obj ⊗ₘ 𝟙 (wireListWord Y l)) ∈ (EActY).actual :=
    actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _)
  have e1 := otensor_realNat_id_oid Y N R' X E hK hO x l
  have e2 := ocomp_realNatAt Y N R' X E hK hO hT hp (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l))
    (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj)
  have hg : (𝟙 (StrandY x).obj ⊗ₘ 𝟙 (wireListWord Y l)) ≫ (StrandY x).pass (wireListWord Y l) =
      (StrandY x).pass (wireListWord Y l) :=
    (congrArg (fun f => f ≫ (StrandY x).pass (wireListWord Y l))
      (MonoidalCategory.id_tensorHom_id (StrandY x).obj (wireListWord Y l))).trans (Category.id_comp _)
  have e3 := realNatAt_congr Y N R' X E hK hO hg ((EActY).comp_mem hT hp) hp
    (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj)
  exact (congrArg (RecordDatum.ocomp (RLaws) (liftCable Y N R' X E hK hO x l)) e1).trans (e2.trans e3)

/-- **The record cable of a lift absorbs the realized projection of its strand after it**: `(1 ⊗ e_x) p = p`. -/
theorem liftCable_absorb_right (x : Bool) (l : List Bool) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwd (wireListWord Y l)))
          (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _)))
        (liftCable Y N R' X E hK hO x l) =
      liftCable Y N R' X E hK hO x l := by
  have hp := cellStrand_pass_actual Y x (wireListWord Y l)
  have hT : InducedCategory.Hom.hom (𝟙 (wireListWord Y l) ⊗ₘ 𝟙 (StrandY x).obj) ∈ (EActY).actual :=
    actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _)
  have e1 := otensor_oid_realNat_id Y N R' X E hK hO x l
  have e2 := ocomp_realNatAt Y N R' X E hK hO hp hT (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l))
    (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj) (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj)
  have hg : (StrandY x).pass (wireListWord Y l) ≫ (𝟙 (wireListWord Y l) ⊗ₘ 𝟙 (StrandY x).obj) =
      (StrandY x).pass (wireListWord Y l) :=
    (congrArg (fun f => (StrandY x).pass (wireListWord Y l) ≫ f)
      (MonoidalCategory.id_tensorHom_id (wireListWord Y l) (StrandY x).obj)).trans (Category.comp_id _)
  have e3 := realNatAt_congr Y N R' X E hK hO hg ((EActY).comp_mem hp hT) hp
    (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj)
  exact (congrArg (fun A => RecordDatum.ocomp (RLaws) A (liftCable Y N R' X E hK hO x l)) e1).trans (e2.trans e3)

/-- **The record cable of a lift followed by its adjoint is the realized projection of its strand beside the word**:
`p p^* = e_x ⊗ 1`, from the unitarity of the strand. -/
theorem liftCable_partialIso (x : Bool) (l : List Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (liftCable Y N R' X E hK hO x l))
        (liftCable Y N R' X E hK hO x l) =
      RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _))
        (RecordDatum.oid (RLaws) (cwd (wireListWord Y l))) := by
  have hp := cellStrand_pass_actual Y x (wireListWord Y l)
  have hpa : ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint
      ((StrandY x).pass (wireListWord Y l))).hom ∈ (EActY).actual := (EActY).adjoint_mem hp
  have hT : InducedCategory.Hom.hom (𝟙 (StrandY x).obj ⊗ₘ 𝟙 (wireListWord Y l)) ∈ (EActY).actual :=
    actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _)
  have e1 := oadj_realNatAt Y N R' X E hK hO hp hpa (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l))
    (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj)
  have e2 := ocomp_realNatAt Y N R' X E hK hO hp hpa (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l))
    (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj) (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l))
  have hg : (StrandY x).pass (wireListWord Y l) ≫
      (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((StrandY x).pass (wireListWord Y l)) =
      𝟙 (StrandY x).obj ⊗ₘ 𝟙 (wireListWord Y l) :=
    ((StrandY x).unitary' (wireListWord Y l)).trans (MonoidalCategory.id_tensorHom_id _ _).symm
  have e3 := realNatAt_congr Y N R' X E hK hO hg ((EActY).comp_mem hp hpa) hT
    (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l))
  exact (congrArg (fun A => RecordDatum.ocomp (RLaws) A (liftCable Y N R' X E hK hO x l)) e1).trans
    ((e2.trans e3).trans (otensor_realNat_id_oid Y N R' X E hK hO x l).symm)

set_option maxHeartbeats 500000 in
/-- **A realized map of a juxtaposition lies under the realized identities of the two words**: along the
identification of the record word of `A ⊗ B` with the juxtaposition of the record words, `(e_A ⊗ e_B) g = g`. -/
theorem realNat_under_tensor_id {A B : Detectors.Alpha.AWords (LObjY)} (g : A ⊗ B ⟶ A ⊗ B)
    (hg : g.hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 A) ((EActY).id_mem _))
          (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)))
        (RecordDatum.ocast (Rn) (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B))
          (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B)) (realNat Y N R' X E hK hO g hg)) =
      RecordDatum.ocast (Rn) (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B))
        (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B)) (realNat Y N R' X E hK hO g hg) := by
  have hT : InducedCategory.Hom.hom (𝟙 A ⊗ₘ 𝟙 B) ∈ (EActY).actual :=
    actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _)
  have hj : (Equiv.cast (congrArg (WordIdx (Rn).letterDim)
      (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B)).symm)).trans (cwe (A ⊗ B)) = jSrc Y N R' X E A B :=
    (appendIdx_cellWordEquiv Y N R' X E A B).symm
  have a := ocast_realNatAt Y N R' X E hK hO g hg (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B))
    (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B)) (cwe (A ⊗ B)) (cwe (A ⊗ B))
  rw [hj] at a
  have eT := otensor_realNat_eq_realNatAt Y N R' X E hK hO (g := 𝟙 A) (h := 𝟙 B) ((EActY).id_mem _)
    ((EActY).id_mem _)
  have e2 := ocomp_realNatAt Y N R' X E hK hO hg hT (jSrc Y N R' X E A B) (jSrc Y N R' X E A B) (jSrc Y N R' X E A B)
  have hg' : g ≫ (𝟙 A ⊗ₘ 𝟙 B) = g :=
    (congrArg (fun f => g ≫ f) (MonoidalCategory.id_tensorHom_id A B)).trans (Category.comp_id g)
  have e3 := realNatAt_congr Y N R' X E hK hO hg' ((EActY).comp_mem hg hT) hg (jSrc Y N R' X E A B)
    (jSrc Y N R' X E A B)
  exact (congrArg₂ (RecordDatum.ocomp (RLaws)) eT a).trans ((e2.trans e3).trans a.symm)

section Host

without_info_trees
variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}
  (K : CellWordCode Y (BraidedY).hostDetector.obj e mu u)

/-- **The realized projection of the host lies under the realized projections of its two strands**: along the
identification of the record word of the host with the juxtaposition of the strand words,
`(e_true ⊗ e_false) e = e`. -/
theorem cellHostE_under_strands :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _))
          (realNat Y N R' X E hK hO (𝟙 (StrandY false).obj) ((EActY).id_mem _)))
        (RecordDatum.ocast (Rn) (cellHostWord_strands Y N R' X E).symm (cellHostWord_strands Y N R' X E).symm
          (cellHostE Y N R' X E hK hO K)) =
      RecordDatum.ocast (Rn) (cellHostWord_strands Y N R' X E).symm (cellHostWord_strands Y N R' X E).symm
        (cellHostE Y N R' X E hK hO K) :=
  realNat_under_tensor_id Y N R' X E hK hO (A := (StrandY true).obj) (B := (StrandY false).obj) e
    (CellWordCode.he K)

end Host

end RNatCell

end SymPlGH.Evaluation.Odd.Record
