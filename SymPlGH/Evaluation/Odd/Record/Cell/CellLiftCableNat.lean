module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftPresent
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Evaluation.Odd.Record.CableNatFrame
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The record cable of a vacuum lift natural for a map of a word of the wire, from the square at the frame
(Section 15)

Lemma 15.16 (an `A`-bimodule projection on `F_A(T)` is a `K'`-bimodule projection of the realisation, to which
clause (d) applies, and the two free presentations carry the identity back to `A`), Lemmas 13.19, 13.25 and 15.17.

For the vacuum lift `x` of the cell and a list `l` of the letters `W`, `Wᵛ`:

* `RNatCell.wordPassAt_cellWord`: the passage of the datum with the wire through the record word of a word over the
  alphabet of the cell is the passage of the regular frame through its carrier, on the coordinates of its base word;
* `RNatCell.cellWireMat`, `cellWireMat_apply`: a map of the record word of a word read in `ℂ` at the unit, on the
  coordinates of the base word;
* `RNatCell.liftCable_absorb`: the record cable of the lift absorbs the realized identity of the word of the strand
  beside the word;
* `RNatCell.liftCable_cableNat_of_frame`: **the record cable of the lift is natural for a map `J` of the word** when
  the realization of the passage of the lift beside the passage of the regular frame through the record word of the
  lift, cut by the realization of its projection (the map of `cellPin_square`), is natural for the matrix of `J`:
  the record cable is the realization of the transported passage of the strand (`cellLiftGV`) in the coordinates of
  the juxtaposed base words (`cableNat_of_frame_square`).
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
open scoped Notation.Xc

without_info_trees
open scoped Notation.Wv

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



/-- **The passage of the datum with the wire through the record word of a word over the alphabet of the cell** is
the compressed passage of the regular frame through its carrier, on the coordinates of the base word. -/
theorem wordPassAt_cellWord (laws : (Rn).Laws) (V : Detectors.Alpha.AWords (LObjY)) :
    RecordDatum.WordPassAt laws
      (R'.carrierPass ((X.adjoinWireWordCarrier R' E false (cwd V)).ofEquiv (cwe V).symm)) (cwd V) (cwe V) := by
  unfold RecordDatum.WordPassAt
  funext a b
  obtain ⟨y, r⟩ := a
  obtain ⟨r', z⟩ := b
  refine (X.adjoinWire_wordPassage_tie R' E false laws _ y r r' z).trans ?_
  show R'.carrierPass _ (y, r) (r', z) = R'.carrierPass _ (cwe V y, r) (r', cwe V z)
  rw [FrobCodeFamily.Coords.FrameResolution.carrierPass_ofEquiv]
  simp only [reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    Equiv.symm_apply_apply]
  rfl

/-- **A map of the record word of a word, read in `ℂ` at the unit, on the coordinates of the base word.** -/
def cellWireMat (V : Detectors.Alpha.AWords (LObjY)) (J : (Rn).OMap (cwd V) (cwd V)) :
    Matrix (Fin k' × Wv V) (Fin k' × Wv V) ℂ :=
  ((atUnit ((Rn).regAlgebra (RLaws)) J).map X.L.complexEmbedding).submatrix
    ((Equiv.refl (Fin k')).prodCongr (cwe V).symm) ((Equiv.refl (Fin k')).prodCongr (cwe V).symm)

/-- The matrix of a map of a record word reads its values at the unit. -/
theorem cellWireMat_apply (V : Detectors.Alpha.AWords (LObjY)) (J : (Rn).OMap (cwd V) (cwd V))
    (a b : (Rn).Reg × WordIdx (Rn).letterDim (cwd V)) :
    X.L.complexEmbedding (atUnit ((Rn).regAlgebra (RLaws)) J a b) =
      cellWireMat Y N R' X E V J (a.1, cwe V a.2) (b.1, cwe V b.2) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [cellWireMat, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.symm_apply_apply, Matrix.map_apply]
  rfl

/-! ### Cut strands -/

/-- **The record cable of a cut strand of the cell through a word of the wire**: the realization of the passage of
the strand through the word, in the coordinates of the juxtaposed record words. -/
def strandCable (T : CellCutStrand Y) (l : List Bool) :
    (Rn).OMap (cwd T.obj ++ cwd (wireListWord Y l)) (cwd (wireListWord Y l) ++ cwd T.obj) :=
  RA (T.pass (wireListWord Y l)) (T.pass_actual _)
    (jSrc Y N R' X E T.obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) T.obj)

set_option maxHeartbeats 450000 in
/-- **The record cable of a cut strand absorbs the realized cut of its word beside the word.** -/
theorem strandCable_absorb (T : CellCutStrand Y) (l : List Bool) :
    strandCable Y N R' X E hK hO T l =
      RecordDatum.ocomp (RLaws) (strandCable Y N R' X E hK hO T l)
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO T.cut T.cut_actual)
        (RecordDatum.oid (RLaws) (cwd (wireListWord Y l)))) := by
  have h1A : T.cut.hom ∈ (EActY).actual := T.cut_actual
  have h1V : InducedCategory.Hom.hom (𝟙 (wireListWord Y l)) ∈ (EActY).actual := (EActY).id_mem _
  have hw : (T.cut ▷ wireListWord Y l).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ h1A
  have hp := T.pass_actual (wireListWord Y l)
  have L4 : RA (T.cut ▷ wireListWord Y l) hw (jSrc Y N R' X E T.obj (wireListWord Y l))
      (jSrc Y N R' X E T.obj (wireListWord Y l)) =
      RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO T.cut h1A)
        (RecordDatum.oid (RLaws) (cwd (wireListWord Y l))) :=
    (realNatAt_congr Y N R' X E hK hO (MonoidalCategory.tensorHom_id _ _).symm hw
      (actual_tensorHom_cell Y h1A h1V) _ _).trans
      ((otensor_realNatAt_cast Y N R' X E hK hO h1A h1V rfl rfl rfl rfl (Equiv.ext fun _ => rfl)
        (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)).symm.trans
        (congrArg (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO T.cut h1A))
          (realNat_id_wireList Y N R' X E hK hO l)))
  have hcomp : T.pass (wireListWord Y l) = (T.cut ▷ wireListWord Y l) ≫ T.pass (wireListWord Y l) :=
    (T.cut_pass (wireListWord Y l)).symm
  have e1 := realNatAt_congr Y N R' X E hK hO hcomp hp ((EActY).comp_mem hw hp)
    (jSrc Y N R' X E T.obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) T.obj)
  have e2 := ocomp_realNatAt Y N R' X E hK hO hw hp (jSrc Y N R' X E T.obj (wireListWord Y l))
    (jSrc Y N R' X E T.obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) T.obj)
  exact e1.trans (e2.symm.trans (congrArg (RecordDatum.ocomp (RLaws) (RA (T.pass (wireListWord Y l)) hp
    (jSrc Y N R' X E T.obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) T.obj))) L4))

/-- **The record cable of a cut strand through a word of the wire is natural for a map `J` of the word**
(Section 15) when the realization of the passage of the strand, beside the passage of the regular frame through the
record word of the strand cut by the realization `Ê` of its cut, is natural for the matrix of `J`: the record cable is
that realization in the coordinates of the juxtaposed base words and absorbs the realized cut
(`cableNat_of_frame_square`). -/
theorem strandCable_cableNat_of_frame (T : CellCutStrand Y) (l : List Bool)
    {J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l))}
    (hsq : strandRG Y N.G N.mixed Cd R' T.obj (wireListWord Y l) (T.pass (wireListWord Y l)) *
        cableBesideW (W := Wv (wireListWord Y l))
        ((Cfc).realizeMat ((CTY) T.cut) * (R'.carrierPass (strandRecordCar Y N R' X E T.obj))ᴴ) *
        ((1 : Matrix (Wv T.obj) (Wv T.obj) ℂ) ⊗ₖ cellWireMat Y N R' X E (wireListWord Y l) J) =
      (cellWireMat Y N R' X E (wireListWord Y l) J ⊗ₖ (1 : Matrix (Wv T.obj) (Wv T.obj) ℂ)) *
        (strandRG Y N.G N.mixed Cd R' T.obj (wireListWord Y l) (T.pass (wireListWord Y l)) *
          cableBesideW (W := Wv (wireListWord Y l))
          ((Cfc).realizeMat ((CTY) T.cut) * (R'.carrierPass (strandRecordCar Y N R' X E T.obj))ᴴ))) :
    RecordDatum.CableNat (RLaws) (strandCable Y N R' X E hK hO T l) J :=
  RecordDatum.cableNat_of_frame_square (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
    (cwe T.obj) (cwe (wireListWord Y l)) (cellAppendEquiv Y T.obj (wireListWord Y l))
    (cellAppendEquiv Y (wireListWord Y l) T.obj)
    (realNat_overL Y N R' X hO (T.pass_actual (wireListWord Y l)))
    (realNat_overL Y N R' X hO T.cut_actual)
    (wordPassAt_cellWord Y N R' X E (RLaws) T.obj) (R'.carrierPass_unitary _).1
    (strandCable_absorb Y N R' X E hK hO T l) (cellWireMat_apply Y N R' X E (wireListWord Y l) J) hsq

set_option maxHeartbeats 450000 in
/-- **The record cable of a vacuum lift absorbs the realized identity of the word of its strand beside the word.** -/
theorem liftCable_absorb (x : Bool) (l : List Bool) :
    RA ((StrandY x).pass (wireListWord Y l)) (cellStrand_pass_actual Y x (wireListWord Y l))
        (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj) =
      RecordDatum.ocomp (RLaws) (RA ((StrandY x).pass (wireListWord Y l))
        (cellStrand_pass_actual Y x (wireListWord Y l)) (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj))
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _))
        (RecordDatum.oid (RLaws) (cwd (wireListWord Y l)))) :=
  by kernel_exact strandCable_absorb Y N R' X E hK hO (vacStrand Y x) l

/-- **The record cable of a vacuum lift through a word of the wire is natural for a map `J` of the word**
(Section 15) when the realization of the passage of the lift, beside the passage of the regular frame through the
record word of the lift cut by the realization of its projection, is natural for the matrix of `J`: the record cable
is that realization in the coordinates of the juxtaposed base words and absorbs the realized projection, the map
`1 ⊗ J` is `J` tensored on the left through the unitary passage of the record word of the lift
(`cableNat_of_frame_square`). -/
theorem liftCable_cableNat_of_frame (x : Bool) (l : List Bool)
    {J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l))}
    (hsq : cellLiftRG Y N.G N.mixed Cd R' x (wireListWord Y l) * cableBesideW (W := Wv (wireListWord Y l))
        ((Cfc).realizeMat ((CTY) (𝟙 (cellLiftLetter Y x))) * (R'.carrierPass (cellLiftRecordCar Y N R' X E x))ᴴ) *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ cellWireMat Y N R' X E (wireListWord Y l) J) =
      (cellWireMat Y N R' X E (wireListWord Y l) J ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) *
        (cellLiftRG Y N.G N.mixed Cd R' x (wireListWord Y l) * cableBesideW (W := Wv (wireListWord Y l))
          ((Cfc).realizeMat ((CTY) (𝟙 (cellLiftLetter Y x))) *
            (R'.carrierPass (cellLiftRecordCar Y N R' X E x))ᴴ))) :
    RecordDatum.CableNat (RLaws) (liftCable Y N R' X E hK hO x l) J :=
  by kernel_exact strandCable_cableNat_of_frame Y N R' X E hK hO (vacStrand Y x) l (J := J)
      (by kernel_exact hsq)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
