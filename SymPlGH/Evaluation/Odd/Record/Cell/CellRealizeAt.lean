module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realization at the record of the cell in given coordinates (Section 15)

See Section 15.

The realization of an actual map over the alphabet of the cell may be taken in any coordinates of record words for the
openings of the base words of its source and target (`realNatAt`); `realNat` is the one in the coordinates of the record
words of the two words. In these coordinates the realization is a functor (`ocomp_realNatAt`), reindexing the
transport is changing the coordinates (`RecordDatum.recordWordRealizeAtL_reix`), and the opened tensor product of two
realizations is the realization of the tensor product in the coordinates of the juxtaposed record words
(`otensor_realNat_eq_realNatAt`). The host maps of the cell (its product, unit and passages, maps out of and into tensor
products of words) are realized in these coordinates, and their laws follow from the laws over the alphabet.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z Y' Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Y'] [DecidableEq Y']
  [Fintype Z'] [DecidableEq Z'] {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)

/-- **Reindexing the realized map is changing the coordinates of the record words.** -/
theorem recordWordRealizeAtL_reix (eu : WordIdx Rr.letterDim u ≃ Y') (ev : WordIdx Rr.letterDim v ≃ Z')
    (eu' : Y' ≃ Y) (ev' : Z' ≃ Z) {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f)
    (hf' : MatOverL L (reix eu' ev' f)) :
    recordWordRealizeAtL laws C hm eu ev hK hu hf' =
      recordWordRealizeAtL laws C hm (eu.trans eu') (ev.trans ev') hK hu hf := by
  have hX : (atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm eu ev hK hu hf')).map L.complexEmbedding =
      recordWordRealizeMatAt C (eu.trans eu') (ev.trans ev') f := by
    rw [atUnit_recordWordRealizeAtL]
    ext p q
    rw [recordWordRealizeMatAt_apply, recordWordRealizeMatAt_apply]
    exact congrFun (congrFun (indMat_reix m' R.unitCol C.K eu' ev' f) _) _
  rw [recordWordRealizeAtL_eq laws C hm _ _ hK hu hf _ hX]
  exact Rr.eq_leftExtend_atUnit laws (Rr.leftLinear_leftExtend laws _)

end RecordDatum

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY

/-- **The realization at the record of an actual map over the alphabet of the cell in given coordinates** of record
words for the openings of the base words of its source and target. -/
def realNatAt {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) : (Rn).OMap x y :=
  RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK (oldUnitCol_overL Y N R' X hO)
    (realNat_overL Y N R' X hO hg)

/-- `realNat` is the realization in the coordinates of the record words of the two words. -/
theorem realNat_eq_realNatAt {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual) :
    realNat Y N R' X E hK hO g hg =
      realNatAt Y N R' X E hK hO g hg (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E W) :=
  rfl

/-- **The realization in given coordinates is a functor.** -/
theorem ocomp_realNatAt {U U' W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U'} {h : U' ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) {x y z : List (Fin (Rn).letters)}
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) U'))
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO h hh ey ez) (realNatAt Y N R' X E hK hO g hg ex ey) =
      realNatAt Y N R' X E hK hO (g ≫ h) ((EActY).comp_mem hg hh) ex ez := by
  have e := cellTransport_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw g h
  unfold realNatAt
  refine (RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey ez hK
    (oldUnitCol_overL Y N R' X hO) (realNat_leftLin Y hg) (realNat_leftLin Y hh) (realNat_overL Y N R' X hO hg)
    (realNat_overL Y N R' X hO hh)
    (by rw [← e]; exact realNat_overL Y N R' X hO ((EActY).comp_mem hg hh))).trans ?_
  congr 1
  exact e.symm

/-- A tensor product of actual maps over the alphabet of the cell is actual. -/
theorem actual_tensorHom_cell {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) : (g ⊗ₘ h).hom ∈ (EActY).actual :=
  actual_tensorHom_mem (EActY) hg hh

/-- **The opened tensor product of two realizations is the realization of the tensor product** in the coordinates of
the juxtaposed record words, read on the base word of the tensor product through the comparison of the coordinates. -/
theorem otensor_realNat_eq_realNatAt {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO g hg) (realNat Y N R' X E hK hO h hh) =
      realNatAt Y N R' X E hK hO (g ⊗ₘ h) (actual_tensorHom_cell Y hg hh)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U')).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E W) (cellWordEquiv Y N R' X E W')).trans
          ((WAY) ((AlphY).rword W) ((AlphY).rword W')).symm) :=
  (otensor_realNat Y N R' X E hK hO hg hh).trans
    (RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO) _ _
      _ _ (realNat_overL Y N R' X hO (actual_tensorHom_cell Y hg hh)) _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
