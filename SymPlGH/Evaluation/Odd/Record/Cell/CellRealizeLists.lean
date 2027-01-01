module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realization of matrices on lists of the letters of the cell: tensor products (Lemmas 15.17 and 13.25)

Lemmas 15.17 and 13.25 (the tensor rule).

For matrices `f`, `g` commuting with the left multiplications of the old reference, the opened tensor product of their
realizations on the record words of lists of the letters of the cell is the realization of the right tensor product
of `f` with an identity after the left tensor product of `g` through the compressed passage of the base word of the
source of `f` (`otensor_realMat`); the opened identity of a list beside a realized matrix in any coordinates is the
realization of its left tensor product (`oid_otensor_realizeAtL`).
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

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.RngY Notation.BWY Notation.YB Notation.PcY Notation.ExtCY_2 Notation.WAY Notation.crWord


section Realize

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.Cfc Notation.LObjY Notation.AlphY Notation.EActY
  Notation.CTY

include E hK hO in
/-- **The opened tensor product of two realized matrices** is the realization of the right tensor product of the first
with an identity after the left tensor product of the second through the compressed passage of the source of the
first, in the coordinates of the juxtaposed record words. -/
theorem otensor_realMat {l l' m m' : List Bool}
    {f : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    {g : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y m')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y m)) ℂ}
    (hfl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) f) (hgl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) g)
    (hf : MatOverL X.L f) (hg : MatOverL X.L g) :
    RecordDatum.otensor (RLaws) (realMat Y N R' X E hK hO f hf) (realMat Y N R' X E hK hO g hg) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        (RecordDatum.appendIdx (wireEquiv Y N R' X E l) (wireEquiv Y N R' X E m))
        (RecordDatum.appendIdx (wireEquiv Y N R' X E l') (wireEquiv Y N R' X E m')) hK
        (oldUnitCol_overL Y N R' X hO) ((RecordDatum.openWhiskerRight_overL hf).mul
          (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK l) hg)) := by
  have hfg := hf
  have hfh := hg
  have hlh := hgl
  have hcT := compPass_wireBase_overL Y N R' X E hK (l)
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y (l)))
  have hcu' := FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R'
    ((X.adjoinWireWordCarrier R' E false ((l).map (cw))).ofEquiv
      (wireEquiv Y N R' X E (l)).symm)
  have hG := leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2 (Y.O.res.compPass_mul' _) hlh
  have hN := leftLin_openWhiskerLeft (Cfc).laws hcu'.1 hcu'.2
    (fun y' v x y'' y => FrobCodeFamily.Coords.FrameResolution.carrierPass_mul R' _ y' v x y y'')
    ((Cfc).leftLin_realizeMat g)
  have hG' := RecordDatum.openWhiskerLeft_overL X.conj X.hconj hcT hfh
  have hR := RecordDatum.otensor_oid_recordWordRealizeAtL (RLaws) (Cfc) (wireEquiv Y N R' X E l)
    (wireEquiv Y N R' X E l') (wireEquiv Y N R' X E m') (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) hfg
  have hL := RecordDatum.oid_otensor_recordWordRealizeAtL (RLaws) (Cfc) (wireEquiv Y N R' X E m)
    (wireEquiv Y N R' X E m') (wireEquiv Y N R' X E l) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (wordPassAt_wireWord Y N R' X E (RLaws) (l))
    (chainK_pass_wireWord Y N R' X E (l)) hcu.2 hcu'.1 hlh hG hN hfh hG'
  have hsplit : RecordDatum.otensor (RLaws) (realMat Y N R' X E hK hO f hf) (realMat Y N R' X E hK hO g hg) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (realMat Y N R' X E hK hO f hf)
          (RecordDatum.oid (RLaws) (m'.map (cw))))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (l.map (cw)))
          (realMat Y N R' X E hK hO g hg)) := by
    rw [RecordDatum.otensor_ocomp (RLaws) _ _ _ _ (RecordDatum.obimod_oid (RLaws) _).2.2
      (RecordDatum.obimod_oid (RLaws) _).2.1, RecordDatum.ocomp_oid_right,
      RecordDatum.ocomp_oid_left (RLaws) (realMat Y N R' X E hK hO g hg)
        (RecordDatum.leftLinear_leftExtend (RLaws) _)]
  rw [hsplit]
  unfold realMat
  rw [hR, hL]
  refine (RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
    (RecordDatum.appendIdx (wireEquiv Y N R' X E l) (wireEquiv Y N R' X E m))
    (RecordDatum.appendIdx (wireEquiv Y N R' X E l) (wireEquiv Y N R' X E m'))
    (RecordDatum.appendIdx (wireEquiv Y N R' X E l') (wireEquiv Y N R' X E m')) hK
    (oldUnitCol_overL Y N R' X hO) hG (leftLin_openWhiskerRight hfl) hG'
    (RecordDatum.openWhiskerRight_overL hfg)
    ((RecordDatum.openWhiskerRight_overL hf).mul
      (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK l) hg))).trans ?_
  rfl



include E hK hO in
/-- **The opened identity of the record word of a list beside a realized matrix** is the realization of the left
tensor product of the matrix through the compressed passage of the base word of the list, in the coordinates of the
juxtaposed record words. -/
theorem oid_otensor_realizeAtL (l : List Bool) {Ty Tz : Type} [Fintype Ty] [DecidableEq Ty] [Fintype Tz]
    [DecidableEq Tz] {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Ty)
    (ey : WordIdx (Rn).letterDim y ≃ Tz) {g : Matrix (Fin Y.O.k × Tz) (Fin Y.O.k × Ty) ℂ}
    (hgl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) g) (hg : MatOverL X.L g) :
    RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (l.map (cw)))
        (RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK (oldUnitCol_overL Y N R' X hO)
          hg) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        (RecordDatum.appendIdx (wireEquiv Y N R' X E l)
        ex) (RecordDatum.appendIdx (wireEquiv Y N R' X E l) ey) hK (oldUnitCol_overL Y N R' X hO)
        (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK l) hg) := by
  have hcT := compPass_wireBase_overL Y N R' X E hK l
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y l))
  have hcu' := FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R'
    ((X.adjoinWireWordCarrier R' E false (l.map (cw))).ofEquiv (wireEquiv Y N R' X E l).symm)
  have hG := leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2 (Y.O.res.compPass_mul' _) hgl
  have hN := leftLin_openWhiskerLeft (Cfc).laws hcu'.1 hcu'.2
    (fun y' v x y'' y => FrobCodeFamily.Coords.FrameResolution.carrierPass_mul R' _ y' v x y y'')
    ((Cfc).leftLin_realizeMat g)
  exact RecordDatum.oid_otensor_recordWordRealizeAtL (RLaws) (Cfc) ex ey (wireEquiv Y N R' X E l)
    (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO) (wordPassAt_wireWord Y N R' X E (RLaws) l)
    (chainK_pass_wireWord Y N R' X E l) hcu.2 hcu'.1 hgl hG hN hg _

end Realize

end RNatCell

end SymPlGH.Evaluation.Odd.Record
