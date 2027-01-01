module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreStab
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copies of the centre over the orbit of the cell (Section 15)

Lemma 15.17 (the position pairs `c` of the transported maps), Lemma 13.27 (the
slot arrows move the copies and their supports).

* `RecordDatum.rmulO_injective`: a right multiplication of the empty word determines its element;
* `slotAction_centreSuppRaw`, `slotAction_centreSupp`: the stabiliser of the cell moves the supports of the copies
  with their slots, from the covariance of the copies and the invariance of the realized unit;
* `cellOrbit`, `centreLabels`: the positions of the pairs of slots of the two outer sorts, based at the cell, and the
  labels of the slots of the sort of the centre;
* `centreCopies_at`, `otwist_centreCut`, `slotAction_centreSupp_at`: given the laws of the copies at the cell, the
  laws at every position, and the slot twists moving the copy cuts and the supports with the positions and labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A right multiplication of the empty word determines its element.** -/
theorem rmulO_injective {a b : R.Reg → L.K} (h : rmulO laws a = rmulO laws b) : a = b := by
  have e := congrArg (atUnit (R.regAlgebra laws)) h
  rw [atUnit_rmulO, atUnit_rmulO] at e
  have e2 : R.rightMul a = R.rightMul b := by
    ext i j
    have := congrFun (congrFun e (i, ())) (j, ())
    simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one] using this
  have e3 := congrArg (· *ᵥ R.unit) e2
  simpa only [SymPlGH.Evaluation.Odd.Record.RightLinVec.rightMul_mulVec_eq_prod, R.prod_unit_left' laws] using e3

end RecordDatum

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY

set_option maxHeartbeats 600000 in
/-- **The stabiliser of the cell moves the supports of the copies before normalization with their slots.** -/
theorem slotAction_centreSuppRaw (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (k : (Rn).Perms)
    (hkL : k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL)
    (hkR : k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR) :
    (Rn).slotAction k *ᵥ centreSuppRaw E hK hO hF root i (centreNormCol_overL Y N R' K zs hZ X hO hF) =
      centreSuppRaw E hK hO hF root (k (Sum.inr zs) i) (centreNormCol_overL Y N R' K zs hZ X hO hF) := by
  apply RecordDatum.rmulO_injective (laws := RLaws)
  rw [← RecordDatum.otwist_rmulO, ← centreCopy_norm Y N R' K zs hZ X E hK hO hF root i]
  refine Eq.trans ?_ (centreCopy_norm Y N R' K zs hZ X E hK hO hF root (k (Sum.inr zs) i))
  have hl := RecordDatum.leftLinear_oadj (RLaws) (X.ι K.b_field.choose • realNat Y N R' X E hK hO u K.hu)
  have key := RecordDatum.otwist_ocomp (RLaws) k hl (centreCopy E hK hO hF root i)
  rw [RecordDatum.otwist_oadj, RecordDatum.otwist_smul, otwist_realNat_stab Y N R' X E hK hO u K.hu k hkL hkR,
    otwist_centreCopy Y N R' K zs hZ X E hK hO hF root i k hkL hkR] at key
  exact key

/-- **The stabiliser of the cell moves the supports of the copies with their slots** (`hstabs`). -/
theorem slotAction_centreSupp (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (b : ℕ) (k : (Rn).Perms)
    (hkL : k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL)
    (hkR : k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR) :
    (Rn).slotAction k *ᵥ centreSupp E hK hO hF root i b = centreSupp E hK hO hF root (k (Sum.inr zs) i) b := by
  unfold centreSupp
  rw [Matrix.mulVec_smul, slotAction_centreSuppRaw Y N R' K zs hZ X E hK hO hF root i k hkL hkR]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
