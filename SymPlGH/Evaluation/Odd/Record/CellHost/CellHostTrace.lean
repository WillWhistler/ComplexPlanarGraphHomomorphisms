module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutTraceRealize
public import SymPlGH.Evaluation.Odd.Fine.TraceLawOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The trace law of the realized host of a code at the cell (Section 15)

Lemma 15.17 (the contractions are ordinary positive traces; in the proof, the transport of an actual map is
the compression of a member opened by the slots before the last two, reading at the last two slots as the reading at
the cell; the counit of a vacuum is its standard trace).

For a code on a word over the alphabet of the cell, the realized product and unit satisfy the trace law of the host
(`RecordDatum.HostTraceLaw`) as soon as the scaled readings at the cell of the unscaled product and unit satisfy the
trace law at the last two slots (`cellHost_traceLaw`): the trace law passes from the readings to the members opened by
the slots before them (`Fine.TraceLawAt.pairOpened`), to their compressions, the transports
(`Fine.TraceLawAt.compress`), and to the realizations along the chain (`hostTraceLaw_recordWordRealizeAtL`).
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
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.CRY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- The coordinates of the juxtaposed record words of the host as those of the opening of the base word of `U ⊗ U`. -/
abbrev cellHostPairEquiv (U : Detectors.Alpha.AWords (LObjY)) :=
  (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
    ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm

set_option maxHeartbeats 2700000 in
/-- **The trace law of the realized host of a code** (Section 15): the realized product and unit of the code satisfy
the trace law of the host when the scaled readings at the cell of the unscaled product and unit satisfy it at the last
two slots, along the coordinates of the record word of the host. -/
theorem cellHost_traceLaw
    (hpair : Fine.TraceLawAt (K.a • (CRY) mu) (K.b • (CRY) u)
      (cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY))) ())
      (fun y => cellWordEquiv Y N R' X E U y)
      (fun x' y => cellHostPairEquiv Y N R' X E U ((appendEquiv (Rn).letterDim (cellHostWord Y N R' X E U)
        (cellHostWord Y N R' X E U)).symm ((cellWordEquiv Y N R' X E U).symm x', y)))) :
    RecordDatum.HostTraceLaw (RLaws) (cellHostMul Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K) := by
  obtain ⟨Mm, -, -, hpm, -, em⟩ := exists_cellTransport_whole Y (CellWordCode.hmu K)
  obtain ⟨Mu, -, -, hpu, -, eu⟩ := exists_cellTransport_whole Y (CellWordCode.hu K)
  have hold := (Fine.TraceLawAt.pairOpened (hpm.smul K.a) (hpu.smul K.b) hpair).compress Y.O.res.ι
  have hab : ∀ (c : ℂ) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      (M : Matrix (S.outer.Tup Y.O.sort × Yb) (S.outer.Tup Y.O.sort × Ya) ℂ),
      (Y.O.res.ι)ᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (c • M) * (Y.O.res.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
        c • ((Y.O.res.ι)ᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * M * (Y.O.res.ι ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
    intro c Ya Yb _ _ _ _ M
    rw [Matrix.mul_smul, Matrix.smul_mul]
  refine RecordDatum.hostTraceLaw_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (cellWordEquiv Y N R' X E U) (cellHostPairEquiv Y N R' X E U)
    (cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY)))) (realNat_overL Y N R' X hO (CellWordCode.hmu K))
    (realNat_overL Y N R' X hO (CellWordCode.hu K)) (realNat_leftLin Y (CellWordCode.hu K)) (X.ι K.a_field.choose)
    (X.ι K.b_field.choose) ?_
  intro x i j
  have h := hold (cellWordEquiv Y N R' X E U x) i j
  rw [hab, hab] at h
  simp only [Matrix.smul_apply, smul_eq_mul, Equiv.symm_apply_apply] at h
  rw [cellHost_a_emb Y N R' X K, (X.hι _).trans K.b_field.choose_spec.2, em, eu]
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
