module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCableNat
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePlacement
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellFullPowerRep
public import SymPlGH.Evaluation.Odd.Record.OBimodFrame
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2SingleLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The record cables of the vacuum lifts of the cell natural for the maps realized at the bend datum (Section 15)

Lemma 15.16 (the projection rule for actual `R`-bimodule projections: an `A`-bimodule
projection on `F_A(T)` is a `K'`-bimodule projection of the realisation, extended by zero on its ambient word through
the isometric inclusion, to which clause (d) applies, and the two free presentations carry the identity back to `A`;
full powers being used inside), Lemma 15.17, Lemmas 13.19, 13.25, 13.27 and 13.28.

At the member frame placement of the bend datum of the fused datum with the wire (`bendWireFramePlacement`), for a
list `l` of the letters `W`, `Wᵛ` and a bimodule map `J` of its record word realized there with an idempotent nonzero
multiple `c⁻¹ J`:

* the matrix of `c⁻¹ J` is an idempotent realized by a member and a bimodule map of the regular part, so it has a
  full-power representative `G` that is a member (`wireCoupons_fullPowerRep`), read on the base word of `l`;
* `RNatCell.cellPinSLW`, `RNatCell.cellPinSL_square`: the single-lift cable of a lift through the word (the merged
  copies of the old cable, `cellOldSL`) and its per-lift square with the presentation identity at it (`CellC2SL`);
* `RNatCell.CellPinRule`: **the rule of the single-lift cable of a lift for the compressions of the lifts of those
  representatives** (Lemma 15.16 at `K′`);
* `RNatCell.liftCable_cableNat_bend`: **the record cable of each vacuum lift through the word is natural for `J`**,
  from the rule of the single-lift cable and the presentation identity (`CellC2SL`), through the per-lift square
  (`cellPinSL_square`) carried back to the record (`liftCable_cableNat_of_frame`).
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
  (Np : N.Placement) {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Rb_2 Notation.lawsb_2 Notation.WFPB_2 Notation.cwe_cwd
  Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.CTY

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The single-lift cable of the vacuum lift `x` through the cell word of the new points and a word `V`**
(Section 15): the copies of the old cable at all the position pairs merged back (`cellOldSL`), then `V`
at the cell pair, through the merged passage of the lift through `V`. -/
def cellPinSLW (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :=
  cellLiftCable Y N.G N.mixed Cd Sw x V (cellOldSL Y N Sw x)

include Np in
/-- **The per-lift square of the single-lift cable** (Section 15): with the presentation identity at the single-lift
cable (`CellC2SL`), if the single-lift cable is natural for the compression `J′` of the lift of a full-power
representative `Gm` with restriction `Jp`, the realization of the passage of the lift through `V`, after the passage
of the regular frame through the record word of the lift cut by the realization of its projection, beside `V`, is
natural for `Jp`. -/
theorem cellPinSL_square
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    {c : Matrix (Fine.wordTy (YB) ((CBaseY) V) × Cd.frameCode.H) (Cd.frameCode.H × Fine.wordTy (YB) ((CBaseY) V)) ℂ}
    {Jp : Matrix (Fin k' × Fine.wordTy (YB) ((CBaseY) V)) (Fin k' × Fine.wordTy (YB) ((CBaseY) V)) ℂ}
    {Gm : Matrix (Cd.frameCode.H × Fine.wordTy (YB) ((CBaseY) V)) (Cd.frameCode.H × Fine.wordTy (YB) ((CBaseY) V)) ℂ}
    (hG : FullPowerRep Cd.fullMul c R'.ι Jp Gm) (hC2 : CellC2SL Y N R' X (Eb) Sw eI emb x)
    (hsq : cellPinSLW Y N Sw x V * cellCompressR Y N.G N.mixed Cd emb Sw eI x V Gm =
      cellCompressL Y N.G N.mixed Cd emb Sw eI x V Gm * cellPinSLW Y N Sw x V) :
    cellLiftRG Y N.G N.mixed Cd R' x V * cableBesideW (W := Fine.wordTy (YB) ((CBaseY) V))
        ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat ((CTY) (𝟙 (cellLiftLetter Y x))) *
          (R'.carrierPass (cellLiftRecordCar Y N R' X (Eb) x))ᴴ) *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
          (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ) ⊗ₖ Jp) =
      (Jp ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
          (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)) *
        (cellLiftRG Y N.G N.mixed Cd R' x V * cableBesideW (W := Fine.wordTy (YB) ((CBaseY) V))
          ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat ((CTY) (𝟙 (cellLiftLetter Y x))) *
            (R'.carrierPass (cellLiftRecordCar Y N R' X (Eb) x))ᴴ)) :=
  cellLift_square Y N.G N.mixed Cd emb Sw eI R' hm hemb x V hG (hC2.trans (Matrix.mul_assoc _ _ _)) hsq

include Np in
/-- **The rule of the single-lift cable of the vacuum lift `x` through the word of a list `l` of the letters `W`, `Wᵛ`**
(Lemma 15.16 at `K′`): for every member `G` of the member frame placement of the bend datum that is a
full-power representative of an idempotent `J` of the opening of the record word, the single-lift cable is natural
for the compression of the lift of `G` read on the base word. -/
def CellPinRule (x : Bool) (l : List Bool) : Prop :=
  ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
    {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
    (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
    FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
      Jm G →
    cellPinSLW Y N Sw x (wireListWord Y l) * cellCompressR Y N.G N.mixed Cd emb Sw eI x (wireListWord Y l)
        (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
          ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) =
      cellCompressL Y N.G N.mixed Cd emb Sw eI x (wireListWord Y l)
          (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
            ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) *
        cellPinSLW Y N Sw x (wireListWord Y l)

/-! ### Cut strands -/

/-- **The single-strand cable of a cut strand through the cell word of the new points and a word `V`**
(Section 15): the copies of the old cable at all the position pairs merged back (`strandOldSL`), then `V` at the cell
pair, through the merged passage of the strand through `V`. -/
def strandPinSLW (T : CellCutStrand Y) (V : Detectors.Alpha.AWords (LObjY)) :=
  strandCableW Y N.G N.mixed Cd Sw T.obj V (T.pass V) (strandOldSL Y N Sw T.obj T.copyObj T.copyCoords T.copyPass)

/-- **(C2) at the single-strand cable of a cut strand.** -/
abbrev CutStrandC2SL (T : CellCutStrand Y) : Prop :=
  StrandC2SL Y N R' X (Eb) Sw eI emb T.obj T.cut T.copyObj T.copyCoords T.copyPass

include Np in
/-- **The per-strand square of the single-strand cable** (Section 15): with the presentation identity at the
single-strand cable (`CutStrandC2SL`), if the single-strand cable is natural for the compression `J′` of the lift of a
full-power representative `Gm` with restriction `Jp`, the realization of the passage of the strand through `V`, after
the passage of the regular frame through the record word of the strand cut by the realization of its cut, beside `V`,
is natural for `Jp`. -/
theorem strandPinSL_square
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (T : CellCutStrand Y) (V : Detectors.Alpha.AWords (LObjY))
    {c : Matrix (Fine.wordTy (YB) ((CBaseY) V) × Cd.frameCode.H) (Cd.frameCode.H × Fine.wordTy (YB) ((CBaseY) V)) ℂ}
    {Jp : Matrix (Fin k' × Fine.wordTy (YB) ((CBaseY) V)) (Fin k' × Fine.wordTy (YB) ((CBaseY) V)) ℂ}
    {Gm : Matrix (Cd.frameCode.H × Fine.wordTy (YB) ((CBaseY) V)) (Cd.frameCode.H × Fine.wordTy (YB) ((CBaseY) V)) ℂ}
    (hG : FullPowerRep Cd.fullMul c R'.ι Jp Gm) (hC2 : CutStrandC2SL Y N R' X E Sw eI emb T)
    (hsq : strandPinSLW Y N Sw T V * strandCompressR Y N.G N.mixed Cd emb Sw eI T.obj V Gm =
      strandCompressL Y N.G N.mixed Cd emb Sw eI T.obj V Gm * strandPinSLW Y N Sw T V) :
    strandRG Y N.G N.mixed Cd R' T.obj V (T.pass V) * cableBesideW (W := Fine.wordTy (YB) ((CBaseY) V))
        ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat ((CTY) T.cut) *
          (R'.carrierPass (strandRecordCar Y N R' X (Eb) T.obj))ᴴ) *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) T.obj)) (Fine.wordTy (YB) ((CBaseY) T.obj)) ℂ) ⊗ₖ Jp) =
      (Jp ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) T.obj)) (Fine.wordTy (YB) ((CBaseY) T.obj)) ℂ)) *
        (strandRG Y N.G N.mixed Cd R' T.obj V (T.pass V) * cableBesideW (W := Fine.wordTy (YB) ((CBaseY) V))
          ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat ((CTY) T.cut) *
            (R'.carrierPass (strandRecordCar Y N R' X (Eb) T.obj))ᴴ)) :=
  strand_square Y N.G N.mixed Cd emb Sw eI R' hm hemb (T.pass_actual V) hG (hC2.trans (Matrix.mul_assoc _ _ _)) hsq

include Np in
/-- **The rule of the single-strand cable of a cut strand through the word of a list `l` of the letters `W`, `Wᵛ`**
(Lemma 15.16 at `K′`): for every member `G` of the member frame placement of the bend datum that is a
full-power representative of an idempotent `J` of the opening of the record word, the single-strand cable is natural
for the compression of the lift of `G` read on the base word. -/
def StrandPinRule (T : CellCutStrand Y) (l : List Bool) : Prop :=
  ∀ {Jm : Matrix (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Fin k' × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ}
    {G : Matrix (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l)))
      (Cd.frameCode.H × WordIdx (Rn).letterDim (cwd (wireListWord Y l))) ℂ},
    (WFPB).ShapeMem (.prod .ref (.word (cwd (wireListWord Y l)))) (.prod .ref (.word (cwd (wireListWord Y l)))) G →
    FullPowerRep Cd.fullMul (Cd.framePass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l)))) R'.ι
      Jm G →
    strandPinSLW Y N Sw T (wireListWord Y l) * strandCompressR Y N.G N.mixed Cd emb Sw eI T.obj (wireListWord Y l)
        (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
          ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) =
      strandCompressL Y N.G N.mixed Cd emb Sw eI T.obj (wireListWord Y l)
          (G.submatrix ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)
            ((Equiv.refl _).prodCongr (cwe (wireListWord Y l)).symm)) *
        strandPinSLW Y N Sw T (wireListWord Y l)

include Np in
set_option maxHeartbeats 570000 in
/-- **The record cable of a cut strand through a word of the wire is natural for a bimodule map of the word realized
at the bend datum with an idempotent nonzero multiple** (Section 15): the matrix of the idempotent multiple has a
full-power representative that is a member (`wireCoupons_fullPowerRep`), read on the base word; the rule of the
single-strand cable for it and the presentation identity give the per-strand square (`strandPinSL_square`), carried
back to the record (`strandCable_cableNat_of_frame`); naturality for the multiple is naturality for the map. -/
theorem strandCable_cableNat_bend
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (T : CellCutStrand Y) (hC2 : CutStrandC2SL Y N R' X E Sw eI emb T)
    (hrule : ∀ l, StrandPinRule Y N R' Np xfer roots conj keep X E Sw eI emb T l)
    (l : List Bool) (J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l)))
    (hJ : (WFPB).ORealized R'.ι (lawsb) J) (hb : (Rn).OBimod (RLaws) J) (c : X.L.K) (hc : c ≠ 0)
    (idem : RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J) :
    RecordDatum.CableNat (RLaws) (strandCable Y N R' X (Eb) hK hO T l) J := by
  have hb1 : (Rn).OBimod (RLaws) (c⁻¹ • J) := obimod_smul c⁻¹ hb
  have hJm : (atUnit ((Rn).regAlgebra (RLaws)) (c⁻¹ • J)).map X.L.complexEmbedding =
      X.L.complexEmbedding c⁻¹ • (atUnit ((Rn).regAlgebra (RLaws)) J).map X.L.complexEmbedding := by
    rw [atUnit_smul]
    ext p q
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hreal : (WFPB).Realized R'.ι (.prod .ref (.word (cwd (wireListWord Y l))))
      (.prod .ref (.word (cwd (wireListWord Y l))))
      ((atUnit ((Rn).regAlgebra (RLaws)) (c⁻¹ • J)).map X.L.complexEmbedding) := by
    rw [hJm]
    exact LinePlacement.Realized.smul (WFPB) R'.ι hJ _
  have hidem : (atUnit ((Rn).regAlgebra (RLaws)) (c⁻¹ • J)).map X.L.complexEmbedding *
      (atUnit ((Rn).regAlgebra (RLaws)) (c⁻¹ • J)).map X.L.complexEmbedding =
      (atUnit ((Rn).regAlgebra (RLaws)) (c⁻¹ • J)).map X.L.complexEmbedding := by
    rw [← Matrix.map_mul, ← RecordDatum.atUnit_ocomp, idem]
  have hc' : (wordPassage ((Rn).refPassage (RLaws)) (cwd (wireListWord Y l))).c.map
      X.L.complexEmbedding = R'.carrierPass (X.adjoinWireWordCarrier R' (Eb) false (cwd (wireListWord Y l))) := by
    ext ⟨y, r⟩ ⟨r', z⟩
    exact X.adjoinWire_wordPassage_tie R' (Eb) false (RLaws) _ y r r' z
  have hx := (Np.familyRanges xfer roots C conj keep).wireCoupons_fullPowerRep
    (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb)
    false C (Exists.elim Yp.sLive fun i _ => Fin.pos i) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon
    (fun h => local_adjoint C conj keep h) finite (cwd (wireListWord Y l)) hreal hidem
    (fun a => RecordDatum.OBimod.basisLeftMul_comm (RLaws) (realize_hm N R' X (Eb)) hb1 a)
    (fun a => RecordDatum.OBimod.basisRightAct_comm (RLaws) (realize_hm N R' X (Eb)) hb1 hc' a)
  obtain ⟨G, hG⟩ := hx
  have hsqM := strandPinSL_square Y N R' Np X E Sw eI emb hm hemb T (wireListWord Y l)
    (hG.2.reindexCarrier (cwe (wireListWord Y l)).symm) hC2 (hrule l hG.1 hG.2)
  have h1 := strandCable_cableNat_of_frame Y N R' X (Eb) hK hO T l (J := c⁻¹ • J) hsqM
  exact RecordDatum.cableNat_of_smul (RLaws) (inv_ne_zero hc) h1

include Np in
set_option maxHeartbeats 570000 in
/-- **The record cable of a vacuum lift through a word of the wire is natural for a bimodule map of the word realized
at the bend datum with an idempotent nonzero multiple** (Section 15): the matrix of the idempotent multiple has a
full-power representative that is a member (`wireCoupons_fullPowerRep`), read on the base word; the rule of the
single-lift cable for it and the presentation identity give the per-lift square (`cellPinSL_square`), carried back to
the record (`liftCable_cableNat_of_frame`); naturality for the multiple is naturality for the map. -/
theorem liftCable_cableNat_bend
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (hC2 : ∀ x, CellC2SL Y N R' X (Eb) Sw eI emb x)
    (hrule : ∀ x l, CellPinRule Y N R' Np xfer roots conj keep X E Sw eI emb x l)
    (x : Bool) (l : List Bool) (J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l)))
    (hJ : (WFPB).ORealized R'.ι (lawsb) J) (hb : (Rn).OBimod (RLaws) J) (c : X.L.K) (hc : c ≠ 0)
    (idem : RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J) :
    RecordDatum.CableNat (RLaws) (liftCable Y N R' X (Eb) hK hO x l) J :=
  by kernel_exact strandCable_cableNat_bend Y N R' Np xfer roots conj keep X E hK hO Sw eI emb hm hemb (vacStrand Y x)
      (by kernel_exact hC2 x) (fun l => by kernel_exact (@hrule x l)) l J hJ hb c hc idem

include Np in
/-- **The rule for the record cables of the two vacuum lifts at the bend datum** (Section 15), in the form of the
lift hypothesis of `cellWireCell_projRule_of_lifts`. -/
theorem liftCables_cableNat_bend
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (hC2 : ∀ x, CellC2SL Y N R' X (Eb) Sw eI emb x)
    (hrule : ∀ x l, CellPinRule Y N R' Np xfer roots conj keep X E Sw eI emb x l) :
    ∀ (x : Bool) (l : List Bool) (J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l))),
      (WFPB).ORealized R'.ι (lawsb) J → (Rn).OBimod (RLaws) J → ∀ c : X.L.K, c ≠ 0 →
        RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
          RecordDatum.CableNat (RLaws) (liftCable Y N R' X (Eb) hK hO x l) J :=
  fun x l J hJ hb c hc idem =>
    liftCable_cableNat_bend Y N R' Np xfer roots conj keep X E hK hO Sw eI emb hm hemb hC2 hrule x l J hJ hb c hc
      idem

end RNatCell

end SymPlGH.Evaluation.Odd.Record
