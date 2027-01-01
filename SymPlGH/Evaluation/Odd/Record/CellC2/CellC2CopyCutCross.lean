module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStepCross
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutTailLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The cell-level cut at every list of codes from the merged code passages and the comparison at independent
positions (Section 15)

See Section 15.

* `RNatCell.CrossInputs`: at every first code and every first pair, the transported strand passage of the code word
  (`hGk`) and the comparison `G A D = K A D` of the host cable with it at independent positions, `D` the transported
  identity of the lift moved past the word of the code;
* `RNatCell.cutCell_all_of_cross`: **the cell-level cut at every list of codes and every list of pairs** (`HL`) from
  the merged relative passages `M = G J`, the merged codes `A J = J` and the comparison inputs: the step is
  `copyCut_step_of_cross`, the support of the merged later vector is `copyCut_tail_lift_fix` from the star form at
  the later codes, and the induction is `cutCell_all_of_steps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY
  Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.XC Notation.WT_WR_etc Notation.ZR_ZT Notation.UT_VR
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWY Notation.EActZ
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY

section Hcode

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX_2 Notation.VTT_VRR_etc_2 Notation.WOf_VOf_etc Notation.TAILY Notation.PP Notation.SPW_LRP
  Notation.PIW Notation.EF_2 Notation.GK

open scoped Notation.CNS_AMRG_etc Notation.SIG Notation.E0T Notation.RHOD_TDW

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XA XA ℂ)

set_option hygiene false in
local notation "SIGA" => (fun r : Fin Y.O.k × (WT × (XA × WR)) => ((r.1, (r.2.2.1, (r.2.1, r.2.2.2))) :
  Fin Y.O.k × (XA × WTT)))

set_option hygiene false in
local notation "GKA" => ((((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
    (copyAppendEquiv Y) (p UT)) FYw[VR]).submatrix
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
    (strandConsSplitM Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
    (strandConsSplitL Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ)

set_option hygiene false in
local notation "RHODA" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cs 0) (Sw t)).symm.prodCongr
  eZ.symm)

set_option hygiene false in
local notation "TDA" => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι)
  ((FCTY) e')).submatrix (RHODA) (RHODA)

set_option hygiene false in
local notation "E0A" => ((ofEquiv (eI t) * emb t) ⊗ₖ ONEA)

set_option hygiene false in
local notation "KOfA[" us ", " ds "]" => (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N us ds)))).submatrix
  (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))
  (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))

/-- **The comparison inputs at independent positions** (Section 15), at a strand `A` with carried word `Z`: at every
first code `t`, every list of later codes and every list of pairs `cs`, a matrix `Lt` carrying the transported
passage `p` through the cell word of `t` at `cs 0` (`hGk`), with `G Ad D = Lt Ad D` for the host cable `G` and the
code projection `Ad` at `cs 0`, `D` the transported cut `e'` of the carried word moved past the word of `t`. -/
structure StrandCrossInputs {A : Detectors.Alpha.AWords (LObjY)} (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (e' : Z ⟶ Z)
    (Q : ∀ t, Matrix (XA × I t) (I t × XA) ℂ)
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (XA × WT)) (Fin Y.O.k × (WT × XA)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XA)) (Fin Y.O.k × (WT × XA)) ℂ) :
    Prop where
  intro ::
  h : ∀ (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O),
    ∃ Lt : Matrix (Fin Y.O.k × (XA × WT)) (Fin Y.O.k × (WT × XA)) ℂ,
      (∀ (a : Fin Y.O.k) (w : WT) (xx : XA) (wr : WR) (a' : Fin Y.O.k) (w' : WT) (xx' : XA) (wr' : WR),
        (GKA).submatrix SIGA id (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
          Lt (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0) ∧
      Gd t (cs 0) * Ad t (cs 0) * TDA = Lt * Ad t (cs 0) * TDA

/-- **The comparison inputs at independent positions** (Section 15): at every first code `t`, every list
of later codes and every list of pairs `cs`, a matrix `Lt` carrying the transported strand passage through the cell
word of `t` at `cs 0` (`hGk`), with `G A D = Lt A D` for the host cable `G` and the code projection `A` at `cs 0`, `D`
the transported identity of the lift moved past the word of `t`. -/
structure CrossInputs (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O →
      Matrix (Fin Y.O.k × (XC × WT)) (Fin Y.O.k × (WT × XC)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XC)) (Fin Y.O.k × (WT × XC)) ℂ) :
    Prop where
  intro ::
  h : ∀ (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O),
    ∃ Lt : Matrix (Fin Y.O.k × (XC × WT)) (Fin Y.O.k × (WT × XC)) ℂ,
      (∀ (a : Fin Y.O.k) (w : WT) (xx : XC) (wr : WR) (a' : Fin Y.O.k) (w' : WT) (xx' : XC) (wr' : WR),
        (GK).submatrix SIG id (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
          Lt (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0) ∧
      Gd t (cs 0) * Ad t (cs 0) * TDW = Lt * Ad t (cs 0) * TDW

set_option maxHeartbeats 1600000 in
/-- **The cell-level cut at every list of codes and every list of pairs from the merged code passages and the
comparison at independent positions** (Section 15), at a strand `A` with cut `e`, carried word `Z`, passages `p`,
adjoint passages `κ` and carried cut `e'`. -/
theorem strandCutCell_all_of_cross (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ha : e.hom ∈ (EActZ).actual) (hd : (AWY).adjoint e = e)
    (he : e ≫ e = e) (hdag : ((CTY) e)ᴴ = (CTY) e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z) (copyCut_idem : e' ≫ e' = e')
    (copyCut_reads : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (copyCut_absorbs : ∀ U, (e' ▷ U) ≫ p U = p U)
    (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (copyPass_unit : p (𝟙_ _) = (ρ_ Z).hom ≫ e' ≫ (λ_ Z).inv)
    (htens : CopyPassesTensor Y (Z := Z) p)
    (Q : ∀ t, Matrix (XA × I t) (I t × XA) ℂ)
    (Gt : ∀ t, Matrix (XA × (N.G.code t).H) ((N.G.code t).H × XA) ℂ)
    (hT : ∀ t, MatrixPassNatural (Gt t) (Q t) (emb t))
    (hG : ∀ t s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) A)).pass s) (Gt t))
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (XA × WT)) (Fin Y.O.k × (WT × XA)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XA)) (Fin Y.O.k × (WT × XA)) ℂ)
    (hM : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (XA × WT) (XA × WT) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (strandCodeRelPass Y N Sw eI (A := A) Q t * E0A)).submatrix
            (fun r : (Fin Y.O.k × PP) × (XA × WT) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
        Gd t d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WT × XA) (WT × XA) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0A)).submatrix
            (fun c : (Fin Y.O.k × PP) × (WT × XA) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id))
    (hA : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
      Ad t d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WT × XA) (WT × XA) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0A)).submatrix
            (fun c : (Fin Y.O.k × PP) × (WT × XA) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
        ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WT × XA) (WT × XA) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0A)).submatrix
            (fun c : (Fin Y.O.k × PP) × (WT × XA) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id)
    (hX : StrandCrossInputs Y N Sw Z eZ p e' Q Gd Ad)
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        strandListPresentedPass Y N Sw eI A Q ts *
        (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOfA[ts, cs] *
        (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA)) := by
  have hXh := @StrandCrossInputs.h _ _ _ _ _ _ _ _ _ _ _ _ Y N Sw I A Z eZ p e' Q Gd Ad hX
  have key := strandCutCell_all_of_steps Y N Sw eI emb e he hdag Z eZ p κ e' copyCut_reads copyAdj_transport
    copyPass_unit htens Q (fun t ts cs ih => by
      obtain ⟨Lt, hGk, hX'⟩ := hXh t ts cs
      have hD := strandCopyCut_tail_lift_fix Y N Sw eI emb e hd Z eZ p κ e' copyCut_idem copyCut_reads
        copyCut_absorbs copyAdj_transport Q t ts cs (by kernel_exact ih)
      kernel_exact strandCopyCut_step_of_cross Y N Sw eI emb hemb hΛ e ha Z eZ p Q t ts cs (Gt t) (hT t) (hG t) Lt
        (Gd t (cs 0)) (Ad t (cs 0)) (TDA) hGk (hM t (cs 0)) (hA t (cs 0)) hX' hD) ts cs
  kernel_exact key

set_option maxHeartbeats 1600000 in
/-- **The cell-level cut at every list of codes and every list of pairs from the merged code passages and the
comparison at independent positions** (Section 15). -/
theorem cutCell_all_of_cross (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (Gt : ∀ t, Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × (N.G.code t).H)
      ((N.G.code t).H × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)
    (hT : ∀ t, MatrixPassNatural (Gt t) (Q t) (emb t))
    (hG : ∀ t s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))).pass s) (Gt t))
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O →
      Matrix (Fin Y.O.k × (XC × WT)) (Fin Y.O.k × (WT × XC)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XC)) (Fin Y.O.k × (WT × XC)) ℂ)
    (hM : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (XC × WT) (XC × WT) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (codeRelPass Y N Sw eI x Q t * E0T)).submatrix
            (fun r : (Fin Y.O.k × PP) × (XC × WT) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
        Gd t d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WT × XC) (WT × XC) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0T)).submatrix
            (fun c : (Fin Y.O.k × PP) × (WT × XC) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id))
    (hA : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
      Ad t d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WT × XC) (WT × XC) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0T)).submatrix
            (fun c : (Fin Y.O.k × PP) × (WT × XC) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
        ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WT × XC) (WT × XC) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0T)).submatrix
            (fun c : (Fin Y.O.k × PP) × (WT × XC) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id)
    (hX : CrossInputs Y N Sw x Q Gd Ad)
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        listPresentedPass Y N Sw eI x Q ts * (VOf[ts]) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOf[ts, cs] *
        (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX)) := by
  refine cutCell_all_of_steps Y N Sw eI emb x Q (fun t ts cs ih => ?_) ts cs
  obtain ⟨Lt, hGk, hX'⟩ := hX.h t ts cs
  have hD := copyCut_tail_lift_fix Y N Sw eI emb x Q t ts cs ih
  exact copyCut_step_of_cross Y N Sw eI emb hemb hΛ x Q t ts cs (Gt t) (hT t) (hG t) Lt (Gd t (cs 0))
    (Ad t (cs 0)) (TDW) hGk (hM t (cs 0)) (hA t (cs 0)) hX' hD

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
