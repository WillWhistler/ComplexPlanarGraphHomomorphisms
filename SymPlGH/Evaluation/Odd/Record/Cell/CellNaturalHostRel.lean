module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport from the cut intertwinings of the codes (Lemmas 15.16 and 15.17)

Lemmas 13.19, 15.16 and 15.17.

The naturality of the realized transport of an actual map at the new codes (`cellNatural_of_cutSquare`) uses the
realization of every code only through the intertwining of the cut opened cables of the passive words with the reading
of the map at the pair (`CutInter`). This intertwining is stated here for a cut by any range: from the square of a
realization with the cut crossing (`cutInter_of_square`, cut by the range of the realized code), and from a cut by a
range `Zm` under it that the passage of the points of the pair keeps (`CutInter.sub`). So a family whose codes are
sub-codes of realized codes on the same words, with the same passages at the letters, has the naturality as soon as
every code has the intertwining at its own range (`cellNatural_of_cutInter`).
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

/-! ### The cut intertwining -/

section Inter

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The cut intertwining at a range** of the half-passages `pA` of an opened word `w` through the letters: the
passage of the points of the pair back across the opened word followed by the cable of the opened word through the
letters of the list `l'`, cut by `Zm`, intertwines `Rh` with the one of the list `l`. -/
def CutInter {w : List (Fin (Charged.dLetters period))}
    (pA : Fin (Charged.dLetters period) → Matrix (Fin q × openedIdx S w) (openedIdx S w × Fin q) ℂ)
    (Zm : Matrix (openedIdx S w) (openedIdx S w) ℂ) (l l' : List Bool)
    (Rh : Matrix (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l'))
      (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ) : Prop :=
  successiveCarrierPassage (pairPassage (oldCarrier S w))ᴴ
      (listCable pA (wireKept period l') *
        (Zm ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
          (wireKept period l')) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l')) ℂ))) *
      ((1 : Matrix (openedIdx S w) (openedIdx S w) ℂ) ⊗ₖ Rh) =
    (Rh ⊗ₖ (1 : Matrix (openedIdx S w) (openedIdx S w) ℂ)) *
      successiveCarrierPassage (pairPassage (oldCarrier S w))ᴴ
        (listCable pA (wireKept period l) *
          (Zm ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
            (wireKept period l)) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ)))

/-- **The cut intertwining at the range of a realized code** from the square of its realization with the cut crossing
at two slot pairs. -/
theorem cutInter_of_square {R : OnePairRead S} (Kp : KPairRead R) {Os : OpenedCode S} (Xs : RealizedCode R Os)
    (l l' : List Bool) {h : R.wire l ⟶ R.wire l'} (hh : R.act h)
    (hold : CodeFamily.Carrier.Hom (oldCarrier S (wireKept period l)) (oldCarrier S (wireKept period l'))
      ((R.read h).submatrix (Prod.map id (wireWordCoords R l' rfl).symm) (Prod.map id (wireWordCoords R l rfl).symm)))
    (sq : Kp.beside (R.wire Xs.l) h ≫ Kp.place (Xs.cutCab (WireTree.ofList l')) =
      Kp.place (Xs.cutCab (WireTree.ofList l)) ≫ Kp.beside' (R.wire Xs.l) h)
    (Rh : Matrix (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l'))
      (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ)
    (hRh : (R.read h).submatrix (Prod.map id (wireWordCoords R l' rfl).symm)
      (Prod.map id (wireWordCoords R l rfl).symm) = Rh) :
    CutInter Os.letterPassA (Os.emb * Os.embᴴ) l l' Rh :=
  listPassive_intertwines Kp Xs l l' hh hold sq Rh hRh

/-- **The cut intertwining passes to a range under the cut** that the passage of the points of the pair keeps. -/
theorem CutInter.sub {w : List (Fin (Charged.dLetters period))}
    {pA : Fin (Charged.dLetters period) → Matrix (Fin q × openedIdx S w) (openedIdx S w × Fin q) ℂ}
    {Ze Zm : Matrix (openedIdx S w) (openedIdx S w) ℂ}
    {l l' : List Bool}
    {Rh : Matrix (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l'))
      (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ}
    (hI : CutInter pA Ze l l' Rh) (hZ : Ze * Zm = Zm)
    (hkeep : MatrixPassNatural (pairPassage (oldCarrier S w))ᴴ (pairPassage (oldCarrier S w))ᴴ Zm) :
    CutInter pA Zm l l' Rh := by
  unfold CutInter at hI ⊢
  have e : ∀ {W : Type} [Fintype W] [DecidableEq W] (B : Matrix (W × openedIdx S w) (openedIdx S w × W) ℂ),
      successiveCarrierPassage (pairPassage (oldCarrier S w))ᴴ (B * (Zm ⊗ₖ (1 : Matrix W W ℂ))) =
        successiveCarrierPassage (pairPassage (oldCarrier S w))ᴴ (B * (Ze ⊗ₖ (1 : Matrix W W ℂ))) *
          (Zm ⊗ₖ (1 : Matrix (oneSlotPt S × W) (oneSlotPt S × W) ℂ)) := by
    intro W _ _ B
    rw [successiveCarrierPassage_cut_second _ _ Zm hkeep, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hZ,
      Matrix.mul_one]
  have comm : ((1 : Matrix (openedIdx S w) (openedIdx S w) ℂ) ⊗ₖ Rh) *
      (Zm ⊗ₖ (1 : Matrix (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l))
        (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ)) =
      (Zm ⊗ₖ (1 : Matrix (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l'))
        (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l')) ℂ)) *
      ((1 : Matrix (openedIdx S w) (openedIdx S w) ℂ) ⊗ₖ Rh) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [e, e, Matrix.mul_assoc, ← comm, ← Matrix.mul_assoc, hI, Matrix.mul_assoc]

end Inter

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc_3 Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.cw

open scoped Notation.RY Notation.CRLY Notation.NG Notation.NM



set_option maxHeartbeats 3900000 in
/-- **At the last two slots, the reading of an actual map at the pair commutes with the blocks of the passages of the
opened word of a new code through the last two old letters and then the carrier of the extra word, cut by its range**,
from the square of its realization with the cut crossing of the code at two slot pairs (Lemma 15.17). -/
theorem cutNat_pair_of_inter {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (t : τ)
    (hI : CutInter (Dt t).letterPassA ((Dt t).emb * (Dt t).embᴴ) ((AlphY).rword U) ((AlphY).rword W)
      ((pairReadAll Y g).submatrix (Prod.map id (cellKeptEquiv Y W)) (Prod.map id (cellKeptEquiv Y U))))
    (a c : openedIdx S (Dt t).word) :
    passageBlock (successiveCarrierPassage
        (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer (NG) (NM) (oldCarrier S (Dt t).word))
          (CopyFrame.oldWord _ (Fine.lastTwo Y.O.sort)))
        (reindexCarrierPassage (wireCoordEquiv Y ((AlphY).rword W)).symm
            (listCable (Dt t).letterPassA (wireKept period ((AlphY).rword W))) *
          (((Dt t).emb * (Dt t).embᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (wireBase Y ((AlphY).rword W)))
            (Fine.wordTy (YB) (wireBase Y ((AlphY).rword W))) ℂ)))) a c *
        oldWordMat S.outer (NG) (NM) (Fine.lastTwo Y.O.sort) ((CRLY) g) =
      oldWordMat S.outer (NG) (NM) (Fine.lastTwo Y.O.sort) ((CRLY) g) *
        passageBlock (successiveCarrierPassage
          (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer (NG) (NM) (oldCarrier S (Dt t).word))
            (CopyFrame.oldWord _ (Fine.lastTwo Y.O.sort)))
          (reindexCarrierPassage (wireCoordEquiv Y ((AlphY).rword U)).symm
              (listCable (Dt t).letterPassA (wireKept period ((AlphY).rword U))) *
            (((Dt t).emb * (Dt t).embᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
              (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) ℂ)))) a c := by
  have I := hI
  have J := successive_block_comm_reindex _ _ _ _ I
    ((CopyFrame.tupWord S.outer (NG) (NM) (Fine.lastTwo Y.O.sort)).trans (pairTupEquivAt (cell_last_two Y)).symm)
    (wireCoordEquiv Y ((AlphY).rword U)).symm (wireCoordEquiv Y ((AlphY).rword W)).symm a c
  have hM : ((pairReadAll Y g).submatrix (Prod.map id (cellKeptEquiv Y W)) (Prod.map id (cellKeptEquiv Y U))).submatrix
      (((CopyFrame.tupWord S.outer (NG) (NM) (Fine.lastTwo Y.O.sort)).trans
        (pairTupEquivAt (cell_last_two Y)).symm).prodCongr (wireCoordEquiv Y ((AlphY).rword W)).symm)
      (((CopyFrame.tupWord S.outer (NG) (NM) (Fine.lastTwo Y.O.sort)).trans
        (pairTupEquivAt (cell_last_two Y)).symm).prodCongr (wireCoordEquiv Y ((AlphY).rword U)).symm) =
      oldWordMat S.outer (NG) (NM) (Fine.lastTwo Y.O.sort) ((CRLY) g) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp [pairReadAll]
  rw [reindexCarrierPassage_mul_cut, reindexCarrierPassage_mul_cut, oldPairPass_eq _ _ _ (cell_last_two Y), ← hM]
  exact J

set_option maxHeartbeats 1900000 in
/-- **The opened-word naturality of the decompressed transport on the range of a new code**, from the square of the
realization of the map with the cut crossing of the code at two slot pairs. -/
theorem cutNat_inr_of_inter {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) (t : τ)
    (hI : CutInter (Dt t).letterPassA ((Dt t).emb * (Dt t).embᴴ) ((AlphY).rword U) ((AlphY).rword W)
      ((pairReadAll Y g).submatrix (Prod.map id (cellKeptEquiv Y W)) (Prod.map id (cellKeptEquiv Y U)))) :
    successiveCarrierPassage (openedOldQ Y Dt L (Sum.inr t))
          (openedWireQ Y Dt L R' X E ((AlphY).rword W) (Sum.inr t)) *
        ((1 : Matrix (openedOmega Dt L (Sum.inr t)) (openedOmega Dt L (Sum.inr t)) ℂ) ⊗ₖ
          ((FrameChain.tupIota S.outer (NG) (NM) Y.O ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
            ((FrameChain.tupIota S.outer (NG) (NM) Y.O)ᴴ ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)))) *
        ((openedEmb Dt L (Sum.inr t) * (openedEmb Dt L (Sum.inr t))ᴴ) ⊗ₖ
          (1 : Matrix ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
            Fine.wordTy (YB) ((CBaseY) U)) ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
            Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
      (((FrameChain.tupIota S.outer (NG) (NM) Y.O ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
            ((FrameChain.tupIota S.outer (NG) (NM) Y.O)ᴴ ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ))) ⊗ₖ
          (1 : Matrix (openedOmega Dt L (Sum.inr t)) (openedOmega Dt L (Sum.inr t)) ℂ)) *
        successiveCarrierPassage (openedOldQ Y Dt L (Sum.inr t))
          (openedWireQ Y Dt L R' X E ((AlphY).rword U) (Sum.inr t)) *
        ((openedEmb Dt L (Sum.inr t) * (openedEmb Dt L (Sum.inr t))ᴴ) ⊗ₖ
          (1 : Matrix ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
            Fine.wordTy (YB) ((CBaseY) U)) ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
            Fine.wordTy (YB) ((CBaseY) U)) ℂ)) := by
  obtain ⟨Mb, -, hreg, hpo, -, hCT⟩ := exists_cellTransport_whole Y hg
  have hf : (FrameChain.tupIota S.outer (NG) (NM) Y.O ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
      ((FrameChain.tupIota S.outer (NG) (NM) Y.O)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
      oldWordMat S.outer (NG) (NM) Y.O.sort (((Y.O.res.ι * Y.O.res.ιᴴ) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * Mb) := by
    rw [hCT]
    exact decompress_cmp S.outer (NG) (NM) Y.O Mb hreg
  rw [hf]
  refine successive_natural_cut_of_blocks _ _ _ _ (openedOldQ_keepsRange Y Dt L t) _ fun a c => ?_
  have key := pairOpened_oldWordPass S.outer (NG) (NM) (oldCarrier S (Dt t).word) Y.O.sort hpo
    (openedWireQ Y Dt L R' X E ((AlphY).rword U) (Sum.inr t) *
      ((openedEmb Dt L (Sum.inr t) * (openedEmb Dt L (Sum.inr t))ᴴ) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)))
    (openedWireQ Y Dt L R' X E ((AlphY).rword W) (Sum.inr t) *
      ((openedEmb Dt L (Sum.inr t) * (openedEmb Dt L (Sum.inr t))ᴴ) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)))
    (by
      rw [openedWireQ_inr, openedWireQ_inr]
      exact cutNat_pair_of_inter Y Dt L t hI) a c
  rw [openedOldQ_inr, oldWordMat_mul]
  exact mul_comm_of_factors _ (oldWordMat_range_block _ _ _ _ Y.O.res _ a c) key

set_option maxHeartbeats 310000 in
/-- **The realized transport of an actual map is natural for the passages of the extra words** (Lemma 15.16), for
the new codes realized in opened words, as soon as for every new code the realization of the map at the pair commutes
with the cut crossing of the code at two independent slot pairs (Section 15). -/
theorem cellNatural_of_cutInter {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual)
    (hI : ∀ t, CutInter (Dt t).letterPassA ((Dt t).emb * (Dt t).embᴴ) ((AlphY).rword U) ((AlphY).rword W)
      ((pairReadAll Y g).submatrix (Prod.map id (cellKeptEquiv Y W)) (Prod.map id (cellKeptEquiv Y U)))) :
    CellNatural Y (openedNewCodes Dt L) R' X E g :=
  cellNatural_of_openedNat_cut Y Dt L R' X E hg fun s hs => by
    obtain ⟨t, rfl⟩ := mem_newWord_inr Dt L hs
    exact cutNat_inr_of_inter Y Dt L R' X E hg t (hI t)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
