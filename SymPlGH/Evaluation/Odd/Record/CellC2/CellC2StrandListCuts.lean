module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyBundle
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossLt
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossSortsD
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2StrandListCutsSorts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut of the lists of codes for a cut strand from the comparison at independent positions (Section 15)

See Section 15 and Lemma 15.17.

* `cutStrandListCuts_of_cross`: **the cut of the lists of codes for a cut strand** (`StrandListCuts`) from the merged
  code passages and the comparison at independent positions (`strandCutCell_all_of_cross`,
  `strandCrossInputs_of_compare`);
* `strandCutCell_sortsD_of_cross`: **the cell-level cut for a strand at the codes of the cell with the comparison
  codes on their sub-codes**: the inputs that concern the codes only hold at the record word of the strand
  (`sortsLeftD_strandCodePart_inputs`, `sortsD_mergedCode_at_beside`), and the merged relative passages are the host
  cables `Lt` after the merged inclusions (`strandSortsD_mergedRel_at_E0`, from the bridges `hBr` and step merges
  `hMR`);
* `cutStrandListCuts_sortsD_of_cross`: the same as `StrandListCuts` at a cut strand, from the laws of its carried word
  and the comparison at independent positions (`strandCrossInputs_of_compare`).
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.AlphY Notation.EActZ Notation.AWY Notation.EDagY

section Generic

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

set_option hygiene false in
local notation "XT" => Fine.wordTy (YB) ((CBaseY) T.obj)

set_option hygiene false in
local notation "WTt" => Fine.wordTy (YB) ((CBaseY) (Sw t))

set_option hygiene false in
local notation "PPt" => S.outer.X false × S.outer.X true

set_option hygiene false in
local notation "E0Tt" => ((ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix XT XT ℂ))

set_option maxHeartbeats 1600000 in
/-- **The cut of the lists of codes for a cut strand from the comparison at independent positions** (Section 15):
for a cut strand `T` with the laws of its carried word at the pair of the cell, the merged code passages (`hM`, `hA`)
and the comparison of the host cables `Gd` with the transported passage of the carried word (`hC`) give the cut at
every list of codes and every list of position pairs. -/
theorem cutStrandListCuts_of_cross (T : CellCutStrand Y) (e' : T.copyObj ⟶ T.copyObj) (κ : CopyAdjPasses Y T)
    (hL : StrandCopyAdjLaws Y T e' κ)
    (hunit : T.copyPass (𝟙_ _) = (ρ_ T.copyObj).hom ≫ e' ≫ (λ_ T.copyObj).inv)
    (htens : CopyPassesTensor Y T.copyPass)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (Q : ∀ t, Matrix (XT × I t) (I t × XT) ℂ)
    (Gt : ∀ t, Matrix (XT × (N.G.code t).H) ((N.G.code t).H × XT) ℂ)
    (hT : ∀ t, MatrixPassNatural (Gt t) (Q t) (emb t))
    (hG : ∀ t s, ProbeHalfBraid ((N.newCodeCarrier t).pass s) ((Fine.wordCar (PcY) ((CBaseY) T.obj)).pass s) (Gt t))
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (XT × WTt)) (Fin Y.O.k × (WTt × XT)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WTt × XT)) (Fin Y.O.k × (WTt × XT)) ℂ)
    (hM : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (XT × WTt) (XT × WTt) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (strandCodeRelPass Y N Sw eI T.obj Q t * E0Tt)).submatrix
            (fun r : (Fin Y.O.k × PPt) × (XT × WTt) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
        Gd t d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WTt × XT) (WTt × XT) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0Tt)).submatrix
            (fun c : (Fin Y.O.k × PPt) × (WTt × XT) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id))
    (hA : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
      Ad t d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WTt × XT) (WTt × XT) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0Tt)).submatrix
            (fun c : (Fin Y.O.k × PPt) × (WTt × XT) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
        ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WTt × XT) (WTt × XT) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0Tt)).submatrix
            (fun c : (Fin Y.O.k × PPt) × (WTt × XT) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id)
    (hC : StrandCrossCompare Y N Sw T.copyObj T.copyCoords T.copyPass e' Gd Ad) :
    StrandListCuts Y N Sw eI emb T.obj T.cut T.copyObj T.copyCoords κ Q := fun ts cs => by
  have hdag : ((CTY) T.cut)ᴴ = (CTY) T.cut := by
    have e := cellTransport_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw T.cut
    rw [T.cut_adj] at e
    exact e.symm
  have hX := kapp% @strandCrossInputs_of_compare q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y N Sw I inferInstance inferInstance T.obj T.copyObj T.copyCoords T.copyPass e' Q Gd Ad hC
  kernel_exact kapp% @strandCutCell_all_of_cross q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y N Sw I inferInstance inferInstance eI emb hemb hΛ T.obj T.cut (by kernel_exact T.cut_actual)
    T.cut_adj T.cut_idem hdag T.copyObj T.copyCoords T.copyPass κ e' hL.copyCut_idem
    (by kernel_exact hL.copyCut_reads) (fun U => by kernel_exact hL.copyCut_absorbs U)
    (fun U => by kernel_exact hL.copyAdj_transport U) hunit htens Q Gt hT hG Gd Ad hM hA hX ts cs

end Generic


section Sorts

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.NYD Notation.WuS Notation.AD Notation.EActZ Notation.AWY Notation.EDagY

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XA XA ℂ)

set_option hygiene false in
local notation "EmD[" t "]" => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb

set_option hygiene false in
local notation "eD[" t "]" => Y.sortsCoordsD hper sc kc Dd t

set_option hygiene false in
local notation "SwD" => fun t : (NYD).τ => (sc t).U

set_option hygiene false in
local notation "QSDA" => fun t => Y.sortsOwnPassD hper sc kc Dd L A t

set_option hygiene false in
local notation "QDA[" t "]" => (show Matrix (XA × openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
  (openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word × XA) ℂ from Y.sortsOwnPassD hper sc kc Dd L A t)

set_option hygiene false in
local notation "GPDA[" t "]" => ((Rp t * ((S.outer.framePassage (Fine.wordCar (PcY) ((CBaseY) A))
  (Fine.lastTwo Y.O.sort))ᴴ ⊗ₖ (1 : Matrix (WuS[t]) (WuS[t]) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm)ᴴ).submatrix
  ((Equiv.refl _).prodCongr ((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))))
  (((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))

set_option hygiene false in
local notation "HMRA" => ∀ t, ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ
    (1 : Matrix (XA × WuS[t]) (XA × WuS[t]) ℂ)) *
  ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (Rp t)ᴴ.submatrix (fun r => ((pinEquiv Y).symm r.1.1, (r.1.2, r.2)))
    (fun c => (((pinEquiv Y).symm c.1.1, c.1.2), c.2))).submatrix
    (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
  Lt t * ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ))

variable {Cd : (NYD).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NYD).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NYD).charged) (NYD).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

include R' X E in
set_option maxHeartbeats 1600000 in
/-- **The cell-level cut at every list of codes and every list of pairs for a strand at the codes of the cell with the
comparison codes on their sub-codes, from the comparison inputs** (Section 15; Lemma 15.17): at a word `A` with cut
`e`, carried word `Z`, passages `p`, adjoint passages `κ` and carried cut `e'` with their laws, host cables `Lt` of
the codes through `A` with pin readings `Rp`, the bridge `hBr` of each code with the pin cable of `Rp` and the step
merge `hMR` of `Rp` at the pair of the cell. -/
theorem strandCutCell_sortsD_of_cross {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (ha : e.hom ∈ (EActZ).actual) (hd : (AWY).adjoint e = e) (he : e ≫ e = e) (hdag : ((CTY) e)ᴴ = (CTY) e)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z) (copyCut_idem : e' ≫ e' = e')
    (copyCut_reads : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (copyCut_absorbs : ∀ U, (e' ▷ U) ≫ p U = p U)
    (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (copyPass_unit : p (𝟙_ _) = (ρ_ Z).hom ≫ e' ≫ (λ_ Z).inv)
    (htens : CopyPassesTensor Y (Z := Z) p)
    (Lt : ∀ t : RNatSort, Matrix (Fin Y.O.k × (XA × WuS[t])) (Fin Y.O.k × (WuS[t] × XA)) ℂ)
    (Rp : ∀ t : RNatSort, Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × WuS[t]) × XA)
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (XA × WuS[t])) ℂ)
    (hBr : ∀ t, QDA[t] * (EmD[t] ⊗ₖ ONEA) = GPDA[t] * (EmD[t] ⊗ₖ ONEA)) (hMR : HMRA)
    (hX : StrandCrossInputs Y (NYD) (SwD) Z eZ p e' (QSDA) (fun t d => strandSortsHostAt Y (Lt t) d)
      (fun t d => strandSortsCodeAt Y sc (A := A) t d))
    (ts : List (NYD).τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t : (NYD).τ => (CBaseY) ((sc t).U)) ts))
        (Fine.wordTy (YB) (regroupWord (fun t : (NYD).τ => (CBaseY) ((sc t).U)) ts)) ℂ))ᴴ) *
      strandListPresentedPass Y (NYD) (SwD) (Y.sortsCoordsD hper sc kc Dd) A (QSDA) ts *
      (strandListPresentProj Y (NYD) (SwD) e ts *
        (listCodesIncl Y (NYD) (SwD) (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) ts ⊗ₖ ONEA)) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (regroupWord (fun t : (NYD).τ => (CBaseY) ((sc t).U)) ts)) *
        (copyTransport Y (κ (copyCellWord Y (SwD) (codesAtPairs Y (NYD) ts cs)))).submatrix
          (copyRowsAt Y Z (copyCellWord Y (SwD) (codesAtPairs Y (NYD) ts cs)) eZ (pairsEquiv Y (NYD) (SwD) ts cs))
          (copyColsAt Y Z (copyCellWord Y (SwD) (codesAtPairs Y (NYD) ts cs)) eZ (pairsEquiv Y (NYD) (SwD) ts cs)) *
        (strandListOldConj Y (NYD) (SwD) e ts *
          (listCopyJ Y (NYD) (SwD) (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) ts cs ⊗ₖ ONEA)) := by
  kernel_exact kapp% @strandCutCell_all_of_cross q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y (NYD) (SwD) (fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
    inferInstance inferInstance (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t])
    (fun t => sortsD_emb_iso Y hper sc kc Dd t)
    (fun t => (sortsLeftD_strandCodePart_inputs Y hper sc kc Dd L R' X E A t).2.2) A e ha hd he hdag Z eZ p κ e'
    copyCut_idem copyCut_reads copyCut_absorbs copyAdj_transport copyPass_unit htens (QSDA)
    (fun t => (strandRecordCar Y (NYD) R' X E A).pass (Sum.inr t))
    (fun t => (sortsLeftD_strandCodePart_inputs Y hper sc kc Dd L R' X E A t).1)
    (fun t => (sortsLeftD_strandCodePart_inputs Y hper sc kc Dd L R' X E A t).2.1)
    (fun t d => strandSortsHostAt Y (Lt t) d) (fun t d => strandSortsCodeAt Y sc (A := A) t d)
    (fun t d => strandSortsD_mergedRel_at_E0 Y hper sc kc Dd L (A := A) Lt Rp hBr hMR t d)
    (fun t d => sortsD_mergedCode_at_beside Y hper sc kc Dd XA t d) hX ts cs

set_option hygiene false in
local notation "XT" => Fine.wordTy (YB) ((CBaseY) T.obj)

include R' X E in
set_option maxHeartbeats 1600000 in
/-- **The cut of the lists of codes for a cut strand at the codes of the cell with the comparison codes on their
sub-codes** (Section 15; Lemma 15.17): from the laws of the carried word of the strand at the pair of the cell, the
passages of the carried word through tensors of words as cables, host cables `Lt` of the codes through the word of the
strand with pin readings `Rp`, their bridges `hBr` and step merges `hMR`, and the comparison at independent positions
of the host cables with the transported passage of the carried word (`hC`). -/
theorem cutStrandListCuts_sortsD_of_cross (T : CellCutStrand Y) (e' : T.copyObj ⟶ T.copyObj)
    (κ : CopyAdjPasses Y T) (hL : StrandCopyAdjLaws Y T e' κ)
    (hunit : T.copyPass (𝟙_ _) = (ρ_ T.copyObj).hom ≫ e' ≫ (λ_ T.copyObj).inv)
    (htens : CopyPassesTensor Y T.copyPass)
    (Lt : ∀ t : RNatSort, Matrix (Fin Y.O.k × (XT × WuS[t])) (Fin Y.O.k × (WuS[t] × XT)) ℂ)
    (Rp : ∀ t : RNatSort, Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × WuS[t]) × XT)
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (XT × WuS[t])) ℂ)
    (hBr : ∀ t, (show Matrix (XT × openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
        (openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word × XT) ℂ from
          Y.sortsOwnPassD hper sc kc Dd L T.obj t) * (EmD[t] ⊗ₖ (1 : Matrix XT XT ℂ)) =
      ((Rp t * ((S.outer.framePassage (Fine.wordCar (PcY) ((CBaseY) T.obj))
        (Fine.lastTwo Y.O.sort))ᴴ ⊗ₖ (1 : Matrix (WuS[t]) (WuS[t]) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)ᴴ).submatrix
        ((Equiv.refl _).prodCongr ((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))))
        (((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)) *
        (EmD[t] ⊗ₖ (1 : Matrix XT XT ℂ)))
    (hMR : ∀ t, ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (XT × WuS[t]) (XT × WuS[t]) ℂ)) *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (Rp t)ᴴ.submatrix (fun r => ((pinEquiv Y).symm r.1.1, (r.1.2, r.2)))
        (fun c => (((pinEquiv Y).symm c.1.1, c.1.2), c.2))).submatrix
        (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
      Lt t * ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XT) (WuS[t] × XT) ℂ)))
    (hC : StrandCrossCompare Y (NYD) (SwD) T.copyObj T.copyCoords T.copyPass e'
      (fun t d => strandSortsHostAt Y (Lt t) d) (fun t d => strandSortsCodeAt Y sc (A := T.obj) t d)) :
    StrandListCuts Y (NYD) (SwD) (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) T.obj T.cut
      T.copyObj T.copyCoords κ (fun t => Y.sortsOwnPassD hper sc kc Dd L T.obj t) := fun ts cs => by
  have hdag : ((CTY) T.cut)ᴴ = (CTY) T.cut := by
    have e := cellTransport_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw T.cut
    rw [T.cut_adj] at e
    exact e.symm
  have hX := kapp% @strandCrossInputs_of_compare q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y (NYD) (SwD) (fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
    inferInstance inferInstance T.obj T.copyObj T.copyCoords T.copyPass e'
    (fun t => Y.sortsOwnPassD hper sc kc Dd L T.obj t) (fun t d => strandSortsHostAt Y (Lt t) d)
    (fun t d => strandSortsCodeAt Y sc (A := T.obj) t d) hC
  kernel_exact kapp% @strandCutCell_sortsD_of_cross q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y hper sc kc Dd L Cd k' R' pts rdr X E T.obj T.cut (by kernel_exact T.cut_actual) T.cut_adj
    T.cut_idem hdag T.copyObj T.copyCoords T.copyPass κ e' hL.copyCut_idem (by kernel_exact hL.copyCut_reads)
    (fun U => by kernel_exact hL.copyCut_absorbs U) (fun U => by kernel_exact hL.copyAdj_transport U) hunit htens
    Lt Rp hBr hMR hX ts cs

end Sorts

end RNatCell

end SymPlGH.Evaluation.Odd.Record
