module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRightWords
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The copied-pin readings of the two inclusions of the centre (Lemma 15.17)

See Lemma 15.17.

The copied-pin blocks, in the split coordinates of the pair of wire twins: `R` of the cut range (`cutRowsR`), `D` of
a unit leg (`wireLegRows`), `Π` of the vacuum loop (`pzRows`). The unit cut gives `R D = D Π` (`cutRows_leg`), the rows
`E` of the cut range absorb `R` (`cutRows_absorb`), the position maps read at the copied pin are `R D I₀ (E₀ E₀ᴴ)`
(`copiedRow_of_wire`, `centreRowE_gram`) and `Eᴴ` of that is `f E₀ᴴ` for the reading `f` between the codes
(`rows_copiedRow`). With the compressed reading of the first leg and the exact reading of the second (`hc₁`, `hc₂`) and
`Π = I₀ E₀ E₀ᴴ I₀ᴴ`, `pinRows_of_cuts` gives `(unitInSecond η)ᴴ E = V F₁ᴴ`, `(unitInFirst η)ᴴ E = V F₂ᴴ` with
`V = I₀ E₀` (`jCutPinRows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory MonoidalCategory

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.ιP Notation.HostY Notation.LamY Notation.EvY
  Notation.VacY Notation.etaY Notation.CoY Notation.ReadsY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-! ### Readings at the copied pin -/

set_option maxHeartbeats 800000 in
variable {Dm n h} in
/-- A map into the word of two host letters reads as its composite with the realization of the probes in their wire
twins. -/
theorem pairReadAll_comp_probePair {U : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ Y.jWord) :
    pairReadAll Y (g ≫ (probeIncl Y ⊗ₘ probeIncl Y)) = pairReadAll Y g := by
  have hr : (AlphY).realize (g ≫ (probeIncl Y ⊗ₘ probeIncl Y)).hom = (AlphY).realize g.hom :=
    (UnitLegWords.assoc_mid _ _ _ _).trans
      (congrArg (fun x => (EDagY).adjoint ((AlphY).rincl U) ≫ g.hom ≫ x) (rincl_probe_pair Y))
  unfold pairReadAll cellLastRead
  conv_lhs => rw [hr]
  rfl

/-- The block of a reading at the copied pin. -/
abbrev copiedRow {α β : Type} (M : Matrix (oneSlotPt S × α) (oneSlotPt S × β) ℂ) : Matrix α β ℂ :=
  pinBlkAt (cellPairPt S) M

/-- **The copied-pin block of the reading of the projection of the comparison code on the cut range**, in the split
coordinates of the wire twins. -/
def cutRowsR : Matrix (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))
    (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) ℂ :=
  (copiedRow (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e))).submatrix (cellAppendEquiv Y (XW) (XW)).symm
    (cellAppendEquiv Y (XW) (XW)).symm

variable {Dm n h} in
/-- **The copied-pin block of the reading of a map into the pair of wire twins**, in the split coordinates. -/
def wireLegRows (g : (XW) ⟶ (XW) ⊗ (XW)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) (Fine.wordTy (YB) ((CBaseY) (XW)))
      ℂ :=
  (copiedRow (pairReadAll Y g)).submatrix (cellAppendEquiv Y (XW) (XW)).symm id

/-- The copied-pin block of the reading of the vacuum loop on the wire twins. -/
def pzRows : Matrix (Fine.wordTy (YB) ((CBaseY) (XW))) (Fine.wordTy (YB) ((CBaseY) (XW))) ℂ :=
  copiedRow (pairReadAll Y (cellPzW Y))

set_option maxHeartbeats 1000000
/-- **The unit cut read at the copied pin**: a leg `g` with `g ≫ J = Π ≫ g` on the wire twins
gives `R D = D Π` for the copied-pin blocks. -/
theorem cutRows_leg (g : (XW) ⟶ (XW) ⊗ (XW)) (hg : g.hom ∈ (EActY).actual) (hpz : (cellPzW Y).hom ∈ (EActY).actual)
    (hW : g ≫ probeConj Y (Y.jCutCode Dm n h).e = cellPzW Y ≫ g) :
    Y.cutRowsR Dm n h * wireLegRows Y g = wireLegRows Y g * pzRows Y := by
  have hpc := probeConj_actual Y (Y.jCutCode_e_actual Dm n h)
  have h1 := pairReadAll_comp Y hg hpc
  have h2 := pairReadAll_comp Y hpz hg
  have hb1 := pinBlkAt_mul (cellPairPt S) (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e)) (pairReadAll Y g)
    (fun s hs c e => pairReadAll_pinDiag Y hg hs c e)
  have hb2 := pinBlkAt_mul (cellPairPt S) (pairReadAll Y g) (pairReadAll Y (cellPzW Y))
    (fun s hs c e => pairReadAll_pinDiag Y hpz hs c e)
  have L : Y.cutRowsR Dm n h * wireLegRows Y g = (copiedRow (pairReadAll Y
      (g ≫ probeConj Y (Y.jCutCode Dm n h).e))).submatrix (cellAppendEquiv Y (XW) (XW)).symm id :=
    (Matrix.submatrix_mul_equiv _ _ _ (cellAppendEquiv Y (XW) (XW)).symm _).trans
      (congrArg (fun M => M.submatrix (cellAppendEquiv Y (XW) (XW)).symm id)
        (hb1.symm.trans (congrArg (pinBlkAt (cellPairPt S)) h1.symm)))
  have R : wireLegRows Y g * pzRows Y = (copiedRow (pairReadAll Y (cellPzW Y ≫ g))).submatrix
      (cellAppendEquiv Y (XW) (XW)).symm id :=
    (submatrix_left_mul _ _ _).trans
      (congrArg (fun M => M.submatrix (cellAppendEquiv Y (XW) (XW)).symm id)
        (hb2.symm.trans (congrArg (pinBlkAt (cellPairPt S)) h2.symm)))
  exact L.trans ((congrArg (fun (M : (XW) ⟶ (XW) ⊗ (XW)) => (copiedRow (pairReadAll Y M)).submatrix (cellAppendEquiv Y
      (XW) (XW)).symm id)
    hW).trans R.symm)

set_option maxHeartbeats 200000

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))

set_option maxHeartbeats 1000000 in
/-- **The rows of the cut range at the copied pin absorb the copied-pin block of its projection**: `Eᴴ R = Eᴴ`. -/
theorem cutRows_absorb :
    (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * Y.cutRowsR Dm n h =
      (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ := by
  have hR : Y.cutRowsR Dm n h = pinBlkAt (cellPairPt S)
      ((Y.jCutWordCode Dm n h hs).embR.submatrix (cellPinProdE Y hw).symm id *
        ((Y.jCutWordCode Dm n h hs).embR.submatrix (cellPinProdE Y hw).symm id)ᴴ) := by
    ext ab ab'
    exact (jWord_embR_range_prodE Y (Y.jCutWordCode Dm n h hs) hw (cellPairPt S) (cellPairPt S) ab ab').symm
  have e := pinRows_absorb ((Y.jCutWordCode Dm n h hs).embR.submatrix (cellPinProdE Y hw).symm id)
    (jWord_embR_iso_prodE Y (Y.jCutWordCode Dm n h hs) hw) (cellPairPt S)
    (fun x t x' ht => jWord_embR_diag_prodE Y (Y.jCutWordCode Dm n h hs) hw x t x' ht)
  exact (congrArg (fun M => (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * M) hR).trans e

set_option maxHeartbeats 1000000 in
/-- **The copied-pin Gram block of the centre rows is the copied-pin block of the reading of the centre
projection.** -/
theorem centreRowE_gram : centreRowE Y * (centreRowE Y)ᴴ = copiedRow (pairReadAll Y (zWordCode Y).eOf) := by
  ext v' v
  have e1 := congrFun (congrFun (zWordCode Y).embR_range (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v'))
    (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v)
  have e2 := congrFun (congrFun (rhat_eq_pairReadAll (zWordCode Y).eOf)
    (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v')) (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v)
  have k1 : ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y (HostY).obj))
      (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v') = (cellPairPt S, v') :=
    Prod.ext rfl (Equiv.apply_symm_apply _ _)
  have k2 : ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y (HostY).obj))
      (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) = (cellPairPt S, v) :=
    Prod.ext rfl (Equiv.apply_symm_apply _ _)
  refine Eq.trans ?_ (e1.trans (e2.trans (congrArg₂ (pairReadAll Y (zWordCode Y).eOf) k1 k2)))
  kernel_refl

variable {Dm n h} in
set_option maxHeartbeats 1000000 in
/-- **The copied-pin block of a reading of a map into the pair of wire twins through the cut range and the vacuum
inclusion**: if `f ≫ (ι ⊗ ι) = (e_Z ≫ I) ≫ g ≫ J` on the wire twins, the copied-pin block of `f`
is `R D I₀ (E₀ E₀ᴴ)`. -/
theorem copiedRow_of_wire (f : (HostY).obj ⟶ Y.jWord) (g : (XW) ⟶ (XW) ⊗ (XW)) (hg : g.hom ∈ (EActY).actual)
    (hf : f ≫ (probeIncl Y ⊗ₘ probeIncl Y) =
      ((zWordCode Y).eOf ≫ vacInclW Y) ≫ g ≫ probeConj Y (Y.jCutCode Dm n h).e) :
    (copiedRow (pairReadAll Y f)).submatrix (cellAppendEquiv Y (XW) (XW)).symm id =
      Y.cutRowsR Dm n h * wireLegRows Y g * vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) := by
  have hpc := probeConj_actual Y (Y.jCutCode_e_actual Dm n h)
  have hv : (vacInclW Y).hom ∈ (EActY).actual :=
    (EActY).comp_mem (cellHostIncl_actual_Y Y) (probeIncl_actual Y)
  have he : (zWordCode Y).eOf.hom ∈ (EActY).actual := (zWordCode Y).he
  have hgJ : (g ≫ probeConj Y (Y.jCutCode Dm n h).e).hom ∈ (EActY).actual := (EActY).comp_mem hg hpc
  have hev : ((zWordCode Y).eOf ≫ vacInclW Y).hom ∈ (EActY).actual := (EActY).comp_mem he hv
  have hP : pairReadAll Y f = pairReadAll Y (g ≫ probeConj Y (Y.jCutCode Dm n h).e) *
      pairReadAll Y ((zWordCode Y).eOf ≫ vacInclW Y) :=
    (pairReadAll_comp_probePair Y f).symm.trans ((congrArg (pairReadAll Y) hf).trans (pairReadAll_comp Y hev hgJ))
  have b1 := pinBlkAt_mul (cellPairPt S) (pairReadAll Y (g ≫ probeConj Y (Y.jCutCode Dm n h).e))
    (pairReadAll Y ((zWordCode Y).eOf ≫ vacInclW Y)) (fun s hs c e => pairReadAll_pinDiag Y hev hs c e)
  have b2 := pinBlkAt_mul (cellPairPt S) (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e)) (pairReadAll Y g)
    (fun s hs c e => pairReadAll_pinDiag Y hg hs c e)
  have b3 := pinBlkAt_mul (cellPairPt S) (pairReadAll Y (vacInclW Y)) (pairReadAll Y (zWordCode Y).eOf)
    (fun s hs c e => pairReadAll_pinDiag Y he hs c e)
  have hvr : vacRowIncl Y = copiedRow (pairReadAll Y (vacInclW Y)) := rfl
  have blk : copiedRow (pairReadAll Y f) = copiedRow (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e)) *
      copiedRow (pairReadAll Y g) * (vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ)) := by
    have c1 : copiedRow (pairReadAll Y (g ≫ probeConj Y (Y.jCutCode Dm n h).e)) =
        copiedRow (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e)) * copiedRow (pairReadAll Y g) :=
      (congrArg (pinBlkAt (cellPairPt S)) (pairReadAll_comp Y hg hpc)).trans b2
    have c2 : copiedRow (pairReadAll Y ((zWordCode Y).eOf ≫ vacInclW Y)) =
        vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) :=
      ((congrArg (pinBlkAt (cellPairPt S)) (pairReadAll_comp Y he hv)).trans b3).trans
        (congrArg (fun M => vacRowIncl Y * M) (centreRowE_gram Y).symm)
    exact ((congrArg (pinBlkAt (cellPairPt S)) hP).trans b1).trans
      (congrArg₂ (fun A B => A * B) c1 c2)
  have hsub := Matrix.submatrix_mul_equiv (copiedRow (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e)))
    (copiedRow (pairReadAll Y g)) (cellAppendEquiv Y (XW) (XW)).symm (cellAppendEquiv Y (XW) (XW)).symm id
  calc (copiedRow (pairReadAll Y f)).submatrix (cellAppendEquiv Y (XW) (XW)).symm id
      = (copiedRow (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e)) * copiedRow (pairReadAll Y g) *
          (vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ))).submatrix (cellAppendEquiv Y (XW) (XW)).symm id :=
        congrArg (fun M => M.submatrix (cellAppendEquiv Y (XW) (XW)).symm id) blk
    _ = (copiedRow (pairReadAll Y (probeConj Y (Y.jCutCode Dm n h).e)) * copiedRow (pairReadAll Y g)).submatrix
          (cellAppendEquiv Y (XW) (XW)).symm id * (vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ)) :=
        (submatrix_left_mul _ _ _).symm
    _ = Y.cutRowsR Dm n h * wireLegRows Y g * (vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ)) :=
        congrArg (fun M => M * (vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ))) hsub.symm
    _ = Y.cutRowsR Dm n h * wireLegRows Y g * vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) :=
        (Matrix.mul_assoc _ _ _).symm

set_option maxHeartbeats 1000000 in
/-- **The rows of the cut range at the copied pin read the position map against the centre rows** (second half): `Eᴴ F_o = f E₀ᴴ` for the copied-pin block `F_o` of an actual map `f` absorbing the centre projection,
with `f` read between the codes. -/
theorem rows_copiedRow (f : (HostY).obj ⟶ Y.jWord) (hf : f.hom ∈ (EActY).actual)
    (habs : (zWordCode Y).eOf ≫ f = f) :
    (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ *
        (copiedRow (pairReadAll Y f)).submatrix (cellAppendEquiv Y (XW) (XW)).symm id =
      codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) f * (centreRowE Y)ᴴ := by
  have hF : codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) f =
      (Y.jCutWordCode Dm n h hs).embRᴴ * rhat Y f * (zWordCode Y).embR := by
    have e0 := emb_rhat_emb Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) f
    have e1 := compress_read_eq (Y.jCutWordCode Dm n h hs).emb (Y.jCutWordCode Dm n h hs).rangeIso (rhat Y f)
      (zWordCode Y).emb (zWordCode Y).rangeIso
    kernel_exact (congrArg (fun (X : Matrix (Y.jCutWordCode Dm n h hs).code.H (zWordCode Y).code.H ℂ) => HMul.hMul
        (HMul.hMul (Y.jCutWordCode Dm n h hs).rangeIsoᴴ X)
      (zWordCode Y).rangeIso) e0.symm).trans e1
  have hrc : rhat Y f * ((zWordCode Y).embR * (zWordCode Y).embRᴴ) = rhat Y f :=
    ((congrArg (fun M => rhat Y f * M) (zWordCode Y).embR_range).trans
      (rhat_comp Y (zWordCode Y).he hf).symm).trans (congrArg (rhat Y) habs)
  ext y v
  have e : HMul.hMul (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) f) (zWordCode Y).embRᴴ =
      HMul.hMul (Y.jCutWordCode Dm n h hs).embRᴴ (rhat Y f) := by
    have e2 := mul_absorb_right (Y.jCutWordCode Dm n h hs).embRᴴ (rhat Y f) (zWordCode Y).embR
      (zWordCode Y).embRᴴ hrc
    have e3 := congrArg (fun (X : Matrix (Y.jCutWordCode Dm n h hs).codeR.H (zWordCode Y).codeR.H ℂ) =>
      HMul.hMul X (zWordCode Y).embRᴴ) hF
    kernel_exact e3.trans e2
  have hR0 : (HMul.hMul (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) f) (centreRowE Y)ᴴ) y v =
      (HMul.hMul (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) f) (zWordCode Y).embRᴴ) y
        (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) := by
    kernel_refl
  have hR := hR0.trans (congrFun (congrFun e y) (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v))
  have k2 : ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y (HostY).obj))
      (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) = (cellPairPt S, v) :=
    Prod.ext rfl (Equiv.apply_symm_apply _ _)
  have hX : ∀ t ab, rhat Y f ((cellPinProdE Y hw).symm (t, ab)) (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) =
      pairReadAll Y f (t, (cellAppendEquiv Y (XW) (XW)).symm ab) (cellPairPt S, v) := fun t ab =>
    (congrFun (congrFun (rhat_eq_pairReadAll f) ((cellPinProdE Y hw).symm (t, ab)))
      (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v)).trans
      (congrArg₂ (pairReadAll Y f) (jWord_prodE_coord Y hw t ab.1 ab.2) k2)
  have hcol := pin_rows_mul (cellPinProdE Y hw) (Y.jCutWordCode Dm n h hs).embR (rhat Y f) (cellPairPt S)
    (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v)
    (fun t ab ht => (hX t ab).trans (pairReadAll_pinDiag Y hf ht _ _)) y
  refine Eq.trans ?_ (hR.trans hcol).symm
  refine Eq.trans (by kernel_refl) (Finset.sum_congr rfl fun ab _ => congrArg _ (hX (cellPairPt S) ab).symm)

/-- The vacuum loop on the wire twins is actual. -/
theorem cellPzW_actual : (cellPzW Y).hom ∈ (EActY).actual := by
  have hv : ∀ b, _ := cellVacE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hlam := cellLambda_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hl : (EvY) ≫ (LamY) ∈ (EActY).actual :=
    (EActY).comp_mem (Detectors.Alpha.actual_tensorHom (EActY) (hv true) (hv false)) hlam
  exact (EActY).comp_mem ((EActY).adjoint_mem (probeIncl_actual Y)) ((EActY).comp_mem hl (probeIncl_actual Y))

/-- The first wire leg is actual. -/
theorem wireLegFirst_actual : (wireLegFirst Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ActualClass.rightUnitor_inv_mem _)
    (actual_tensorHom_cell Y ((EActY).id_mem _) (hostWireUnit_actual Y))

/-- The second wire leg is actual. -/
theorem wireLegSecond_actual : (wireLegSecond Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ActualClass.leftUnitor_inv_mem _)
    (actual_tensorHom_cell Y (hostWireUnit_actual Y) ((EActY).id_mem _))

set_option maxHeartbeats 1000000
/-- **The two partial contractions of the cut range at the copied pin against the host unit**
(Lemma 15.17): with the vacuum centre projection `Π = I₀ E₀ E₀ᴴ I₀ᴴ` read at the copied pin (`hPv`),
`(unitInSecond η)ᴴ E = V F₁ᴴ` and `(unitInFirst η)ᴴ E = V F₂ᴴ` for the rows `E` of the cut range at the copied pin,
`V = I₀ E₀` and the readings `F₁`, `F₂` of the two position maps between the codes. -/
theorem jCutPinRows {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hPv : pzRows Y = vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) * (vacRowIncl Y)ᴴ) :
    (ComplexRecordData.unitInSecond (pairStateBlock Y (hostWireUnit Y)))ᴴ *
        cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw =
      (vacRowIncl Y * centreRowE Y) * (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))ᴴ ∧
    (ComplexRecordData.unitInFirst (pairStateBlock Y (hostWireUnit Y)))ᴴ *
        cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw =
      (vacRowIncl Y * centreRowE Y) * (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h))ᴴ := by
  have hpz := cellPzW_actual Y
  have hcut₁ := Y.cutRows_leg Dm n h (wireLegFirst Y) (wireLegFirst_actual Y) hpz (Y.wireLegFirst_cut Dm n h hr hm)
  have hcut₂ := Y.cutRows_leg Dm n h (wireLegSecond Y) (wireLegSecond_actual Y) hpz
    (Y.wireLegSecond_cut Dm n h hr hm)
  have habs₁ : (zWordCode Y).eOf ≫ Y.jzCutPos Dm n h = Y.jzCutPos Dm n h :=
    InducedCategory.hom_ext (Y.jzCutPosHom_absorb_left Dm n h)
  have habs₂ : (zWordCode Y).eOf ≫ Y.jzCutPosR Dm n h = Y.jzCutPosR Dm n h :=
    InducedCategory.hom_ext (Y.jzCutPosHomR_absorb_left Dm n h)
  have hG₁ : (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * Y.cutRowsR Dm n h * wireLegRows Y (wireLegFirst Y) *
      vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) =
      codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) * (centreRowE Y)ᴴ := by
    have p := Y.copiedRow_of_wire (Y.jzCutPos Dm n h) (wireLegFirst Y) (wireLegFirst_actual Y) (Y.jzCutPos_wire Dm n h)
    have r := Y.rows_copiedRow Dm n h hs hw (Y.jzCutPos Dm n h) (Y.jzCutPosHom_actual Dm n h) habs₁
    have a5 := mul5_assoc (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ (Y.cutRowsR Dm n h) (wireLegRows Y
        (wireLegFirst Y)) (vacRowIncl Y)
      (centreRowE Y * (centreRowE Y)ᴴ)
    have c := congrArg (fun (X : Matrix (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))
      (Fine.wordTy (YB) ((CBaseY) (HostY).obj)) ℂ) => HMul.hMul (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ X)
          p.symm
    kernel_exact a5.trans (c.trans r)
  have hG₂ : (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * Y.cutRowsR Dm n h * wireLegRows Y (wireLegSecond Y) *
      vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) =
      codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) * (centreRowE Y)ᴴ := by
    have p := Y.copiedRow_of_wire (Y.jzCutPosR Dm n h) (wireLegSecond Y) (wireLegSecond_actual Y) (Y.jzCutPosR_wire Dm n h)
    have r := Y.rows_copiedRow Dm n h hs hw (Y.jzCutPosR Dm n h) (Y.jzCutPosHomR_actual Dm n h) habs₂
    have a5 := mul5_assoc (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ (Y.cutRowsR Dm n h) (wireLegRows Y
        (wireLegSecond Y)) (vacRowIncl Y)
      (centreRowE Y * (centreRowE Y)ᴴ)
    have c := congrArg (fun (X : Matrix (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))
      (Fine.wordTy (YB) ((CBaseY) (HostY).obj)) ℂ) => HMul.hMul (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ X)
          p.symm
    kernel_exact a5.trans (c.trans r)
  have hE : ∀ a b k, ∑ c, passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a c * (cellRowE Y
      (Y.jCutWordCode Dm n h hs).embR hw) (c, b) k =
      (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw) (a, b) k := by
    intro a b k
    have e := jWordCode_pin_fix_left Y (Y.jCutWordCode Dm n h hs) hw a b k
    rw [(cellPtRead Y).passCut_eq_passageBlock (cellPairPassMat_checkerboard Y (XW))] at e
    exact e
  have hc₁ : (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * wireLegRows Y (wireLegFirst Y) =
      (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * ComplexRecordData.unitInSecond (pairStateBlock Y
          (hostWireUnit Y)) := by
    ext k w
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact pinRead_rightUnitLeg_compressed Y (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw) hE k w
  have hc₂ : (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * wireLegRows Y (wireLegSecond Y) =
      (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * ComplexRecordData.unitInFirst (pairStateBlock Y
          (hostWireUnit Y)) := by
    have e := pinRead_leftUnitLeg_id Y
    exact congrArg ((cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw)ᴴ * ·) e
  exact pinRows_of_cuts (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw) (Y.cutRowsR Dm n h) (wireLegRows Y (wireLegFirst Y))
    (wireLegRows Y (wireLegSecond Y)) (ComplexRecordData.unitInSecond (pairStateBlock Y (hostWireUnit Y)))
    (ComplexRecordData.unitInFirst (pairStateBlock Y (hostWireUnit Y))) (pzRows Y) (vacRowIncl Y) (centreRowE Y)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) (Y.cutRows_absorb Dm n h hs hw) hPv
        hcut₁ hcut₂ hG₁ hG₂ hc₁ hc₂

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
