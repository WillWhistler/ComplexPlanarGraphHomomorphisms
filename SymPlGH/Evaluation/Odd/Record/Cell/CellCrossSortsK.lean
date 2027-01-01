module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandRightRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandAdjWire
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The strand passage at a position pair on the code is the cable of the cell (hK of the carried-code comparison)
(Lemma 15.17)

See Lemma 15.17.

* `coreR_subst`: the adjoint of the transported physical cable through a realization list, read through coordinates
  of the list, depends only on the list;
* `carriedAt_pair₀_read`: a map carried to the pair of the cell, read through any spelling of its copy objects;
* `core_read_change`: the read adjoint cable at a pair depends only on the realization list of the cell word;
* `strandAdj_wire_read`: at the pair of the cell, the read transported adjoint passage of the copy strand through
  the copy of a word in the wire is the read transported adjoint strand passage of the cell;
* `strandK_core`: at a pair `d`, on the slot conjugate of the transported image of an endomorphism of the cell word
  beside the transported identity of the lift moved past the word, the strand passage is the adjoint cable;
* `core_wire`: on a word in the wire the adjoint cable is the transported adjoint passage;
* `strandK_cable`: **hK of the carried-code comparison**: the strand passage at `d` on the code is the adjoint strand
  passage of the cell through the word in the wire of the realization list of the code, read through the cast of
  coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY Notation.FmY Notation.ULY Notation.BTY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.FFamY Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord
  Notation.crLetter Notation.LFX Notation.QFX Notation.LCX Notation.QCX Notation.PFL Notation.XC Notation.FWT_LWX_etc

set_option maxHeartbeats 800000 in
/-- **The adjoint of the transported cable through a realization list, read through coordinates of the list,
depends only on the list**: equal lists with compatible coordinates give the same reading. -/
theorem coreR_subst (x : Bool) {r r' : List Bool} (h : r = r') {Wt Wt' : Type} (e : FWT r ≃ Wt)
    (e' : FWT r' ≃ Wt') (τ : Wt ≃ Wt') (hτ : ∀ z, τ (e z) = e' (cast (congrArg (fun T => FWT T) h) z)) :
    ((CER x r)ᴴ).submatrix (ROWR x r e) (COLR x r e) =
      (((CER x r')ᴴ).submatrix (ROWR x r' e') (COLR x r' e')).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl XC).prodCongr τ))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (τ.prodCongr (Equiv.refl XC))) := by
  subst h
  have key : ∀ z, e'.symm (τ z) = e.symm z := fun z =>
    (congrArg (fun y => e'.symm (τ y)) (e.apply_symm_apply z)).symm.trans
      ((congrArg e'.symm (hτ (e.symm z))).trans (e'.symm_apply_apply (e.symm z)))
  have hr : ⇑(ROWR x r e) = ⇑(ROWR x r e') ∘
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl XC).prodCongr τ)) :=
    funext fun p => congrArg (fun z => (p.1, ((FWAY) (LWX x) r).symm ((liftBaseEquiv Y x).symm p.2.1, z)))
      (key p.2.2).symm
  have hc : ⇑(COLR x r e) = ⇑(COLR x r e') ∘
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (τ.prodCongr (Equiv.refl XC))) :=
    funext fun p => congrArg (fun z => (p.1, ((FWAY) r (LWX x)).symm (z, (liftBaseEquiv Y x).symm p.2.2)))
      (key p.2.1).symm
  exact (congrArg₂ (fun f g => ((CER x r)ᴴ).submatrix f g) hr hc).trans (Matrix.submatrix_submatrix _ _ _ _ _).symm


set_option maxHeartbeats 1600000 in
/-- **A map carried to the pair of the cell, read through any spelling of its copy objects**: if `k` is `h` with
its objects respelled, the transport of `k` read through the coordinates of the cell is the transport of `g`. -/
theorem carriedAt_pair₀_read {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {h : UcY[cellPair₀ Y, U] ⟶ UcY[cellPair₀ Y, W]} (hc : CarriedAt Y (cellPair₀ Y) g h) {A B : CopyWords Y}
    (k : A ⟶ B) (hA : UcY[cellPair₀ Y, U] = A) (hB : UcY[cellPair₀ Y, W] = B) (hk : HEq h k) :
    (copyTransport Y k).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) W).symm.trans
          (Equiv.cast (congrArg (fun Z => Fine.wordTy (YB) (copyBase Y Z)) hB))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) U).symm.trans
          (Equiv.cast (congrArg (fun Z => Fine.wordTy (YB) (copyBase Y Z)) hA)))) = (CTY) g := by
  subst hA hB
  cases hk
  exact (carriedAt_pair₀_iff Y g h).mp hc

set_option maxHeartbeats 1600000 in
/-- **The adjoint of the cable read at a pair depends only on the realization list of the word**: for cell words
`w`, `w'` with the same realization list and pairs `d`, `d'`, the readings agree through the cast of coordinates. -/
theorem core_read_change (x : Bool) (d d' : PositionPair S.outer Y.O) (w w' : Detectors.Alpha.AWords (LObjY))
    (h : (AlphY).rword w = (AlphY).rword w') :
    ((copyStrandCore Y x (copyWordAt Y d w))ᴴ).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (copyWordAt Y d w) (liftBaseEquiv Y x) (copyBaseEquiv Y d w))
        (((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr (liftBaseEquiv Y x).symm)).trans
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d w) (copyLiftLetter Y x)).symm)) =
      (((copyStrandCore Y x (copyWordAt Y d' w'))ᴴ).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (copyWordAt Y d' w') (liftBaseEquiv Y x) (copyBaseEquiv Y d' w'))
        (((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d' w').symm.prodCongr (liftBaseEquiv Y x).symm)).trans
          ((Equiv.refl (Fin Y.O.k)).prodCongr
            (copyAppendEquiv Y (copyWordAt Y d' w') (copyLiftLetter Y x)).symm))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl XC).prodCongr
          (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) h))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((BWY)
          ((ExtCY).wordObj T))) h)).prodCongr (Equiv.refl XC))) :=
  coreR_subst Y x ((copy_rword_atPair Y d w).trans (h.trans (copy_rword_atPair Y d' w').symm))
    (copyBaseEquiv Y d w) (copyBaseEquiv Y d' w')
    (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) h))
    (fun z => by simp only [copyBaseEquiv, Equiv.cast_apply, cast_cast])

set_option maxHeartbeats 1600000 in
/-- **At the pair of the cell, the transported adjoint passage of the copy strand through the copy of a word in the
wire, read on the pairs of coordinates, is the transported adjoint strand passage of the cell** read on the pairs of
coordinates of the cell. -/
theorem strandAdj_wire_read (x : Bool) (l : List Bool) :
    (copyTransport Y (copyStrandPassFAdj Y x (copyWordAt Y (cellPair₀ Y) (wireListWord Y l)))).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (copyWordAt Y (cellPair₀ Y) (wireListWord Y l)) (liftBaseEquiv Y x)
          (copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)))
        (((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)).symm.prodCongr
          (liftBaseEquiv Y x).symm)).trans ((Equiv.refl (Fin Y.O.k)).prodCongr
            (copyAppendEquiv Y (copyWordAt Y (cellPair₀ Y) (wireListWord Y l)) (copyLiftLetter Y x)).symm)) =
      ((CTY) (detectorPassAdj (StrandY x) (wireListWord Y l))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (cellLiftLetter Y x) (wireListWord Y l)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (wireListWord Y l) (cellLiftLetter Y x)).symm) := by
  have r := carriedAt_pair₀_read Y (carriedAt_pair₀_strandAdj_wire Y x l)
    (copyStrandPassFAdj Y x (copyWordAt Y (cellPair₀ Y) (wireListWord Y l))) rfl rfl HEq.rfl
  have a1 := copyBaseEquiv_append_coords Y (cellPair₀ Y) (cellLiftLetter Y x) (wireListWord Y l)
  have a2 := copyBaseEquiv_append_coords Y (cellPair₀ Y) (wireListWord Y l) (cellLiftLetter Y x)
  have m := (congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (cellAppendEquiv Y (cellLiftLetter Y x) (wireListWord Y l)).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (wireListWord Y l) (cellLiftLetter Y x)).symm)) r).symm
  have c := congrArg₂ (fun f g => (copyTransport Y
    (copyStrandPassFAdj Y x (copyWordAt Y (cellPair₀ Y) (wireListWord Y l)))).submatrix f g) a1.symm a2.symm
  exact c.trans ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans m.symm)

section CodeLift

variable (x : Bool) (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY))

open scoped Notation.UD_WD_etc Notation.PJX_TDW Notation.AXD

set_option maxHeartbeats 1600000 in
/-- **The strand passage at the pair `d` on the code is the adjoint of the cable** (the K of the carried-code
comparison): on the slot conjugate `A` at `d` of the transported image of an endomorphism of the cell word, beside the
transported identity of the lift moved past the word, the `splitAdj` of the strand passage is the adjoint of the
transported physical cable. -/
theorem strandK_core (e : w ⟶ w) :
    (copyTransport Y (copyStrandPassFAdj Y x UD)).submatrix (ROWSD) (COLSD) *
        ((AXD ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ)) * openWhiskerRight (XC) ((CTY) e) *
          ((AXD)ᴴ ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ))) * (TDW) =
      ((copyStrandCore Y x UD)ᴴ).submatrix (ROWSD) (COLSD) *
        ((AXD ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ)) * openWhiskerRight (XC) ((CTY) e) *
          ((AXD)ᴴ ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ))) * (TDW) := by
  have k := strandAdj_codeLift_K Y x d w _ (rtd_fix_conj Y x d w e)
  exact (Matrix.mul_assoc _ _ _).trans (k.trans (Matrix.mul_assoc _ _ _).symm)

set_option maxHeartbeats 1600000 in
/-- **On a word in the wire the adjoint of the cable is the transported adjoint passage**, read on the pairs of
coordinates: the transported identity of the word is `1` and the cable absorbs the identity of the lift. -/
theorem core_wire (hw : Detectors.Alpha.AllLetters (fun l : Bool ⊕ (Bool ⊕ Bool) => l.isLeft = true) w) :
    ((copyStrandCore Y x UD)ᴴ).submatrix (ROWSD) (COLSD) =
      (copyTransport Y (copyStrandPassFAdj Y x UD)).submatrix (ROWSD) (COLSD) := by
  have h1 := copyTransport_strandPassAdj_core Y x UD
  have hK := (congrArg (fun M => M.submatrix (ROWSD) (COLSD)) h1).trans
    (Matrix.submatrix_mul_equiv ((copyStrandCore Y x UD)ᴴ)
      (copyTransport Y (copyStrandPassFAdj Y x UD ≫ copyStrandPassF Y x UD)) (ROWSD) (COLSD) (COLSD)).symm
  have hs := copyTransport_idTensor_split Y x d w
  have h0 : copyTransport Y (𝟙 UD) = 1 :=
    (congrArg (copyTransportE Y) (((FAlphY).realize_id UD).trans
      ((FAlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _) UD
        (allLetters_cellWordAtPair Y d hw)))).trans (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _))
  have hR1 : Fine.rtensor (copyBase Y (copyLiftLetter Y x)) (copyTransport Y (𝟙 UD)) = 1 :=
    (congrArg (Fine.rtensor (copyBase Y (copyLiftLetter Y x))) h0).trans
      ((Fine.rtensor_eq_rtensorMat _ _).trans Fine.rtensorMat_one)
  have hR : (RTD) = 1 := (congrArg (fun M => M.submatrix (RHOD) (RHOD)) hR1).trans (Matrix.submatrix_one_equiv _)
  have e1 : (TDW) = (TDW) * (RTD) := (Matrix.mul_one _).symm.trans (congrArg (HMul.hMul (TDW)) hR.symm)
  exact (coreAdj_mul_tdw Y x d w).symm.trans
    ((congrArg (HMul.hMul (((copyStrandCore Y x UD)ᴴ).submatrix (ROWSD) (COLSD))) (e1.trans hs.symm)).trans hK.symm)

end CodeLift

set_option hygiene false in
local notation "TAUh" h:max => (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T)))
  (Eq.trans h (Y.rword_wireListWord _).symm)))

set_option hygiene false in
local notation "CBl" x:max l:max h:max => (((CTY) (detectorPassAdj (StrandY x) (wireListWord Y l))).submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (cellLiftLetter Y x) (wireListWord Y l)).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (wireListWord Y l) (cellLiftLetter Y x)).symm)).submatrix
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl XC).prodCongr (TAUh h)))
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUh h).prodCongr (Equiv.refl XC)))

set_option hygiene false in
local notation "UDw" => (copyWordAt Y d w)

set_option hygiene false in
local notation "WDw" => (Fine.wordTy (YB) ((CBaseY) w))

set_option hygiene false in
local notation "RHw" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr
  (liftBaseEquiv Y x).symm)

set_option hygiene false in
local notation "AXw" => (Y.O.res.α (cellExch Y d) ⊗ₖ (1 : Matrix (WDw × XC) (WDw × XC) ℂ)) *
  openWhiskerRight (XC) ((CTY) e) * ((Y.O.res.α (cellExch Y d))ᴴ ⊗ₖ (1 : Matrix (WDw × XC) (WDw × XC) ℂ))

set_option hygiene false in
local notation "TDw" => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y UDw)) Y.O.sort Y.O.res.ι)
  (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix (RHw) (RHw)

set_option maxHeartbeats 1600000 in
/-- **hK of the carried-code comparison**: at a position pair `d`, on the slot conjugate of the transported image of
an endomorphism of a cell word `w` with realization list `l`, beside the transported identity of the lift moved past
the word, the transported adjoint strand passage is the transported adjoint strand passage of the cell through the
word in the wire of `l`, read through the cast of coordinates. -/
theorem strandK_cable (x : Bool) (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY)) (e : w ⟶ w)
    (l : List Bool) (h : (AlphY).rword w = l) :
    (copyTransport Y (copyStrandPassFAdj Y x UDw)).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) UDw (liftBaseEquiv Y x) (copyBaseEquiv Y d w))
        ((RHw).trans ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y UDw (copyLiftLetter Y x)).symm)) *
        (AXw) * (TDw) = (CBl x l h) * (AXw) * (TDw) := by
  have a := strandK_core Y x d w e
  have b := core_read_change Y x d (cellPair₀ Y) w (wireListWord Y l) (h.trans (Y.rword_wireListWord l).symm)
  have cw := core_wire Y x (cellPair₀ Y) (wireListWord Y l) (wireListWord_wire Y l)
  have sw := strandAdj_wire_read Y x l
  have bb := b.trans (congrArg (fun M => M.submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl XC).prodCongr (TAUh h)))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUh h).prodCongr (Equiv.refl XC)))) (cw.trans sw))
  exact a.trans (congrArg (fun M => M * _ * _) bb)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
