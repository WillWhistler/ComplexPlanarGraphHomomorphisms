module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbes
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The identities of the probes and of the vacuum lifts of a cell carried to a position pair (Section 14)

Lemma 15.17 (the transported `X^c` at the position pair `c`), Section 15
(the slot action carries the probes and lifts at one slot to those at the image slot), Lemma 13.27 (`α_g` moving
factor `i` to `g_s(i)` is a unitary automorphism; the cables intertwine it).

At the cell of a support pair (`RNatCell`), the probe and the vacuum lift of side `b` of the cell carried to the
position pair `c` are the probe and the vacuum lift of all the shores at the shore `cellShoreF c b`
(`copyWordAt_probe`, `copyWordAt_vac`):

* `copyTransport_probe_twistLF`, `copyTransport_probe_twistRF`: a slot action carrying the slot of one left (mirror)
  shore to that of a second conjugates the transport of the identity of the first probe into that of the second;
  `copyTransport_probe_twistLF'`, `copyTransport_probe_twistRF'`: the same read on the coordinates of the cell;
* `carriedAt_id_probe`: **the identity of a probe of the cell is carried to every position pair**;
* `VacRealTwist g k k'`: a twisted unitary of the ranges of the vacuum lifts at the shores `k`, `k'` intertwines their
  realizations through the twisted unitary of `Wᵛ W Wᵛ W`; from it, `copyTransport_vac_twist` and
  `carriedAt_id_vac`: **the identity of a vacuum lift of the cell is carried to `c`**;
* `carriedAt_id_letter`: every letter of the cell, under `VacRealTwist` at the two vacuum lifts.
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
  Notation.UcY Notation.FmY

/-- The probe of all the shores at the shore `k`, as a word over the alphabet of all the shores. -/
abbrev copyProbe (k : Fin (FmY).hR ⊕ Fin (FmY).hL) : Detectors.Alpha.AWords (FObjY) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inl k))

/-- The shore of side `b` of the position pair `c`, indexed as the shores of the family. -/
def cellShoreF (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (b : Bool) : Fin (FmY).hR ⊕ Fin (FmY).hL :=
  cellLiftSide Y.M Y.O c b

/-- A probe of the cell carried to a position pair is the probe of the shore of the pair. -/
theorem copyWordAt_probe (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool) :
    copyWordAt Y c (FreeMonoidalCategory.of (Sum.inr (Sum.inl b))) = copyProbe Y (cellShoreF Y c b) :=
  rfl

/-- **The slot action on the transports of the identities of two probes of the left shores.** -/
theorem copyTransport_probe_twistLF (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (j j' : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hgj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true j) = Y.M.outerFamily.slotAt Y.O.sort true j')
    (k k' : Fin (FmY).hR ⊕ Fin (FmY).hL)
    (hk : k = .inl j) (hk' : k' = .inl j') :
    copyTransport Y (𝟙 (copyProbe Y k')) =
      (kronConj (Y.O.res.α g)
        (copyTransport Y (𝟙 (copyProbe Y k))) :
        Matrix (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyProbe Y k)))
          (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyProbe Y k))) ℂ) := by
  have h_vv : (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) * (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
  have hR := famRealTwistL Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw h_vv
    (cellPair₀ Y) g j j' hgj k k' hk hk'
  have hJ := famCellWord_twist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw h_vv (cellPair₀ Y) g [true, false, true, false]
  have hP := BimCat.TwistIso.rangeProj_conj _ _ (BimCat.TwistIso.comp_incl_comm _ _ _ hJ hR)
  have hP' : (Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) h_vv g (PcY)
        (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
          (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
            (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
            (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
            (cpass_whole Y.O.res Y.M.DR)))
        ((FBWY) ((FExtY).wordObj [true, false, true, false]))).U *
      BimCat.mat (BimCat.bimMonoidalDagger.adjoint (((FUnitY) k).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        (((FUnitY) k).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false]))) *
      (Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) h_vv g (PcY)
        (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
          (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
            (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
            (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
            (cpass_whole Y.O.res Y.M.DR)))
        ((FBWY) ((FExtY).wordObj [true, false, true, false]))).Uᴴ =
      BimCat.mat (BimCat.bimMonoidalDagger.adjoint (((FUnitY) k').toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        (((FUnitY) k').toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false]))) := hP
  have h1 : ∀ k₁ : Fin (FmY).hR ⊕ Fin (FmY).hL,
      (ReadWords.extHom (fun a => ((FRngY) a).j)
        ((FAlphY).realize (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _
          (FreeMonoidalCategory.of (Sum.inr (Sum.inl k₁)))).hom)).hom =
      BimCat.bimMonoidalDagger.adjoint (((FUnitY) k₁).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        (((FUnitY) k₁).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) :=
    fun k₁ => bim_rangeProj_comp _ _
  have hψ := (congrArg BimCat.mat (h1 k')).trans (hP'.symm.trans
    (congrArg (fun N => _ * N * _) (congrArg BimCat.mat (h1 k)).symm))
  have key := Fine.twist_wordTransport (R := Y.O.res) h_vv g
    (φ := ReadWords.extHom (fun a => ((FRngY) a).j)
      ((FAlphY).realize (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _
          (FreeMonoidalCategory.of (Sum.inr (Sum.inl k)))).hom))
    (ψ := ReadWords.extHom (fun a => ((FRngY) a).j)
      ((FAlphY).realize (U := FreeMonoidalCategory.of (Sum.inr (Sum.inl k')))
        (V := FreeMonoidalCategory.of (Sum.inr (Sum.inl k')))
        (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ (FreeMonoidalCategory.of (Sum.inr (Sum.inl k')))).hom))
    (OpenedCarrierData.isBimMat_mat _) (OpenedCarrierData.cmpHom_mat _).symm
    hψ
  exact (congrArg BimCat.mat key).trans (wmat_cmpHom_whole _ _)


/-- **The slot action on the transports of the identities of two probes of the mirror shores.** -/
theorem copyTransport_probe_twistRF (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (l l' : Fin (Y.M.outerFamily.slotCount Y.O.sort false))
    (hgl : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false l) = Y.M.outerFamily.slotAt Y.O.sort false l')
    (k k' : Fin (FmY).hR ⊕ Fin (FmY).hL)
    (hk : k = .inr l) (hk' : k' = .inr l') :
    copyTransport Y (𝟙 (copyProbe Y k')) =
      (kronConj (Y.O.res.α g)
        (copyTransport Y (𝟙 (copyProbe Y k))) :
        Matrix (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyProbe Y k)))
          (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyProbe Y k))) ℂ) := by
  have h_vv : (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) * (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
  have hR := famRealTwistR Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw h_vv
    (cellPair₀ Y) g l l' hgl k k' hk hk'
  have hJ := famCellWord_twist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw h_vv (cellPair₀ Y) g [true, false, true, false]
  have hP := BimCat.TwistIso.rangeProj_conj _ _ (BimCat.TwistIso.comp_incl_comm _ _ _ hJ hR)
  have hP' : (Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) h_vv g (PcY)
        (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
          (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
            (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
            (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
            (cpass_whole Y.O.res Y.M.DR)))
        ((FBWY) ((FExtY).wordObj [true, false, true, false]))).U *
      BimCat.mat (BimCat.bimMonoidalDagger.adjoint (((FUnitY) k).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        (((FUnitY) k).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false]))) *
      (Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) h_vv g (PcY)
        (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
          (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
            (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
            (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
            (cpass_whole Y.O.res Y.M.DR)))
        ((FBWY) ((FExtY).wordObj [true, false, true, false]))).Uᴴ =
      BimCat.mat (BimCat.bimMonoidalDagger.adjoint (((FUnitY) k').toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        (((FUnitY) k').toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false]))) := hP
  have h1 : ∀ k₁ : Fin (FmY).hR ⊕ Fin (FmY).hL,
      (ReadWords.extHom (fun a => ((FRngY) a).j)
        ((FAlphY).realize (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _
          (FreeMonoidalCategory.of (Sum.inr (Sum.inl k₁)))).hom)).hom =
      BimCat.bimMonoidalDagger.adjoint (((FUnitY) k₁).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        (((FUnitY) k₁).toReal.incl.hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) :=
    fun k₁ => bim_rangeProj_comp _ _
  have hψ := (congrArg BimCat.mat (h1 k')).trans (hP'.symm.trans
    (congrArg (fun N => _ * N * _) (congrArg BimCat.mat (h1 k)).symm))
  have key := Fine.twist_wordTransport (R := Y.O.res) h_vv g
    (φ := ReadWords.extHom (fun a => ((FRngY) a).j)
      ((FAlphY).realize (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _
          (FreeMonoidalCategory.of (Sum.inr (Sum.inl k)))).hom))
    (ψ := ReadWords.extHom (fun a => ((FRngY) a).j)
      ((FAlphY).realize (U := FreeMonoidalCategory.of (Sum.inr (Sum.inl k')))
        (V := FreeMonoidalCategory.of (Sum.inr (Sum.inl k')))
        (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ (FreeMonoidalCategory.of (Sum.inr (Sum.inl k')))).hom))
    (OpenedCarrierData.isBimMat_mat _) (OpenedCarrierData.cmpHom_mat _).symm
    hψ
  exact (congrArg BimCat.mat key).trans (wmat_cmpHom_whole _ _)

/-- A matrix equal, through an equality of coordinate types, to the slot conjugate of a second matrix, read on common
coordinates: the conjugation commutes with the reading. -/
theorem kronConj_cast_heq {X W W' T : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype T]
    [DecidableEq T] (α : Matrix X X ℂ) (hW : W = T) (hW' : W' = T)
    (M' : Matrix (X × W') (X × W') ℂ) (M : Matrix (X × W) (X × W) ℂ) (hMM : HEq M' (kronConj α M)) :
    M'.submatrix ((Equiv.refl X).prodCongr (Equiv.cast hW').symm) ((Equiv.refl X).prodCongr (Equiv.cast hW').symm) =
      kronConj α (M.submatrix ((Equiv.refl X).prodCongr (Equiv.cast hW).symm)
        ((Equiv.refl X).prodCongr (Equiv.cast hW).symm)) := by
  subst hW hW'
  cases eq_of_heq hMM
  convert kronConj_submatrix_words α _ _ M

/-- **The base word of a probe of all the shores is that of a probe of the cell.** -/
theorem copyBase_probeF (k : Fin (FmY).hR ⊕ Fin (FmY).hL) (b : Bool) :
    copyBase Y (copyProbe Y k) = (CBaseY) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b))) :=
  copyBase_probe Y k b

/-- The coordinates of the base word of a probe of all the shores are those of a probe of the cell. -/
abbrev probeBaseEquivF (k : Fin (FmY).hR ⊕ Fin (FmY).hL) (b : Bool) :
    Fine.wordTy (YB) (copyBase Y (copyProbe Y k)) ≃
      Fine.wordTy (YB) ((CBaseY) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)))) :=
  Equiv.cast (congrArg (Fine.wordTy (YB)) (copyBase_probeF Y k b))

/-- **The slot action on the transports of the identities of two probes of the left shores**, read on the coordinates
of the base word of a probe of the cell. -/
theorem copyTransport_probe_twistLF' (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (j j' : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hgj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true j) = Y.M.outerFamily.slotAt Y.O.sort true j')
    (k k' : Fin (FmY).hR ⊕ Fin (FmY).hL) (hk : k = .inl j) (hk' : k' = .inl j') (b : Bool) :
    (copyTransport Y (𝟙 (copyProbe Y k'))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k' b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k' b).symm) =
      kronConj (Y.O.res.α g) ((copyTransport Y (𝟙 (copyProbe Y k))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k b).symm)) := by
  have h := copyTransport_probe_twistLF Y g j j' hgj k k' hk hk'
  have h2 := heq_of_eq h
  have h3 := kronConj_cast_heq (Y.O.res.α g) (congrArg (Fine.wordTy (YB)) (copyBase_probeF Y k b))
    (congrArg (Fine.wordTy (YB)) (copyBase_probeF Y k' b)) _ _ h2
  exact h3

/-- **The slot action on the transports of the identities of two probes of the mirror shores**, read on the
coordinates of the base word of a probe of the cell. -/
theorem copyTransport_probe_twistRF' (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (l l' : Fin (Y.M.outerFamily.slotCount Y.O.sort false))
    (hgl : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false l) = Y.M.outerFamily.slotAt Y.O.sort false l')
    (k k' : Fin (FmY).hR ⊕ Fin (FmY).hL) (hk : k = .inr l) (hk' : k' = .inr l') (b : Bool) :
    (copyTransport Y (𝟙 (copyProbe Y k'))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k' b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k' b).symm) =
      kronConj (Y.O.res.α g) ((copyTransport Y (𝟙 (copyProbe Y k))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y k b).symm)) := by
  have h := copyTransport_probe_twistRF Y g l l' hgl k k' hk hk'
  have h2 := heq_of_eq h
  have h3 := kronConj_cast_heq (Y.O.res.α g) (congrArg (Fine.wordTy (YB)) (copyBase_probeF Y k b))
    (congrArg (Fine.wordTy (YB)) (copyBase_probeF Y k' b)) _ _ h2
  exact h3

/-- Reading the transports of the identities of two words, related by a slot action through two words equal to them,
on common coordinates of their base words. -/
theorem copyId_twist_cast {A A₀ B B₀ : Detectors.Alpha.AWords (FObjY)} (e : A = B) (e₀ : A₀ = B₀)
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) {T : Type} [Fintype T] [DecidableEq T]
    (hB : Fine.wordTy (YB) (copyBase Y B) = T) (hB₀ : Fine.wordTy (YB) (copyBase Y B₀) = T)
    (htw : (copyTransport Y (𝟙 B)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast hB).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast hB).symm) =
      kronConj α ((copyTransport Y (𝟙 B₀)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast hB₀).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast hB₀).symm)))
    (h : Fine.wordTy (YB) (copyBase Y A) = T) (h₀ : Fine.wordTy (YB) (copyBase Y A₀) = T) :
    (copyTransport Y (𝟙 A)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h).symm) =
      kronConj α ((copyTransport Y (𝟙 A₀)).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h₀).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast h₀).symm)) := by
  subst e e₀
  exact htw

/-- The shore of side `false` of a position pair is the left shore at its slot of sort `true`. -/
theorem cellShoreF_false (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) : cellShoreF Y c false = .inl c.2 :=
  rfl

/-- The shore of side `true` of a position pair is the mirror shore at its slot of sort `false`. -/
theorem cellShoreF_true (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) : cellShoreF Y c true = .inr c.1 :=
  rfl

/-- **The slot exchange of a position pair carries the probe of the shore of the cell to the probe of the shore of
the pair**, on the coordinates of the base word of a probe of the cell. -/
theorem copyTransport_probe_exch (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool) :
    (copyTransport Y (𝟙 (copyProbe Y (cellShoreF Y c b)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y (cellShoreF Y c b) b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y (cellShoreF Y c b) b).symm) =
      kronConj (Y.O.res.α (cellExch Y c)) ((copyTransport Y (𝟙 (copyProbe Y (cellShoreF Y (cellPair₀ Y) b)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y (cellShoreF Y (cellPair₀ Y) b) b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (probeBaseEquivF Y (cellShoreF Y (cellPair₀ Y) b) b).symm)) := by
  cases b
  · exact copyTransport_probe_twistLF' Y (cellExch Y c) Y.lastSlotR c.2 (cellExch_slotR Y c)
      (cellShoreF Y (cellPair₀ Y) false) (cellShoreF Y c false) (cellShoreF_false Y _) (cellShoreF_false Y c) false
  · exact copyTransport_probe_twistRF' Y (cellExch Y c) Y.lastSlotL c.1 (cellExch_slotL Y c)
      (cellShoreF Y (cellPair₀ Y) true) (cellShoreF Y c true) (cellShoreF_true Y _) (cellShoreF_true Y c) true

/-- **The identity of a probe of the cell is carried to every position pair** (Lemma 13.27 and Section 15): the slot
exchange of the pair carries the probe of the shore of the cell to the probe of the shore of the pair. -/
theorem carriedAt_id_probe (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool) :
    CarriedAt Y c (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _
        (FreeMonoidalCategory.of (Sum.inr (Sum.inl b))))
      (𝟙 (copyWordAt Y c (FreeMonoidalCategory.of (Sum.inr (Sum.inl b))))) := by
  have htw := copyTransport_probe_exch Y c b
  have p := (carriedAt_pair₀_iff Y _ _).mp (carriedAt_id_pair₀ Y (Sum.inr (Sum.inl b)))
  have q := copyId_twist_cast Y (copyWordAt_probe Y c b) (copyWordAt_probe Y (cellPair₀ Y) b)
    (Y.O.res.α (cellExch Y c)) _ _ htw
    (congrArg (Fine.wordTy (YB)) (copyBase_atPair Y c (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)))))
    (congrArg (Fine.wordTy (YB)) (copyBase_atPair Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)))))
  unfold CarriedAt
  exact q.trans (congrArg (kronConj (Y.O.res.α (cellExch Y c))) p)

set_option hygiene false in
local notation "ERealY" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (pairAct Y.M Y.xfer Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (FmY).toShores.read)

set_option hygiene false in
local notation "VIncY[" k "]" => ((FAlphY).ι (Sum.inr (Sum.inr k))).hom

/-- The unit frame of the reference is an isometry. -/
theorem copy_hVV : (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) * (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)ᴴ = 1 := by
  rw [Matrix.conjTranspose_one, Matrix.mul_one]

/-- The vacuum lift of all the shores at the shore `k`, as a word over the alphabet of all the shores. -/
abbrev copyVac (k : Fin (FmY).hR ⊕ Fin (FmY).hL) : Detectors.Alpha.AWords (FObjY) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inr k))

/-- **The realized vacuum lifts of two shores are intertwined by a slot action** `g`: a twisted unitary of the
ranges of the vacuum lifts carries the realization of the first to that of the second, through the twisted unitary
of their word `Wᵛ W Wᵛ W` (the vacuum part of Section 15 at the shores). -/
def VacRealTwist (g : SlotPerm (S.outer.slotCount Y.O.sort)) (k k' : Fin (FmY).hR ⊕ Fin (FmY).hL) : Prop :=
  ∃ P : BimCat.TwistIso (cornerSlotAut Y.O.res (corner_one Y.O.res) (copy_hVV Y) g)
      (ERealY ((FVacY) k).range) (ERealY ((FVacY) k').range),
    BimCat.TwistIso.Intertwines P (BimCat.wordTwist (FExtY) (FExtY) (famLetterTwist Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (copy_hVV Y)
      (cellPair₀ Y) g) ([true, false, true, false] ++ []))
      (VIncY[k])
      (VIncY[k'])

/-- **The slot action on the transports of the identities of two vacuum lifts of all the shores**, from the
intertwining of their realizations. -/
theorem copyTransport_vac_twist (g : SlotPerm (S.outer.slotCount Y.O.sort)) (k k' : Fin (FmY).hR ⊕ Fin (FmY).hL)
    (hv : VacRealTwist Y g k k') :
    copyTransport Y (𝟙 (copyVac Y k')) = (kronConj (Y.O.res.α g) (copyTransport Y (𝟙 (copyVac Y k))) :
      Matrix (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyVac Y k)))
        (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyVac Y k))) ℂ) := by
  obtain ⟨P, hR⟩ := hv
  have h_vv := copy_hVV Y
  have hJ := famCellWord_twist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw h_vv (cellPair₀ Y) g ([true, false, true, false] ++ [])
  have hP := BimCat.TwistIso.rangeProj_conj _ _ (BimCat.TwistIso.comp_incl_comm _ _ _ hJ hR)
  have hP' : (Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) h_vv g (PcY)
        (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
          (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
            (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
            (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
            (cpass_whole Y.O.res Y.M.DR)))
        ((FBWY) ((FExtY).wordObj ([true, false, true, false] ++ [])))).U *
      BimCat.mat (BimCat.bimMonoidalDagger.adjoint ((VIncY[k]) ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj ([true, false, true, false] ++ []))) ≫
        ((VIncY[k]) ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj ([true, false, true, false] ++ [])))) *
      (Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) h_vv g (PcY)
        (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
          (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
            (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
            (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
            (cpass_whole Y.O.res Y.M.DR)))
        ((FBWY) ((FExtY).wordObj ([true, false, true, false] ++ [])))).Uᴴ =
      BimCat.mat (BimCat.bimMonoidalDagger.adjoint ((VIncY[k']) ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj ([true, false, true, false] ++ []))) ≫
        ((VIncY[k']) ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj ([true, false, true, false] ++ [])))) := hP
  have h1 : ∀ k₁ : Fin (FmY).hR ⊕ Fin (FmY).hL,
      (ReadWords.extHom (fun a => ((FRngY) a).j)
        ((FAlphY).realize (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _
          (copyVac Y k₁)).hom)).hom =
      BimCat.bimMonoidalDagger.adjoint ((VIncY[k₁]) ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj ([true, false, true, false] ++ []))) ≫
        ((VIncY[k₁]) ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj ([true, false, true, false] ++ []))) :=
    fun k₁ => bim_rangeProj_comp _ _
  have hψ := (congrArg BimCat.mat (h1 k')).trans (hP'.symm.trans
    (congrArg (fun N => _ * N * _) (congrArg BimCat.mat (h1 k)).symm))
  have key := Fine.twist_wordTransport (R := Y.O.res) h_vv g
    (φ := ReadWords.extHom (fun a => ((FRngY) a).j)
      ((FAlphY).realize (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _
          (copyVac Y k)).hom))
    (ψ := ReadWords.extHom (fun a => ((FRngY) a).j)
      ((FAlphY).realize (U := copyVac Y k')
        (V := copyVac Y k')
        (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ (copyVac Y k')).hom))
    (OpenedCarrierData.isBimMat_mat _) (OpenedCarrierData.cmpHom_mat _).symm
    hψ
  have e1 := congrArg BimCat.mat key
  have e2 := e1.trans (wmat_cmpHom_whole _ _)
  exact (e2.trans rfl : _)


/-- **The base word of a vacuum lift of all the shores is that of a vacuum lift of the cell.** -/
theorem copyBase_vacF (k : Fin (FmY).hR ⊕ Fin (FmY).hL) (b : Bool) :
    copyBase Y (copyVac Y k) = (CBaseY) (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))) :=
  (congrArg (fun T => (FBWY) ((FExtY).wordObj T)) (copyAlph_word_lift Y k)).trans
    ((copy_wordObj_base Y _).trans
      (congrArg (fun T => (BWY) ((ExtCY).wordObj T)) (cellAlph_word_lift Y b)).symm)

/-- The coordinates of the base word of a vacuum lift of all the shores are those of a vacuum lift of the cell. -/
abbrev vacBaseEquivF (k : Fin (FmY).hR ⊕ Fin (FmY).hL) (b : Bool) :
    Fine.wordTy (YB) (copyBase Y (copyVac Y k)) ≃
      Fine.wordTy (YB) ((CBaseY) (FreeMonoidalCategory.of (Sum.inr (Sum.inr b)))) :=
  Equiv.cast (congrArg (Fine.wordTy (YB)) (copyBase_vacF Y k b))

/-- **The slot action on the transports of the identities of two vacuum lifts of all the shores**, read on the
coordinates of the base word of a vacuum lift of the cell. -/
theorem copyTransport_vac_twist' (g : SlotPerm (S.outer.slotCount Y.O.sort)) (k k' : Fin (FmY).hR ⊕ Fin (FmY).hL)
    (hv : VacRealTwist Y g k k') (b : Bool) :
    (copyTransport Y (𝟙 (copyVac Y k'))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (vacBaseEquivF Y k' b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (vacBaseEquivF Y k' b).symm) =
      kronConj (Y.O.res.α g) ((copyTransport Y (𝟙 (copyVac Y k))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (vacBaseEquivF Y k b).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (vacBaseEquivF Y k b).symm)) := by
  have h := copyTransport_vac_twist Y g k k' hv
  have h2 := heq_of_eq h
  have h3 := kronConj_cast_heq (Y.O.res.α g) (congrArg (Fine.wordTy (YB)) (copyBase_vacF Y k b))
    (congrArg (Fine.wordTy (YB)) (copyBase_vacF Y k' b)) _ _ h2
  exact h3

/-- A vacuum lift of the cell carried to a position pair is the vacuum lift of the shore of the pair. -/
theorem copyWordAt_vac (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool) :
    copyWordAt Y c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))) = copyVac Y (cellShoreF Y c b) :=
  rfl

/-- **The identity of a vacuum lift of the cell is carried to the position pair `c`** (Lemma 13.27 and Section 15), when
the slot exchange of `c` intertwines the realized vacuum lifts of the shore of the cell and of the shore of `c`. -/
theorem carriedAt_id_vac (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool)
    (hv : VacRealTwist Y (cellExch Y c) (cellShoreF Y (cellPair₀ Y) b) (cellShoreF Y c b)) :
    CarriedAt Y c (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _
        (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))))
      (𝟙 (copyWordAt Y c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))))) := by
  have htw := copyTransport_vac_twist' Y (cellExch Y c) _ _ hv b
  have p := (carriedAt_pair₀_iff Y _ _).mp (carriedAt_id_pair₀ Y (Sum.inr (Sum.inr b)))
  have q := copyId_twist_cast Y (copyWordAt_vac Y c b) (copyWordAt_vac Y (cellPair₀ Y) b)
    (Y.O.res.α (cellExch Y c)) _ _ htw
    (congrArg (Fine.wordTy (YB)) (copyBase_atPair Y c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b)))))
    (congrArg (Fine.wordTy (YB)) (copyBase_atPair Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr b)))))
  unfold CarriedAt
  exact q.trans (congrArg (kronConj (Y.O.res.α (cellExch Y c))) p)

/-- **Every letter of the cell is carried to the position pair `c`** (Lemma 15.17), when the slot exchange of `c`
intertwines the realized vacuum lifts of the shores of the cell and of `c`. -/
theorem carriedAt_id_letter (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hv : ∀ b, VacRealTwist Y (cellExch Y c) (cellShoreF Y (cellPair₀ Y) b) (cellShoreF Y c b))
    (l : Bool ⊕ (Bool ⊕ Bool)) :
    CarriedAt Y c (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of l))
      (𝟙 (copyWordAt Y c (FreeMonoidalCategory.of l))) := by
  rcases l with b | b | b
  · exact carriedAt_id_wire Y c b
  · exact carriedAt_id_probe Y c b
  · exact carriedAt_id_vac Y c b (hv b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
