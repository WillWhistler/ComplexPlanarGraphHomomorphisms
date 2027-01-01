module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutStandard
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeStandard
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison code on the cut range reads with the standard norm (Lemma 15.17)

See Lemma 15.17.

`RNatCell.jCutWordCode_standard`: at the cell, for an end-cut map read from block units of a fine cut of the
conjugate-mirror datum, **the code on the cut range reads with the standard norm**, `‖b η₀‖² = tr E`: the flat trace of
the projection on the two host letters is that of `u^* u` for the unit `u = b u₀` (`cellJCutFrob_trace_unitOf`), and
a code with this flat equality reads with the standard norm (`cellWordCode_standard`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

section BimGram

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The flat trace of the Gram of a multiple of a state** is the squared modulus times that of the state. -/
theorem trace_bimMat_gram_smul {M : BimCat F} (s : ℂ) (x : 𝟙_ (BimCat F) ⟶ M) :
    (BimCat.mat ((BimCat.bimMonoidalDagger (F := F)).adjoint (s • x) ≫ (s • x))).trace =
      (starRingEnd ℂ) s * s * (BimCat.mat ((BimCat.bimMonoidalDagger (F := F)).adjoint x ≫ x)).trace := by
  show (BimCat.mat (BimCat.adj (s • x) ≫ (s • x))).trace = (starRingEnd ℂ) s * s * (BimCat.mat (BimCat.adj x ≫ x)).trace
  rw [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_smul, BimCat.mat_comp, BimCat.mat_adj, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rfl

end BimGram

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.CTY Notation.CRY Notation.InclY Notation.EDagY Notation.PLiftY
  Notation.PairW SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ Notation.AWY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- **The comparison code on the cut range reads with the standard norm** (Lemma 15.17): `‖b η₀‖² = tr E` for the
code `jCutWordCode` on the word of the two host letters, when the end-cut map is read from block units of a fine cut
of the conjugate-mirror datum with the readings of the vacuum and of the cable. -/
theorem jCutWordCode_standard
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (c : Fine.FineCut Y.d.conjMirror) {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (hr : CellEndCutReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c Dm Dw Dc)
    (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
    (hcab : CellJCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer c) :
    (((Y.jCutWordCode Dm n h hs).b • (Y.jCutWordCode Dm n h hs).reads.η₀)ᴴ *
        ((Y.jCutWordCode Dm n h hs).b • (Y.jCutWordCode Dm n h hs).reads.η₀)) () () =
      (Y.jCutWordCode Dm n h hs).reads.E.trace := by
  have hT := cellJCutFrob_trace_unitOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c
        hr hv hcab
    h.1 h.2.1
  have hT' : (BimCat.mat (Y.jCutFrob Dm n h).e.hom).trace =
      (BimCat.mat ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Y.jCutFrob Dm n h).unit.hom ≫ (Y.jCutFrob Dm n h).unit.hom)).trace := hT
  have hu : (Y.jCutFrob Dm n h).unit.hom = (Y.jScale n)⁻¹ • (Y.jCutUnit₀ Dm n h).hom.hom :=
    congrArg (fun f => f.hom.hom) (Y.jCutCode_unit Dm n h)
  have e1 := congrArg (fun z => (BimCat.mat ((BimCat.bimMonoidalDagger
    (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint z ≫ z)).trace) hu
  have e2 := trace_bimMat_gram_smul (Y.jScale n)⁻¹ (Y.jCutUnit₀ Dm n h).hom.hom
  refine cellWordCode_standard Y (Y.jCutWordCode Dm n h hs) ?_
  exact e2.symm.trans (e1.symm.trans hT'.symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
