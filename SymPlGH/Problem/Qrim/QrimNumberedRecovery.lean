module

public import SymPlGH.Problem.Qrim.QrimCompiledValue
public import SymPlGH.Problem.Qrim.QrimNumberedPayment
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import PlanarHom.MixedTotalEvaluation

/-!
# Normalize the actual planar Q-rim query

Both powers are computed from the same issued contact words. The
value after division is the mixed tagged language on the original
vertices and original binary/unary occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph
open PlanarHom.FixedGadgetNetwork PlanarHom.HomogeneousSourceOrientation
open SymPlGH.TypedPendant
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured
open scoped Classical Matrix BigOperators


/-- Multiply the issued oracle response by the reciprocal of the
two exact measured price powers. -/
def numberedPaidQrimRecoveryProgram (F : ExactFieldPresentation) (crossing width : F.Kˣ)
    (returnLabel : ℕ) :
    Program ((MixedCode × List Bool) × F.K) F.K
      (prodBitEncoding qrimMixedRowsBits F.toValueCodecPresentation.bitEncoding)
      F.toValueCodecPresentation.bitEncoding :=
  let fields := F.toValueCodecPresentation
  let input := projectFirst qrimMixedRowsBits fields.bitEncoding
  let value := projectSecond qrimMixedRowsBits fields.bitEncoding
  let correction := (numberedPaidQrimCorrectionProgram F crossing width returnLabel).comp input
  fields.multiplicationProgram.comp (correction.fanout value)

theorem numberedPaidQrimRecoveryProgram_run (F : ExactFieldPresentation) (crossing width : F.Kˣ)
    (returnLabel : ℕ) (g : MixedCode) (sides : List Bool) (answer : F.K) :
    let printed := numberedQrimVerticesProgram.run
      (numberedQrimContactRowsProgram.run ((numberedQrimMixedInputProgram returnLabel).run (g,sides)))
    (numberedPaidQrimRecoveryProgram F crossing width returnLabel).run ((g,sides),answer) =
      (((crossing : F.K)^printed.1.1.length) * ((width : F.K)^printed.2.length))⁻¹ * answer := by
  intro printed
  change (numberedPaidQrimCorrectionProgram F crossing width returnLabel).run (g,sides) * answer = _
  rw [numberedPaidQrimCorrectionProgram_run]

variable {l r b domains : ℕ} {F : ExactFieldPresentation} {Q : Type} [Fintype Q]
local notation "Colour" => Fin (l+r)
local notation "Domain" => crossDomains l r

/-- One exact priced planar reduction on the actual input marks and
original rotation. The two local field identities use the genuine
paid P and Q carriers on this same bank. -/
theorem numberedPaidQrimQueryProgram_recovers
    (g : MixedCode) (plane : g.PlanarValid b (domains+2))
    (connected : (GraphComponentCode.support g).Connected) (edgeful : 0 < g.edges.length)
    (sides : List Bool)
    (M : Fin b → Matrix Colour Colour F.K) (U : Fin (domains+2) → Colour → F.K)
    (domain : ∀ t c, U (Fin.natAdd domains t) c = if nativeColourTag c = t then 1 else 0)
    (cross maskP maskQ paidP oldReturn : Fin b) (tag : Fin 2) (h : ℕ) (price width : F.Kˣ)
    (normalized : ∀ a b : Domain tag, M paidP a.val b.val = M maskP a.val b.val / (width : F.K))
    (rowSymmetric : ∀ a b : Domain tag, M maskP a.val b.val = M maskP b.val a.val)
    (paid : ∀ (a : Domain tag) (i : Domain (1-tag)) (b : Domain tag) (j : Domain (1-tag)),
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross maskP maskQ h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
        (price : F.K) * M maskP a.val b.val * M maskQ i.val j.val)
    (left :
      let P : Matrix (Domain tag) (Domain tag) F.K := fun a b => M maskP a.val b.val / (width : F.K)
      let R : Matrix (Domain tag) (Domain tag) F.K := fun a b => M oldReturn a.val b.val
      P * R = R)
    (right :
      let P : Matrix (Domain tag) (Domain tag) F.K := fun a b => M maskP a.val b.val / (width : F.K)
      let R : Matrix (Domain tag) (Domain tag) F.K := fun a b => M oldReturn a.val b.val
      R * P = R)
    (qTag : Colour → Q) (qWidth : ℕ) (positive : 0 < qWidth)
    (uniform : ∀ i : Domain (1-tag), Nat.card {j : Domain (1-tag) // qTag j.val = qTag i.val} = qWidth)
    (mask : ∀ i j : Domain (1-tag), M maskQ i.val j.val = if qTag i.val = qTag j.val then 1 else 0)
    (marks : QrimPlacedRows.HasOriginalQrimMarks (fun v : Fin g.vertices => sides.getD v.val false) tag domains)
    (root : Fin g.vertices) (rootColumn : sides.getD root.val false = true)
    (rowEdge : ∀ e ∈ qrimMixedReturnOccurrences oldReturn.val g,
      sides.getD ((g.toMultiGraph plane.1).src e).val false = false ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = false)
    (crossEdge : ∀ e ∉ qrimMixedReturnOccurrences oldReturn.val g,
      (sides.getD ((g.toMultiGraph plane.1).src e).val false = false ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = true) ∨
      (sides.getD ((g.toMultiGraph plane.1).src e).val false = true ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = false)) :
    let query := (numberedPaidQrimQueryProgram cross maskP maskQ paidP tag h domains oldReturn.val).run (g,sides)
    let size : F.Kˣ := by
      letI : CharZero F.K := F.charZero
      exact Units.mk0 (qWidth : F.K) (Nat.cast_ne_zero.mpr positive.ne')
    query.PlanarValid b (domains+2) ∧
      (numberedPaidQrimRecoveryProgram F (price*width) size oldReturn.val).run
        ((g,sides),MixedCode.totalEvaluation M U (fun _ => 1) query) =
        qTaggedMixedValue (g.toMultiGraph plane.1) (fun v => sides.getD v.val false) qTag
          (fun e x y => M (QrimPlacedRows.originalPlacedBinaryLabel plane.1 e) x y)
              (qrimOriginalUnaryWeight g plane.1 U) := by
  intro query size
  obtain ⟨D,A,C,_,component,read⟩ := exists_numberedQrimDrawing_ofMixedCode g plane connected edgeful
    oldReturn.val sides h rowEdge crossEdge
  have legal := numberedPaidQrimQueryProgram_planar g plane connected edgeful cross maskP maskQ paidP tag h
    oldReturn.val sides rowEdge crossEdge
  refine ⟨legal,?_⟩
  let input := (numberedQrimMixedInputProgram oldReturn.val).run (g,sides)
  have bearing (e : Fin g.edges.length) (live : e ∈ qrimMixedReturnOccurrences oldReturn.val g) :
      QrimPlacedRows.originalPlacedBinaryLabel plane.1 e = oldReturn := by
    apply Fin.ext
    exact (Finset.mem_filter.mp live).2
  have emitted : query = compile [qrimCrossingTemplate cross maskP maskQ tag h domains]
      ((numberedQrimNetworkProgram paidP.val maskQ.val tag domains).run (g,numberedQrimContactRowsProgram.run input)) :=
    numberedPaidQrimQueryProgram_run cross maskP maskQ paidP tag h domains oldReturn.val g sides
  have scalar := C.actualQrimCompile_value input component read M U domain cross maskP maskQ paidP oldReturn tag h
    (price : F.K) (width : F.K) width.ne_zero normalized rowSymmetric paid left right bearing qTag qWidth uniform mask
    marks (connectedMixedCode_componentSetoid g plane.1 connected) root rootColumn
  dsimp only at scalar
  have actual :
      MixedCode.totalEvaluation M U (fun _ => 1) query =
        ((price : F.K) * (width : F.K))^(numberedQrimVerticesProgram.run
            (numberedQrimContactRowsProgram.run input)).1.1.length *
          (qWidth : F.K)^(numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).2.length *
          qTaggedMixedValue (g.toMultiGraph plane.1) (fun v => sides.getD v.val false) qTag
            (fun e x y => M (QrimPlacedRows.originalPlacedBinaryLabel plane.1 e) x y)
                (qrimOriginalUnaryWeight g plane.1 U) := by
    have fit : (compile [qrimCrossingTemplate cross maskP maskQ tag h domains]
        ((numberedQrimNetworkProgram paidP.val maskQ.val tag domains).run
          (g,numberedQrimContactRowsProgram.run input))).Valid b (domains+2) := emitted ▸ legal.1
    rw [emitted,MixedCode.totalEvaluation_valid _ _ _ _ fit]
    simpa only [MixedCode.evaluate,Finset.prod_const_one,one_mul,factor] using scalar
  rw [numberedPaidQrimRecoveryProgram_run,actual]
  have nonzero : ((price : F.K) * (width : F.K))^(numberedQrimVerticesProgram.run
      (numberedQrimContactRowsProgram.run input)).1.1.length *
      (qWidth : F.K)^(numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).2.length ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero price.ne_zero width.ne_zero))
        (pow_ne_zero _ (show (qWidth : F.K) ≠ 0 from size.ne_zero))
  have sizeRead : (size : F.K) = (qWidth : F.K) := rfl
  simp only [Units.val_mul,sizeRead]
  exact inv_mul_cancel_left₀ nonzero _

end SymPlGH.TwoSorted
