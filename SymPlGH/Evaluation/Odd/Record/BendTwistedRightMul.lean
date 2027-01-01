module

public import SymPlGH.Evaluation.Odd.Record.TwistedRightMulComm
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons

/-!
# Twisted right multiplications of the datum with the wire commute with central cuts of the bend datum (Lemma 15.17)

See Section 15.

The bend datum of the fused datum with the wire has the regular product of the datum with the wire, so a right
multiplication of the datum with the wire twisted by a slot move of the bend datum commutes with the left
multiplication by a central element of the bend datum (`ResolvedChargedData.bendWire_twisted_rightMul_comm`, from
`RecordDatum.twisted_rightMul_comm_leftMulC`): the premise `hLR` of the left landing at an atom.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **A twisted right multiplication of the datum with the wire commutes with the left multiplication by a central
element of the bend datum** (Lemma 15.17): the premise `hLR` of the left landing, at `γ` the lift of
the image of a point
of the centre. -/
theorem bendWire_twisted_rightMul_comm (g : (X.bendWireDatum E false).Perms)
    {c₀ : (X.bendWireDatum E false).Reg → X.L.K} (hc : (X.bendWireDatum E false).IsCentral c₀)
    (γ : (X.bendWireDatum E false).Reg → X.L.K) :
    (((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *
        ((X.adjoinWireDatum E false).rightMul γ).map X.L.complexEmbedding *
        ((X.bendWireDatum E false).slotAction g⁻¹).map X.L.complexEmbedding) *
      (X.bendWireDatum E false).leftMulC c₀ =
    (X.bendWireDatum E false).leftMulC c₀ *
      (((X.bendWireDatum E false).slotAction g).map X.L.complexEmbedding *
        ((X.adjoinWireDatum E false).rightMul γ).map X.L.complexEmbedding *
        ((X.bendWireDatum E false).slotAction g⁻¹).map X.L.complexEmbedding) :=
  RecordDatum.twisted_rightMul_comm_leftMulC (X.bendWireDatum_laws E false) g hc γ

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
