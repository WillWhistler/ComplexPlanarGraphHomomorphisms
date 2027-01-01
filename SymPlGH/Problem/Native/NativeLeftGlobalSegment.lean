module

public import SymPlGH.Problem.Native.NativeFramedMirrorPacket
public import SymPlGH.Problem.Native.NativeLeftMirrorSourceSign
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers

/-!
# Put the original left carried cut in the common source family

The original segment uses the actual exchanged passages and the
same occupied cut. Its endpoint numbers are the two opposite
mirror source units.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (tag : RightCarryLabel period phasePeriod)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "mirror" => M.source ML.control
local notation "global" => C.source DL.control
local notation "orig" => M.original ML.control tag

omit [Nonempty (Fin q)] in
theorem leftSource_adj (u : NativeSourceUnit period phasePeriod) :
    (checkerboardSourceCrossing ((mirror) u).matrix)ᴴ =
      checkerboardSourceCrossing ((global) (u.negate divides)).matrix :=
  D.originalSourceCrossing_of_mirror divides C.torsion C.hadamard u

/-- The literal left packet in the global source family of the
original right packets, including both occupied passages. -/
def originalLeftGlobalSegment : NativeOriginalSegment (global) := by
  let packet := D.unmirrorPacket (I := Fin q)
    (mirrored := mirror) (fun a => (global) (a.negate divides)) (orig).packet
      (leftSource_adj ML MR DL DR M C divides (orig).first)
      (leftSource_adj ML MR DL DR M C divides (orig).last)
  exact ⟨(orig).first.negate divides,(orig).last.negate divides,(orig).arity, Bool.not ∘ (orig).word,
    Prod.swap ∘ (orig).currents,(orig).Index,⟨packet.cut,packet.left,packet.right,packet.cube⟩⟩

end SymPlGH.TwoSorted.FramedProductData
