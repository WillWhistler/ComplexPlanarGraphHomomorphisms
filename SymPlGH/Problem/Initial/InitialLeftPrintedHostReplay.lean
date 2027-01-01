module

public import SymPlGH.Problem.Initial.InitialLeftMirrorLabels
public import SymPlGH.Problem.Initial.InitialDegreeTwoHostWordTag
public import SymPlGH.Problem.NativeRight.NativeRightJoinedDecoderAt
public import SymPlGH.Problem.Native.NativeUnmirrorControl

/-!
# Replay the first marked left decoder on the original host

The printed left site chooses the original field and the mirrored
return carry. Returning their paid rectangles to the original shores
gives the left decoder law and exact replay on the same host word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.CopyPartition SymPlGH.UnitEquation
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle MarkedRectangularOperator
open scoped Matrix Kronecker Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData T)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod) (B : FramedCyclicPresentation D phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)

local notation "K" => D.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Input" => FieldedNonzeroConnectedInput D.residuePalette
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "base" => leftMirrorBase C.large divides
local notation "ret" => leftMirrorReturn C.large divides twoPower
local notation "source" => C.source ML.control
set_option quotPrecheck false in
local notation "W" => (C.packetAt ML.control ret).val
local notation "conj" => MR.control.conjugate
set_option quotPrecheck false in
local notation "rows[" mark "]" => rightRequestedRows (P := D.transpose.presentation) conj
  (D.transpose.presentation.rightFields.get mark) (ret).finish.val (ret).start.val
set_option quotPrecheck false in
local notation "charge" => 2 * (ret).power.val
set_option quotPrecheck false in
local notation "J" =>
  (D.transpose.rightCarryChartForControl (half := (ret).power.val) MR.control C.positive C.hadamard C.fine
    (C.coarse (ret).power)).carryChart

private abbrev Ledger : Type := ScalarLedger PUnit 1
private local instance : Fintype (CommGroup.torsion PUnit.{1}) := Fintype.ofFinite _

include MR C in
private theorem original_period (a b : Fin q) : D.presentation.block a b ^ period = 1 := by
  have h := C.torsion b a
  rw [D.transpose_block] at h
  exact h

attribute [local irreducible] framedInitialDegreeTwoReplayProgram
  framedInitialDegreeTwoDecoderLabelProgram framedInitialLeftCarryLookup

end SymPlGH.Record
