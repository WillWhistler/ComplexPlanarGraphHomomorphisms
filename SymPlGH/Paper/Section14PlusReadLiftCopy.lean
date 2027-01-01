module

public import SymPlGH.Paper.Section14PlusKeyReaderRun
public import SymPlGH.Paper.Section14PlusReadLiftRun

/-!
# The keyed readers of the root read at equal lifts (Lemma 14.36, the root gate)

At the closed text of the expansion of the record of an outcome of the run and the closed text of the disc of its root
with the seams, every keyed pair of readers sits at equal lifts (`readParts_root_discHyps`): the legs of the local
tensors sit with their local tensors, the equality tensor of two legs of a detached tree has no readers, and the
readers of the sides of a map of a rotated form and the readers of its inclusions and seams sit past the duals of the
same ports. So the copy compatibility of the readers holds (`plusRootReaderCopy4_concrete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂𝐚𝐭" => concreteCat X
local notation "𝐊𝐢𝐭" => recordKit X Cp.tagPeriod
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐋𝐍" => RouteLiftNat (plusCore X (routeTyping X) (concExtra X)) (plusTD X (routeTyping X) (concExtra X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
  (plusTD_laws X (routeTyping X) (concExtra X)) (plusTwist X (routeTyping X) (concExtra X))
local notation "𝐥𝐓" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
local notation "𝐥𝐃" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐞𝐓" => fun j => ((concreteCat X).plusFrom r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD j none
local notation "𝐞𝐊" => fun j => (textKeysFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) 0 [] r.exprs).getD j []
local notation "𝐩𝐃" => Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r
local notation "𝐞𝐃" => fun j => (discKeysFrom (concreteCat X) r.program 𝐥𝐃 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 𝐫𝐃 (Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r) 0 []
    r.exprs).getD j ⟨[], [], []⟩

local notation "𝐬𝐥" => Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
variable {op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥}

set_option maxHeartbeats 8000000 in
/-- **The keyed readers of the expansion of a record and of the disc of its root node at the same lifts**, under the
hypotheses of the discs of the run, where the wires of the seams exist. -/
theorem readParts_root_discHyps {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (r : Record)
    (hB : r.ExprsBackward) (hNT : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hH : Record.DiscHyps (concreteCat X) (routeTable X (routeTyping X)).alphabet.dim (recordKit X Cp.tagPeriod)
      (routeBlocks X).wl H.concrete.pieces.scalars 𝐥𝐃 r)
    (hS : SeamWiresExist (concreteCat X) r.program (plusSeamCands X)) :
    ReadParts 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False)
      ((𝐞𝐓) r.rootNode) ((𝐞𝐊) r.rootNode) (𝐩𝐃 r.rootNode) ((𝐞𝐃) r.rootNode) :=
  readParts_root_run (plusSeamCands X) hB hNT hH.value hH.noColour (route_rotLaws X Cp.tagPeriod) hS
    hH.run.wordsNonempty

set_option maxHeartbeats 2000000 in
/-- **Keyed readers of the root read at the same lifts** (Lemma 14.36, the root gate): at the closed texts of every
outcome of the run, a keyed pair of readers sits at equal lifts, so the copy compatibility of the readers holds for
every operation. -/
theorem plusRootReaderCopy4_concrete {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    PlusRootReaderCopy4 X H op :=
  plusRootReaderCopy4_of_readParts H (fun r hB hNT hH hS => readParts_root_discHyps H r hB hNT hH hS)

end SymPlGH.Paper.Section14Record
