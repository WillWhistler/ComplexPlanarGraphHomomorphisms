module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateXR
public import SymPlGH.Paper.Section14PlusKeyGateXDSplit

/-! # Read six crossing components without unfolding the dependent table -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

local notation "𝐂" => plusKeyGD X
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐟𝐛" => fun x => 𝐥𝐨 (dualLetter x)
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)


local notation "𝐂𝐨" s:max => colourAt X (routeTyping X) s false
local notation "𝐂𝐝" s:max => colourAt X (routeTyping X) s true
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐚" s:max => 𝐥𝐨 (𝐂𝐨 s)
local notation "𝐝" s:max => 𝐥𝐨 (𝐂𝐝 s)

theorem plusCrossEW_collect (s : Bool) (Y : Word)
    {E : Expr (𝐔).signature ((Y ++ [𝐂𝐨 s]).map (𝐥𝐨)) ((𝐂𝐨 s :: Y).map (𝐥𝐨))}
    (hE : (𝐗).table (concreteCat X).crossLabel (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y) = some E)
    {b : GateValue (𝐂)} (hb : plusEvalL X (plusMirDrop X E) (fun _ => 0) = some b) :
    plusCrossEW X s Y = some b := by
  have h : (𝐗).table (plusCrossLabel X (routeTyping X)) (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y) = some E := hE
  unfold plusCrossEW
  rw [h]
  exact hb

theorem plusCrossXRW_collect (s : Bool) (Y : Word) (ns : ℕ → ℕ) {c e k : GateValue (𝐂)}
    (hc : plusCrossRCW X Y ns = some c) (he : plusCrossEW X s (WordNode.dualWord Y) = some e)
    (hk : plusCrossRKW X Y ns = some k) :
    plusCrossXRW X s Y ns = some (pinv (Y.map (𝐥𝐨)) (𝐚 s) (𝐚 s) c e k) := by
  unfold plusCrossXRW
  rw [hc, he, hk]
  rfl

theorem plusCrossXDW_collect (s : Bool) (Y : Word) {c e k : GateValue (𝐂)}
    (hc : plusCrossCupA X s = some c) (he : plusCrossEW X s Y = some e)
    (hk : plusCrossCapA X s = some k) :
    plusCrossXDW X s Y = some (dualCross (Y.map (𝐥𝐨)) [𝐝 s] [𝐝 s] c e k) := by
  unfold plusCrossXDW
  rw [hc, he, hk]
  rfl

theorem plusCrossChiW_det_collect (s : Bool) (Y : Word) (ns : ℕ → ℕ) {R E : GateValue (𝐂)}
    (hr : plusCrossXRW X s Y ns = some R) (he : plusCrossXDW X s Y = some E) :
    plusCrossChiW X (.det s) Y ns = some (branchSteps E R [𝐝 s] [𝐚 s] [𝐚 s]) := by
  rw [plusCrossChiW, hr, he, branchSteps_eq (plusCrossXDW_moves X s Y he) (plusCrossXRW_moves X s Y ns hr)]
  rfl

theorem plusCrossSideW_collect (s : Bool) (Y : Word) (ns : ℕ → ℕ) {R E : GateValue (𝐂)}
    (hr : plusCrossXRW X s Y ns = some R) (he : plusCrossXDW X s Y = some E) :
    plusCrossSideW X s Y ns = some (stackSteps E R [𝐝 s] [𝐚 s]) := by
  unfold plusCrossSideW
  rw [hr, he]
  rfl


end SymPlGH.Paper.Section14Record
