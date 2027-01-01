module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateChain
public import SymPlGH.Paper.Section14PlusKeyGatePassWord

/-! # Combining the two kinds of crossing on the actual word -/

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
local notation "𝐏𝐨" s:max => [𝐥𝐨 (𝐂𝐨 s)]
local notation "𝐏𝐝" s:max => [𝐥𝐨 (𝐂𝐝 s)]
local notation "𝐡𝐨" => fun x : Letter => x.1 ∈ (concreteCat X).oldNames
local notation "𝐑" s:max => plusCrossXRW X s
local notation "𝐃" s:max => fun Y (_ : ℕ → ℕ) => plusCrossXDW X s Y

/-- Both kinds of colour wire pass through the old letters one at a time. -/
structure PlusCrossPasses : Prop where
  right : ∀ s : Bool, WordPass 𝐥𝐨 𝐡𝐨 (𝐏𝐨 s) (𝐑 s)
  dual : ∀ s : Bool, WordPass 𝐥𝐨 𝐡𝐨 (𝐏𝐝 s) (𝐃 s)

variable {X}
theorem PlusCrossPasses.side (h : PlusCrossPasses X) (s : Bool) :
    WordPass 𝐥𝐨 𝐡𝐨 ((𝐏𝐝 s) ++ (𝐏𝐨 s)) (plusCrossSideW X s) :=
  (h.dual s).stack_rev (h.right s) (fun _ _ => rfl)

theorem PlusCrossPasses.chi (h : PlusCrossPasses X) :
    ∀ shp, WordPass 𝐥𝐨 𝐡𝐨 (plusCrossPort X shp) (plusCrossChiW X shp)
  | .one s => h.side s
  | .two s t => (h.side s).stack (h.side t) (fun _ _ => rfl)
  | .det s => by
    refine (h.dual s).stack_rev (h.right s).twice ?_
    intro xs ns
    change ((𝐑 s) xs ns).bind _ = ((Option.map _ ((𝐑 s) xs ns)).bind _)
    cases (𝐑 s) xs ns <;> rfl

theorem plusChiChain_of_passes {shp : PlusCrossShp} {Y : Word} {ns : ℕ → ℕ} {χ : GateValue 𝐂}
    (h : Passes 𝐥𝐨 (plusCrossPort X shp) (plusCrossChi1 X shp) Y ns χ) :
    PlusChiChain X shp Y ns χ := by
  induction h with
  | nil => rfl
  | cons hf hm _ ih => exact ⟨_, _,hf,hm,rfl,ih⟩

theorem PlusCrossPasses.chain (h : PlusCrossPasses X) (shp : PlusCrossShp) (Y : Word) (ns : ℕ → ℕ)
    (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) {χ : GateValue 𝐂}
    (hW : plusCrossChiW X shp Y ns = some χ) : PlusChiChain X shp Y ns χ :=
  plusChiChain_of_passes (h.chi shp _ _ hold hW)


end SymPlGH.Paper.Section14Record
