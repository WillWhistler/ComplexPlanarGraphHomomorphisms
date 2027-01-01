module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGatePlan

/-! # A complete peeling certificate for the program's sequence of raw letters -/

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

variable {nP : ℕ} (tops : Fin nP → 𝐏) (shp : PlusCrossShp) (k : Fin nP)
local notation "𝐩" => plusCrossPort X shp
local notation "𝐮" => fun x => wordPerm_eq_of_untwisted (plusRC X (routeTyping X) (concExtra X) x)
  (untwisted_plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐛" => cups 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮

local notation "𝐏₀" => ids 𝐂 𝐩
local notation "𝐛₁" x:arg j:arg => readAt 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜 x) (𝐮 x) j
local notation "𝐘" => PlusWrapRawR X
local notation "𝐍" => plusWrapLetterNextR X
local notation "𝐎𝐦" => fun a st => plusCrossLetterMapTR X tops shp a st k

set_option maxHeartbeats 4500000 in
theorem plusCrossPeelsAt (w : List (Fin (𝐔).letters)) :
    ∀ (xs : List Letter) (tL tR : TSel (𝐫𝐝)) (ns : ℕ → ℕ) (χ : GateValue 𝐂) (ρ : 𝐇),
    (∀ x ∈ xs, x.1 ∈ (concreteCat X).oldNames) →
    tL.letters = bandLeftW 𝐥𝐨 xs → tR.letters = xs.map 𝐟𝐛 →
    PlusGateNums X tR ns →
    GateSlotDiag 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (tops k) w tL tR ρ →
    CupSlots 𝐂 𝐫𝐜 xs ns → PlusChiChain X shp xs ns χ →
    PeelsAt 𝐌𝐋 𝐍 (𝐎𝐦) 𝐩 w (tops k) ρ 𝐩 tL tR
      (wrapGate 𝐏₀ (𝐛 xs ns) χ (bandRightW 𝐟𝐛 xs)) (plusCrossLabels X w xs tR)
  | [], tL, tR, _, χ, _, _, hl, hr, _, _, _, hχ => by
    simp [TSel.letters,bandLeftW] at hl hr
    subst tL tR
    exact PeelsAt.wrap_nil rfl rfl hχ
  | x :: xs, tL, tR, ns, χ, ρ, hold, hl, hr, hn, hd, hη, hχ => by
    obtain _ | ⟨⟨a,i⟩,l⟩ := tL
    · simp [TSel.letters, bandLeftW] at hl
    obtain _ | ⟨⟨d,j⟩,r⟩ := tR
    · simp [TSel.letters] at hr
    simp only [TSel.letters,bandLeftW,List.map_cons,List.cons.injEq] at hl hr
    obtain ⟨ha,hl⟩ := hl
    obtain ⟨hd',hr⟩ := hr
    subst a d
    obtain ⟨f,g,hf,hfm,he,hg⟩ := hχ
    have hxs := fun a ha => hold a (List.mem_cons_of_mem _ ha)
    exact plusCrossPeelStep X tops shp k w x xs i j l r ns χ f g ρ (hold x List.mem_cons_self)
      hxs hl hr hn.1 hd hη hf hfm he (PlusChiChain.moves X shp hg)
      (plusCrossPeelsAt w xs l r _ g _ hxs hl hr hn.2 hd.2 hη.2 hg)


end SymPlGH.Paper.Section14Record
