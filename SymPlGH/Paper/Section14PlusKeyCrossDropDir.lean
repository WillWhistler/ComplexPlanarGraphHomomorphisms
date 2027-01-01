module

public import SymPlGH.Paper.Section14PlusKeyCrossDrop
public import SymPlGH.Paper.Section14PlusKeyCrossDir
public import SymPlGH.Paper.Section14PlusKeyGateSig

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

local notation "𝐥" xs:arg => bandLeftW 𝐥𝐨 xs
local notation "𝐫" xs:arg => bandRightW 𝐟𝐛 xs


variable {nR : ℕ} (dirs : Fin nR → (𝐌).PRow)
  (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)

set_option maxHeartbeats 5000000 in
theorem plusCross_drop_dir
    (hdir : Set.range (plusDirCanonP X Cf finite N) ⊆ Set.range dirs)
    {up vd : List (Fin (𝐔).letters)} (hup : up = 𝐩) (hN : up.length ≤ N)
    {ed : Expr (𝐒) up vd} (hed : ∃ e : Expr (𝐔).signature up vd, (𝐔).toMirrors e = ed)
    (ξ : Expr.Labels 𝐏 𝐫𝐝 ed)
    (hk : tops k = Expr.top ed ξ)
    (t : TSel 𝐫𝐝) (ht : t.letters = vd)
    (hbase : ∀ xs ns χ, CupSlots 𝐂 𝐫𝐜 xs ns → PlusChiChain X shp xs ns χ →
      FromSig (S₀ := (𝐔).signature) 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
        (wrapGate 𝐏₀ (𝐛 xs ns) χ (𝐫 xs)))
    (xs : List Letter) (tL tR : TSel 𝐫𝐝) (ns : ℕ → ℕ) (χ : GateValue 𝐂) (ρ : 𝐇) (c : Fin (𝐌).blocks)
    (hold : ∀ x ∈ xs, x.1 ∈ (concreteCat X).oldNames)
    (hL : tL.letters = 𝐥 xs) (hR : tR.letters = xs.map 𝐟𝐛)
    (hn : PlusGateNums X tR ns) (hd : GateSlotDiag 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (tops k) vd tL tR ρ)
    (hη : CupSlots 𝐂 𝐫𝐜 xs ns) (hχ : PlusChiChain X shp xs ns χ)
    (hX : GateValue.Good 𝐂 (leftLift (𝐓𝐋𝐔).σ (TSel.letters tR.reverse) ρ) ed ξ)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord 𝐫𝐝 𝐡𝐫 (bandFront tL t tR)
        (leftLift (𝐓𝐋𝐔).σ (tL.letters ++ (vd ++ TSel.letters tR.reverse)) ρ), (𝐌).isLine y.1)
    (hch : BandChain 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c)
    (j : ℕ) (hj : j < (plusCrossLabels X vd xs tR).length) :
      lineDir 𝐊𝐤 (linComp ((threadMaps 𝐍 (𝐎𝐦) (plusCrossLabels X vd xs tR) (ρ,c)).drop j)
        (stationRow 𝐌𝐋 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝐡𝐫 (bandInLift 𝐓𝐋𝐔 𝐫𝐝 tR ρ)
          ed ξ t ht (bandInStation 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c))) ∈ Set.range dirs := by
  subst up
  obtain ⟨e,rfl⟩ := hed
  refine plusCross_drop_dir_of X tops shp k dirs _ ξ t ht ?_
    xs tL tR ns χ ρ c hold hL hR hn hd hη hχ hX hl hch j hj
  intro Y l r f g σ d hold' hl' hr' hn' hd' hη' hχ' hX' hlines hchain
  have hp := plusCrossPeelsAt X tops shp k vd Y l r f g σ hold' hl' hr' hn' hd' hη' hχ'
  have hg := (hbase _ _ _ hη' hχ').at_words hp.boundary.1 hp.boundary.2
  rw [hk] at hp
  exact plusCross_peels_dir X tops shp k dirs Cf finite N hdir hN e ξ t ht _ l r σ d hg hp hX' hlines hchain

end SymPlGH.Paper.Section14Record
