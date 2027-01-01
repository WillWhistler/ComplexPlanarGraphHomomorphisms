module

public import SymPlGH.Paper.Section14PlusWrapLettersDecR

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite


open SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.MovingNames SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation
  SymPlGH.Problem.CaiChen SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record (TSel)

section Raw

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
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding)
  (listBitEncoding (finBitEncoding (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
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
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)

variable {nR nP : ℕ} (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)

set_option maxHeartbeats 3200000 in
/-- Closure along every suffix, directly on the row used in the table choice. -/
theorem plusWrapBand_hclose_of_maps (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hdir : Set.range (plusDir X Cf finite N) ⊆ Set.range dirs) (bs : List (PlusWrapRawR X)) (s : 𝐎)
    (Xs : List Letter) (hne : Xs ≠ []) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)))
    (tL tX tRr : TSel (𝐫𝐝)) (htL : tL.letters = bandLeftW (𝐥𝐨) Xs)
    (htR : tRr.letters = Xs.map fun x => 𝐥𝐨 (dualLetter x)) (htX : tX.letters = vd)
    (hc : (plusTDatum X (routeTyping X) (concExtra X)).LiftConsistentNode
      (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X (routeTyping X) (concExtra X))) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝)
      s.1 ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)) μ)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront tL tX tRr)
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
        s.1), (𝐌).isLine y.1)
    (hch : BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr s.1
      s.2)
    (vi : (𝐌).PRow) (hvi : vi = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫)
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr s.1) ((𝐔).toMirrors ed)
      (plusBandInner Xs ed μ) tX htX
      (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr s.1
        s.2))
    (ki : 𝐏)
    (hmaps : ∀ e, tops e = ki →
      threadMaps (plusWrapLetterNextR X)
          (fun a st => plusWrapLetterMapTR X tops a st e) bs
          s =
        bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs s.1
          tL tRr s.2 (plusBandLab Xs ed μ)) :
    ∀ g, tops g = ki → ∀ j < bs.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
        (fun a st => plusWrapLetterMapTR X tops a st g) bs s).drop j) vi) ∈ Set.range dirs := by
  intro e hte j hj
  have hm := hmaps e hte
  have hj' : j < (bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs
      s.1 tL tRr s.2
      (plusBandLab Xs ed μ)).length := by
    rw [← hm, threadMaps_length]
    exact hj
  rw [hm,hvi]
  exact hdir (bandStages_drop_dir (𝐑𝐂) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) ((𝐔).toMirrors ed) tX htX (plusDir X Cf finite N)
    (fun Xs' ρ μ' tw hw hl' c => plusBandX_dir_mem_plusDir X Cf finite N ed Xs' ρ μ' tw hw hl' c) Xs
    s.1 tL tRr hne htL htR s.2
    (plusBandLab Xs ed μ) (consistent_labEq _ _ μ hc) hl hch j hj')

end Raw
end SymPlGH.Paper.Section14Record
