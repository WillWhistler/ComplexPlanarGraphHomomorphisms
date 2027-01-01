module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateDiag
public import SymPlGH.Paper.Section14PlusKeyGateCupsOn
public import SymPlGH.Paper.Section14PlusKeyGateShape

/-! # The crossing map on the selected raw letters -/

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

theorem plusCrossNext_readB (x : Letter) (hx : x.1 ∈ (concreteCat X).oldNames)
    (j : Fin ((𝐫𝐝) (𝐟𝐛 x))) (κ : 𝐇) (st : 𝐎) :
    plusWrapLetterNextR X (plusWrapReadB X (𝐥𝐨 x,j.val) κ) st =
      (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] st.1, bandNextStation 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 st.1 ⟨𝐟𝐛 x,j⟩ st.2) := by
  have hj := plusRightNum_eq X x ⟨𝐟𝐛 x,j⟩ rfl
  simp only [plusWrapLetterNextR,bandLetterNext,plusWrapDecR,plusWrapReadB,plusOldOf_lo X hx,hj]
  
set_option maxHeartbeats 4000000 in
theorem plusCrossMap_of_raw (r : PlusWrapRawR X) (x : Letter) (hx : r.1.letter = x)
    (j : Fin ((𝐫𝐝) (𝐟𝐛 x))) (hj : r.2.2.1 = ⟨𝐟𝐛 x,j⟩)
    (G : GateValue 𝐂) (hs : G.src = 𝐩) (ht : G.tgt = [𝐥𝐨 x] ++ (𝐩 ++ [𝐟𝐛 x]))
    (hG : plusCrossGate1 X shp x j.val = some G) (st : 𝐎) :
    plusCrossLetterMapTR X tops shp r st k =
      (G.present hs ht).letterMap 𝐌𝐋 j r.2.2.2 (tops k) st := by
  subst x
  rw [plusCrossLetterMapTR, hj, hG]
  dsimp only
  split
  · split
    · rfl
    · exact absurd rfl (by assumption)
  · exact absurd (And.intro hs ht) (by assumption)

set_option maxHeartbeats 4000000 in
theorem plusCrossMap_readB (x : Letter) (hx : x.1 ∈ (concreteCat X).oldNames)
    (j : Fin ((𝐫𝐝) (𝐟𝐛 x))) (κ : 𝐇)
    (G : GateValue 𝐂) (hs : G.src = 𝐩) (ht : G.tgt = [𝐥𝐨 x] ++ (𝐩 ++ [𝐟𝐛 x]))
    (hG : plusCrossGate1 X shp x j.val = some G) (st : 𝐎) :
    plusCrossLetterMapTR X tops shp (plusWrapReadB X (𝐥𝐨 x,j.val) κ) st k =
      (G.present hs ht).letterMap 𝐌𝐋 j κ (tops k) st := by
  have hj := plusRightNum_eq X x ⟨𝐟𝐛 x,j⟩ rfl
  have ht' : (plusWrapReadB X (𝐥𝐨 x,j.val) κ).2.2.1 = ⟨𝐟𝐛 x,j⟩ := by
    simp only [plusWrapReadB,plusOldOf_lo X hx,hj]
  have hx' : (plusWrapReadB X (𝐥𝐨 x,j.val) κ).1.letter = x := plusOldOf_lo X hx
  exact plusCrossMap_of_raw X tops shp k _ x hx' j ht' G hs ht hG st

end SymPlGH.Paper.Section14Record
