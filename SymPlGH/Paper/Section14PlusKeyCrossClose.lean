module

public import SymPlGH.Paper.Section14PlusKeyBaseChi
public import SymPlGH.Paper.Section14PlusKeyBaseCups
public import SymPlGH.Paper.Section14PlusKeyCrossEnd
public import SymPlGH.Paper.Section14PlusTablePairCode
public import SymPlGH.Paper.Section14PlusKeyPortBound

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
local notation "𝐛" => GateValue.cups 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮

local notation "𝐏₀" => GateValue.ids 𝐂 𝐩
local notation "𝐛₁" x:arg j:arg => readAt 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜 x) (𝐮 x) j
local notation "𝐘" => PlusWrapRawR X
local notation "𝐍" => plusWrapLetterNextR X
local notation "𝐎𝐦" => fun a st => plusCrossLetterMapTR X tops shp a st k

local notation "𝐥" xs:arg => bandLeftW 𝐥𝐨 xs
local notation "𝐫" xs:arg => bandRightW 𝐟𝐛 xs


set_option maxHeartbeats 2000000 in
/-- Every suffix of the crossing plan has a representative from the original signature. -/
theorem BaseGate.chiChain : ∀ {xs : List Letter} {ns : ℕ → ℕ} {χ : GateValue 𝐂},
    PlusChiChain X shp xs ns χ → BaseGate X χ
  | [], _, χ, h => by
    change χ = _ at h
    rw [h]
    exact BaseGate.ids X _
  | x :: xs, ns, χ, h => by
    obtain ⟨f,g,hf,_,hχ,hg⟩ := h
    rw [hχ]
    exact BaseGate.rightSteps (X := X) (f := f) (g := g) (BaseGate.chi1 X shp x (ns 0) hf)
      (BaseGate.chiChain hg) _ _


set_option maxHeartbeats 1000000 in
theorem BaseGate.crossPlan (xs : List Letter) (ns : ℕ → ℕ) {χ : GateValue 𝐂}
    (hχ : PlusChiChain X shp xs ns χ) : BaseGate X (GateValue.wrapGate (C := 𝐂) 𝐏₀ (𝐛 xs ns) χ (𝐫 xs)) :=
  BaseGate.wrapGate (X := X) (f := 𝐏₀) (g := 𝐛 xs ns) (j := χ)
    (BaseGate.ids X 𝐩) (BaseGate.cups X (fa := 𝐥𝐨) (fb := 𝐟𝐛) 𝐫𝐜 𝐮 xs ns) (BaseGate.chiChain X shp hχ) _

set_option maxHeartbeats 6000000 in
/-- Every suffix of the explicit maps has a direction in the padded list used
by the table. The crossing port has at most four letters in each shape. -/
theorem plusCrossGateFac_hclose (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (xs : List Letter) (ns : ℕ → ℕ)
    {wP wP' Cw up vd : List (Fin (𝐔).letters)} (ρ : 𝐇)
    {eP : Expr (𝐒) wP wP'} {cupE : Expr (𝐒) [] Cw}
    {chiE : Expr (𝐒) (wP' ++ 𝐥 xs) (𝐥 xs ++ up)}
    {ed : Expr (𝐒) up vd} {h₁ : (wP' ++ 𝐥 xs) ++ 𝐫 xs = wP' ++ Cw}
    (μ : Expr.Labels 𝐏 𝐫𝐝 (wrapYE eP cupE (idsE (𝐥 xs)) (idsE (𝐫 xs)) chiE ed h₁))
    (hμ : GateValue.Good 𝐂 ρ (wrapYE eP cupE (idsE (𝐥 xs)) (idsE (𝐫 xs)) chiE ed h₁) μ)
    (hg : WrapGateOne μ)
    (hx : wordPerm (𝐓𝐋𝐔).σ (wP' ++ 𝐥 xs) = wordPerm (𝐓𝐋𝐔).σ (𝐥 xs ++ up))
    (hC : CupSlots 𝐂 𝐫𝐜 xs ns)
    (hχ : plusCrossChiW X shp xs ns =
      some (eval 𝐂 chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 hg.2.2.1 hx))
    (hold : ∀ x ∈ xs, x.1 ∈ (concreteCat X).oldNames)
    (tL tR t : TSel 𝐫𝐝) (hL : tL.letters = 𝐥 xs) (hR : tR.letters = xs.map 𝐟𝐛) (ht : t.letters = vd)
    (hn : PlusGateNums X tR ns)
    (hd : GateSlotDiag 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (Expr.top ed (wrapYInner μ)) vd tL tR ρ)
    (c : Fin (𝐌).blocks)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord 𝐫𝐝 𝐡𝐫 (bandFront tL t tR)
        (leftLift (𝐓𝐋𝐔).σ (𝐥 xs ++ (vd ++ 𝐫 xs)) ρ), (𝐌).isLine y.1)
    (hch : BandChain 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c)
    (hed : ∃ e : Expr (𝐔).signature up vd, (𝐔).toMirrors e = ed)
    (vi : (𝐌).PRow)
    (hvi : vi = stationRow 𝐌𝐋 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝐡𝐫 (bandInLift 𝐓𝐋𝐔 𝐫𝐝 tR ρ)
          ed (wrapYInner μ) t ht (bandInStation 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 tR ρ c)) :
    ∀ g : Fin nP, tops g = Expr.top ed (wrapYInner μ) →
      ∀ j < (plusCrossLabels X vd xs tR).length,
        lineDir 𝐊𝐤 (linComp ((threadMaps 𝐍 (fun b o => plusCrossLetterMapTR X tops shp b o g)
          (plusCrossLabels X vd xs tR) (ρ, c)).drop j) vi) ∈ Set.range (plusDirsSucc (plusDirCanonP X Cf finite (plusPortBound X + 1))) := by

  refine plusCrossGateFac_hclose_of X tops shp Cf finite (plusPortBound X + 1) _ ?_ ?_
    (fun Y f g _ h => BaseGate.crossPlan X shp Y f h) xs ns ρ μ hμ hg hx hC hχ hold
    tL tR t hL hR ht hn hd c hl hch hed vi hvi
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc, plusDirsSucc_castSucc _ i⟩
  · unfold plusPortBound
    omega


end SymPlGH.Paper.Section14Record
