module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateHead
public import SymPlGH.Paper.Section14PlusKeyGateRaw

/-! # Computing the crossing composite on the raw selected letters -/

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

abbrev plusCrossLabels (w : List (Fin (𝐔).letters)) (xs : List Letter) (tR : TSel (𝐫𝐝)) :=
  WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X xs tR) (wordPerm (𝐓𝐋𝐔).σ w)

theorem plusCrossLabels_cons (w : List (Fin (𝐔).letters)) (x : Letter) (xs : List Letter) (tR : TSel (𝐫𝐝))
    (j : Fin ((𝐫𝐝) (𝐟𝐛 x))) (hold : ∀ a ∈ xs, a.1 ∈ (concreteCat X).oldNames)
    (hr : tR.letters = xs.map (𝐟𝐛)) :
    plusCrossLabels X w (x :: xs) (⟨𝐟𝐛 x,j⟩ :: tR) =
      plusWrapReadB X (𝐥𝐨 x,j.val) (wordPerm (𝐓𝐋𝐔).σ (bandLeftW 𝐥𝐨 xs ++ (w ++ bandRightW 𝐟𝐛 xs))) ::
        plusCrossLabels X w xs tR := by
  have hl : xs.length = tR.length := by simpa [TSel.letters] using (congrArg List.length hr).symm
  rw [← plusWrap_liftB X xs tR hold hl w]
  rfl

set_option maxHeartbeats 5000000 in
theorem plusCrossPeelStep (w : List (Fin (𝐔).letters)) (x : Letter) (xs : List Letter)
    (i : Fin ((𝐫𝐝) (𝐥𝐨 x))) (j : Fin ((𝐫𝐝) (𝐟𝐛 x))) (tL tR : TSel (𝐫𝐝)) (ns : ℕ → ℕ)
    (χ f g : GateValue 𝐂) (ρ : 𝐇) (hx : x.1 ∈ (concreteCat X).oldNames)
    (hold : ∀ a ∈ xs, a.1 ∈ (concreteCat X).oldNames)
    (hl : tL.letters = bandLeftW 𝐥𝐨 xs) (hr : tR.letters = xs.map (𝐟𝐛))
    (hj : ns 0 = j.val)
    (hd : GateSlotDiag 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (tops k) w (⟨𝐥𝐨 x,i⟩ :: tL) (⟨𝐟𝐛 x,j⟩ :: tR) ρ)
    (hη : CupSlots 𝐂 𝐫𝐜 (x :: xs) ns)
    (hχ : plusCrossChi1 X shp x (ns 0) = some f) (hf : f.Moves [𝐥𝐨 x] 𝐩 𝐩)
    (he : χ = rightSteps f g [𝐥𝐨 x] (bandLeftW 𝐥𝐨 xs)) (hg : g.Moves (bandLeftW 𝐥𝐨 xs) 𝐩 𝐩)
    (tail : PeelsAt 𝐌𝐋 𝐍 (𝐎𝐦) 𝐩 w (tops k) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) 𝐩 tL tR
      (wrapGate 𝐏₀ (𝐛 xs (fun a => ns (a+1))) g (bandRightW 𝐟𝐛 xs)) (plusCrossLabels X w xs tR)) :
    PeelsAt 𝐌𝐋 𝐍 (𝐎𝐦) 𝐩 w (tops k) ρ 𝐩 (⟨𝐥𝐨 x,i⟩ :: tL) (⟨𝐟𝐛 x,j⟩ :: tR)
      (wrapGate 𝐏₀ (𝐛 (x :: xs) ns) χ (bandRightW 𝐟𝐛 (x :: xs)))
      (plusCrossLabels X w (x :: xs) (⟨𝐟𝐛 x,j⟩ :: tR)) := by
  obtain ⟨_,hb,hslots⟩ := cups_parts 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮 hη
  obtain ⟨hs,hc⟩ := cups_boundary 𝐂 (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮 xs _ hslots
  let G := wrapGate 𝐏₀ (𝐛₁ x (ns 0)) f [𝐟𝐛 x]
  obtain ⟨hG,hGs,hGt⟩ := plusCrossGateHead X shp hx hη f hχ hf
  have hG' : plusCrossGate1 X shp x j.val = some G := (congrArg (plusCrossGate1 X shp x) hj.symm).trans hG
  rw [plusCrossLabels_cons X w x xs tR j hold hr]
  refine PeelsAt.wrap_cons rfl hb hc hs hf hg.1 rfl he (G.present hGs hGt) (present_toValue _ _ _)
    (plusCrossNext_readB X x hx j _) ?_ tail
  intro c
  rw [plusCrossMap_readB X tops shp k x hx j _ G hGs hGt hG']
  refine Rep.letterMap_eq_of_slotDiag 𝐌𝐋 (G.present hGs hGt) ?_ hd c
  have hr' : bandRightW 𝐟𝐛 xs = TSel.letters tR.reverse := by
    rw [bandRightW_eq_reverse, ← hr]
    exact (List.map_reverse (f := Sigma.fst) (l := tR)).symm
  exact congrArg (wordPerm (𝐓𝐋𝐔).σ) (congrArg₂ List.append hl.symm (congrArg (w ++ ·) hr'))


end SymPlGH.Paper.Section14Record
