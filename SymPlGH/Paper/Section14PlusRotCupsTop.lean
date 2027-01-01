module

public import SymPlGH.Paper.Section14PlusWrapBandCupsTop
public import SymPlGH.Paper.Section14PlusWrapRotNilVal

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000


local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

local notation "𝐋𝐰" => bandLeftW (𝐥𝐨) Xs
local notation "𝐑𝐝" => bandRightW (𝐝) Xs
local notation "𝐘𝐍" => wrapYE (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Xs)
  (idsE (𝐋𝐰)) (idsE (𝐑𝐝)) chiE ed h₁

/-- All inner cups have unit top labels at a wrap with an empty port.
The crossing expression lies outside the cup path. -/
theorem plusRotNil_cupsTop {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    {p : List Step} {Xs : Word} {da : 𝔻}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hp : compressedSub c p =
      some (flatten (𝐂) r.program ((Disc.wrap [] Xs chi da).term (𝐊))))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {chiE : OExpr (𝐔).signature ([] ++ (𝐋𝐰)) ((𝐋𝐰) ++ [])}
    {h₁ : ([] ++ (𝐋𝐰)) ++ (𝐑𝐝) = [] ++ bandCupW (𝐥𝐨) (𝐝) Xs}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐘𝐍)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐘𝐍) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    BandCupsTop (𝐫𝐜) Xs (lab z).2.1.2.2 := by
  have hsub : compressedSub c (p ++ [Step.compL, Step.tens_r]) =
      some ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Xs)) := by
    refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) _ hp).trans ?_
    rw [Disc.term]
    simp only [flatten, compressedSub]
    rfl
  have hq : DiscAt (𝐓𝐋𝐔).σ (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs) (fun z => (lab z).2.1.2.2) ρ
      (𝐘𝐍) lab [Step.compL, Step.tens_r] _ _ _ := DiscAt.compL (DiscAt.tensR (DiscAt.here _))
  exact plusBand_cupsTop_at X z Xs (fun z => (lab z).2.1.2.2) hsub (DiscAt.trans hq ha)


end SymPlGH.Paper.Section14Record
