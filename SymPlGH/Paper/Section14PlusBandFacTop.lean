module

public import SymPlGH.Paper.Section14PlusWrapHwRouteDomAll
public import SymPlGH.Paper.Section14PlusWrapBandCupsTop
public import SymPlGH.Paper.Section14PlusWrapBandStageTop
public import SymPlGH.Paper.Section14PlusWrapBandSlotsText
public import SymPlGH.Paper.Section14PlusKeyInnerValsOn
public import SymPlGH.Paper.Section14PlusBandFac

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)

open SymPlGH.Complexity.TM2ThreadedListFold
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
/-- The offset of the wrapped disc of a band. -/
local notation "𝐨𝐟𝐟" Xs => bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := 𝐥𝐰)
  (mat := 𝐦𝐌) (A := 𝐀) (𝐓𝐋𝐔) (𝐚𝐜𝐭) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)
local notation "𝐊𝐬" k₀ => plusKeyDiscSumOn X hid frZ dfl
  (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c)
  r₀ t k₀ (words := words)
local notation "𝐐" => plusBandQ X r₀ (ws := ws) (c := c) Xs o
local notation "𝐄" => dropReads (𝐐) ed
local notation "𝐋" => (𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed (𝐐) (lab z))
local notation "𝐭𝐋" => frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z)
local notation "𝐭𝐗" => frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))
local notation "𝐭𝐑" => frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
  (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))

set_option maxHeartbeats 8000000 in
/-- The top code needed by every decoded band map is the top code of the inner key. -/
theorem plusKeyDiscSumOn_band_stage_top {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    {da : 𝐃} {Xs : List Letter} {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd} {pd : List ℕ}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)}
    {W : List (Fin (𝐔).letters)} {o : ℕ}
    (hD : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
      (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (hp : compressedSub c k.2.1 =
      some (flatten (concreteCat X) r₀.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊 r₀))))
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks) :
    ∀ p ∈ (𝐒𝐃) Xs (𝐄) k.2.2.1 (𝐭𝐑) (𝐋), p.2.2 = (𝐊𝐬 (da, k.2.1 ++ wrapSteps, ς, c₂)).top ℓ := by
  let di : PlusDiscAtDataOn X r₀ t :=
    ⟨[], vd, ed, pd, ([] ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs) ++ W, (𝐨𝐟𝐟 Xs) + o,
      fun z => bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐫𝐜) Xs ed (lab z)⟩
  have hdi : di.Valid (hid r₀ t) (da, k.2.1 ++ wrapSteps, ς, c₂) := by
    refine ⟨hD, ?_⟩
    have h := (bandInnerAt (R := 𝐓𝐃) (𝐓𝐋𝐔).σ (𝐫𝐜) Xs ed lab (leftLift (𝐓𝐋𝐔).σ W 1)).trans hdisc
    rw [h.lift] at h
    exact h
  have hexi : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ wrapSteps, ς, c₂) := ⟨di, hdi⟩
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl _ hexi hz, plusDiscAt_valid_unique_on X hexi.choose_spec hdi]
  intro p hp'
  have hc := plusBand_cupsTop_mirror X z hp hdisc (𝐐)
  exact (bandStageData_top (laws := 𝐥𝐰) (T := 𝐓𝐋𝐔) (mat := 𝐦𝐌) (𝐑𝐂)
    (plusTwist_lawsAct X (routeTyping X) (concExtra X)) ((𝐔).toMirrors (𝐄)) Xs k.2.2.1 (𝐭𝐑)
    (plusBandLab Xs (𝐄) (𝐋)) hc p hp').trans (plusBand_inner_top_mirror X ed (lab z) (𝐐))


end SymPlGH.Paper.Section14Record
