module

public import SymPlGH.Paper.Section14PlusKeyRootGraph
public import SymPlGH.Paper.Section14PlusKeyCommGate

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

variable {words : List GroupWordNode}
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

attribute [local instance] Classical.propDecidable

local notation "𝐰" => runWs X Cp r
local notation "𝐊" => plusKinds (concreteCat X) r.program
local notation "𝚫" => plusRunDisc' X H.concrete (plusSeamCands X) x


open SymPlGH.Core (LabelCongruence)
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐈" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) 𝐰 t.hE words
local notation "𝐅" => plusSeamFrZ X (Cp := Cp)
local notation "𝐡𝐢𝐝" => plusHidOn X r ρ.tD

variable {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}


variable (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
  (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)

local notation "𝐫𝐓" => fun r : Record => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
local notation "𝐫𝐃" => fun r : Record => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) ((𝐫𝐓) r) r
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r ((𝐫𝐃) r) root
local notation "rd" => plusRootRunOf X H.concrete (rotT := 𝐫𝐓) (rotD := 𝐫𝐃) (s₁ := s₁)
  (hS := (fun _ _ _ h => plusDiscText_starts H h))





local notation "𝐒" => H.concrete
local notation "𝐨" x => plusFoldText X 𝐒 x
local notation "𝐕𝐥" x => plusRootReadVal X 𝐅 dfl rd x (words := words)
local notation "𝐓𝐩" x => fun r t k ℓ => plusRootTopOn X 𝐅 dfl r (rd x r t).tD k
  ((rd x r t).relabel ℓ) (words := words)
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) => plusTextValOf X (𝐕𝐥 x) (𝐨 x) k
local notation "𝐓𝐨𝐩" => plusKeyTopAt X 𝐅 dfl 𝐒 rd (words := words)
local notation "𝐃𝐢𝐫" => lineDir (routeLetters X).K.K


local notation "𝛚₀" => (((1 : Equiv.Perm 𝐕), (𝐌).readingBlock) : Equiv.Perm 𝐕 × Fin (𝐌).blocks)
local notation "𝐃" => plusRunDisc' X 𝐒 (plusSeamCands X)
local notation "𝐛" => plusRunLeaf X
local notation "𝐬" => plusRunStations' X 𝐒 (plusSeamCands X)
local notation "𝐤𝐲" => fun x : Input D => ((𝐃 x, [], 𝛚₀) : PlusDiscKey X)
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X 𝐅 dfl rd 𝐤𝐲 x (words := words)) (𝐨 x)
local notation "𝐆" => plusGateKeys 𝐃 𝐛 𝐬
local notation "𝐆𝐕" => plusGateVal X 𝐒 𝐃 𝐛 𝐬 𝛚₀ 𝐝𝐕 𝐭𝐎
local notation "𝐃𝐒" => plusDiscSet X 𝐒 words (plusGateDiscVal X 𝐒 𝐃 𝛚₀ 𝐝𝐕 𝐭𝐎)


include Cf finite in
/-- All root-gated supports are preserved. The same argument gives the congruence for the pair of labels. -/
theorem plusRootRunOf_gate_laws (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hcopy : PlusRootReaderCopy4 X H φ)
    (x : Input D) (i : ℕ) (hi : i < (𝐆 x).length) :
    PlusKeyGateLaws φ (𝐃𝐒 x (𝐆 x)[i]) (𝐓𝐨𝐩 x ((𝐆 x)[i].getD (𝐤𝐲 x)))
      (fun z => 𝐃𝐢𝐫 (𝐆𝐕 x i z)) :=
  plusKeySumOnT_gate_laws X H dfl Cf finite rd hmal hfam
    (plusRootRunOf_graph X H s₁ words hmal hfam hcopy) x i hi

end SymPlGH.Paper.Section14Record
