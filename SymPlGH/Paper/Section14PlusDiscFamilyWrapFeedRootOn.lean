module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedRoot
public import SymPlGH.Paper.Section14PlusClosedTextOn
public import SymPlGH.Paper.Section14PlusKeyTop

/-!
# The fronts of the discs at a closed text (Lemma 14.36)

At a closed text on the flattened disc the output of every subdisc reaches the reader of the corresponding front
variable, with the identity move on the number (`plusKeyFrontVars_feeds_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Record.Direct
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured SymPlGH.Paper.StepsDirections
open PlanarCounting.Statement (ExactFieldPresentation)


open SymPlGH.Paper.WalkTransport SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

local notation "𝐂" => concreteCat X
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐂𝐔" => letterCupOf (R := 𝐔) (plusLo X (routeTyping X) (concExtra X)) (𝐡𝐝)
local notation "𝐚𝐜" => plusAct X (routeTyping X) (concExtra X)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 4000000 in
/-- At a closed text on the flattened disc, every subdisc's output reaches the reader of the
corresponding front variable, with the identity move on the number. -/
theorem plusKeyFrontVars_feeds_on (r₀ : Record)
    {c : CExpr (𝐔).signature} (t : ClosedTextOn X ((𝐂).plusProgram r₀.program) c) (z : t.Tuple)
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE)
    (leaf : 𝔻 → Bool) {Δ : 𝔻} (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀))) (hp : PlusPairings (𝐂) r₀.program Δ)
    (heq : c = flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    {δ : 𝔻} {p : List Step} (hm : (δ,p) ∈ discPrunedFamily leaf Δ) :
    let W := (𝐂).plusProgram r₀.program
    let pos := wordCoords W (𝐗) (plusWp X (routeTyping X) (concExtra X) W) c
    let ts := turnLetters (𝐗) W (𝐂𝐔) plusTabTurns c 0 0
    FrontFeeds W (FeedsTurn (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐓𝐃)) (𝐚𝐜)
      (inPC (𝐓𝐋𝐔) (𝐗) W) (outPC (𝐓𝐋𝐔) (𝐗) W) (𝐗) W (plusPasses W) 1 c (List.ofFn (plusCodes W t.hE z))
      (fun b j => ∃ m, pos[m]? = some j ∧ (b,m) ∈ ts))
      (flatten (𝐂) r₀.program (δ.term (𝐊 r₀))) (compressedBase c p 0) (plusKeyFrontVars X r₀ t.E leaf Δ p) := by
  subst c
  have hcap : ∀ w, (𝐗).cap w =
      some (readCap (plusLo X (routeTyping X) (concExtra X))
        (letterCapOf (plusLo X (routeTyping X) (concExtra X)) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  let W := (𝐂).plusProgram r₀.program
  exact compressedRoot_frontFeeds (𝐂) r₀.program (𝐡𝐝) hcap plusTabTurns (𝐓𝐋𝐔)
    (textLabelCode (𝐓𝐃)) (𝐚𝐜) (inPC (𝐓𝐋𝐔) (𝐗) W) (outPC (𝐓𝐋𝐔) (𝐗) W)
    (plusPasses W) 1 (List.ofFn (plusCodes W t.hE z))
    (plusAct_fix_one (X := X) (R := routeTyping X) (ex := concExtra X)) leaf h hv hfront hden hp t.hE hm


end SymPlGH.Paper.Section14Record
