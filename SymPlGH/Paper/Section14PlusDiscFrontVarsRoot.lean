module

public import SymPlGH.Paper.Section14PlusDiscRootPairings
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys

/-!
# The front variables of the keys at the disc of the root (proof of Lemma 14.36)

At the disc `D⁺` of the root of a closed record, the hypotheses of `plusFrontVarsKinds_keys` on the disc hold: it is
valid, its front is empty, its parts denote values and its pairings are closings or rotations
(`discAt_valid`, `discAt_front_nil`, `discAt_plusPairings`). So the readers at the front variables of every key of the
list of the fold of `D⁺` are the letters of the front of its disc at their lifts (`plusFrontVarsKinds_keys_root`).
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

section Keys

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

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The readers at the front variables of every key of the disc of the root are the letters of the front of its disc
at their lifts** (Lemmas 13.17, 14.43, 14.44, in the proof of Lemma 14.36): at the disc `D⁺` of the root of a closed
record, under the hypotheses of the value of the discs, with its term expanded to the closed expression of the text. -/
theorem plusFrontVarsKinds_keys_root (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ} {K : RecordKit}
    {wk : ℕ → Word} {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature}
    (H : ValueHyps (concreteCat X) dimE K wk m leg r₀) (hnc : NoColourLegs (concreteCat X) K r₀)
    (hrot : RotLaws (concreteCat X) dimE K) {root : ℕ} (hroot : root < r₀.exprs.length)
    (htgt : (nodeValue K r₀ root).tgt = [])
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : Record.discAt (concreteCat X) leg K r₀ root = some Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    PlusFrontVarsKinds X r₀ t k.2.2.1 ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) :=
  plusFrontVarsKinds_keys X r₀ t H.pieces leaf (discAt_valid H hnc hroot hΔ)
    (discAt_front_nil H hnc hrot hroot htgt hΔ)
    ((nodes_val H hnc hrot root hroot).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).1
    (discAt_plusPairings H hnc hrot hroot hΔ) hR hk

end Keys

end SymPlGH.Paper.Section14Record
