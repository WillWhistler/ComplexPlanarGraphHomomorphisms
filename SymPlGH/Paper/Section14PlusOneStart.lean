module

public import SymPlGH.Paper.Section14PlusHiddenNameChains
public import SymPlGH.Paper.Section14MovingNamesRun

/-!
# One label per run of the text, at its start (Lemma 14.36)

A run of the text has one label, at its start. On the compressed text `c` of the expansion over the word program
`ws`: two letters of readers of variables (`varLetters`) joined by chains of letters to letters carrying one turn
coordinate are one letter; and the letter of every reader is reached by a chain with share steps from a letter `e`
that meets at most one dart to another letter (`PlusOneStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

/-- **One label per run, at its start** (Lemma 14.36): two readers of variables whose letters are joined by chains
to letters carrying one turn coordinate have one letter; and the letter of every reader is reached by a chain with
share steps from a letter that meets at most one dart to another letter. -/
def PlusOneStart (ws : WordProgram) (c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature) : Prop :=
  (∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)),
    (x₀, v) ∈ varLetters c 0 0 → (x₀', v') ∈ varLetters c 0 0 →
    LetterChainOK ws (plusPasses ws) c x₀ s x₁ → LetterChainOK ws (plusPasses ws) c x₀' s' x₁' →
    (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0 →
    (x₁', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0 → x₀ = x₀') ∧
  (∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters c 0 0 →
    ∃ (e : ℕ × ℕ) (s₀ : List (Option FlowStep × Bool)),
      LetterChainS (fun _ => true) (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c
        e s₀ x₀ ∧
      ∀ d₁ d₂ : ChainDart,
        chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c d₁ →
        chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c d₂ →
        d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e → d₁ = d₂)

end SymPlGH.Paper.Section14Record
