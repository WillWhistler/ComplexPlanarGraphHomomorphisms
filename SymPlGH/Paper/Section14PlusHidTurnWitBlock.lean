module

public import SymPlGH.Paper.Section14PlusHidTurnMapD

/-!
# A coordinate of the disc of the root witnessed at the letter of an occurrence (Lemma 14.36, Lemma 14.47)

The turn coordinate of a turn index `m` of the disc `D` of the root carried by the image under `lm` of the letter
`ℓT` of a node `Y` at a place off the colour wires at an occurrence on its path is witnessed at the turn index of `T`
carried by `ℓT` (`plusTurnIdxAt`), when that index is read by the search and `ℓT` is reached on the support of the
table of `T` from the reader of a variable by a chain with a pair (`plusTurnWit_of_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC addP addP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)
/-- The chains of letters of a text with their pairs. -/
local notation "𝐏𝐂" => PairChainOK (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The matchings of the steps of the chains of the expansion in the disc. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The input of the program of the pair indices: an input and a coordinate. -/
local notation "𝐈𝐂" => prodBitEncoding (InputBits D) NB

/-! ## The witness at the letter of an occurrence -/

set_option maxHeartbeats 4000000

/-- **The turn coordinate carried by the image of the letter of an occurrence is witnessed at the turn index of the
letter** (`PlusTurnWit`): at the letter `ℓT` of the node `Y` at the place `p` off the colour wires at an occurrence `xo`
on its path, carrying the turn index `mT` of `T` (`plusTurnIdxAt`), read by the search, and reached on the support of
the table of `T` from the reader of a variable by a chain with a pair, whose image under `lm` carries the turn index
`m` of `D`. -/
theorem plusTurnWit_of_block {r : Record} (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (lm : ℕ × ℕ → ℕ × ℕ) {Y : ℕ} {xo : Occ} (hx : xo ∈ (Record.ribbonDiagram 𝐂 𝐊 r).path Y) {p : ℕ}
    (hp : p < ((Record.tws 𝐂 𝐊 r).word Y).length) (hl : Record.labD 𝐂 𝐊 r Y p) {m : ℕ} (hm : m < (𝐰𝐜𝐃).length)
    (hcar : (lm (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) p), m) ∈
      turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐃) 0 0)
    {mT : ℕ} (hidx : plusTurnIdxAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭)
      (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) p) = some mT)
    (hok : PlusHidTurnOK X Cp r mT)
    (hreach : ∀ zT : plusTextTupleOf t.hE, plusLiftedTable (𝐰) t.hE zT ≠ 0 →
      ∃ (x₀T : ℕ × ℕ) (vT : ℕ) (Φ : Equiv.Perm (Σ s, Fin ((𝐃).slots s))), (x₀T, vT) ∈ varLetters (𝐜𝐭) 0 0 ∧
        𝐏𝐂 (𝐜𝐭) (List.ofFn (plusCodes (𝐰) t.hE zT)) x₀T (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) p) Φ) :
    PlusTurnWit X t tD lm (𝐰𝐜𝐃)[m] mT := by
  obtain ⟨hcarT, hmT, -⟩ := plusTurnIdxAt_spec t.hE hidx
  exact ⟨m, hm, rfl, _, labRun_block hx hp hl, hmT, hcarT, hcar, hok, hreach⟩

end SymPlGH.Paper.Section14Record
