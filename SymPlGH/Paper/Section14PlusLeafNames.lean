module

public import SymPlGH.Paper.Section14DecorationsConcrete
public import SymPlGH.Paper.Section14PlusCupNameValue
public import SymPlGH.Paper.Section14MovingNamesRun

/-!
# The name of the letter of a leaf at an occurrence, along a chain from the start of its run (Lemma 14.47)

At a closed record of the run, the label at the start of the run of a labelled leaf `Y` of the program is joined to
the letter of `Y` at its reference occurrence by a chain whose move follows the bijection of the leaf, and the letter at
the reference occurrence to the letter at every occurrence `x` of `Y` by a chain of blocks whose move follows the
bijection `a_x` (Lemma 14.47, `Lemma1447At`). Composed (`Names.startJ`), the reader of the start of the run is joined to
the letter of `Y` at `x` by a chain whose move follows `a_x` after the bijection of the leaf (`leaf_name_pairChain`):
the name of the letter at the occurrence is the label at the start moved by `a_x ∘ w_Y`. At the text of the record
this gives the name of the run at a turn carried by that letter (`plusHiddenName_leaf`): the slot of the carrier that
`a_x ∘ w_Y` takes the label at the start to.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The reader of the start of the run of a labelled leaf is joined to its letter at an occurrence by a chain
following `a_x` after the bijection of the leaf** (Lemma 14.47): at a closed record with the conclusions of Lemma 14.47
at the text tuple `y`, for a labelled leaf `Y` of the program with a letter and an occurrence `x` of `Y`. -/
theorem leaf_name_pairChain {r : Record}
    {y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))} (h : Lemma1447At X Cp r y)
    {Y : ℕ} (hleaf : (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).progNode Y = .leaf)
    {x0 : Occ} (hx0 : ((Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).path Y).head? = some x0)
    {x : Occ} (hx : x ∈ (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).path Y)
    (hfl : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y)
    (hlab : Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y) :
    ∃ x₀, (x₀, Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀) ∈
        varLetters (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 ∧
      PairChainOK (concTL X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        (plusAct X (routeTyping X) (concExtra X))
        (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (plusPasses (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)) 1
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y x₀
        (blockLetter (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) Y
          (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r x) 0)
        (listHom (concHτ X).act (concHτ X).mul
          ((Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).aOcc
              (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
                (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y x.1 x.2 *
            (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).wLeaf
              (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
                (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y)) :=
  h.2.1.startJ Y x0 x _ _ (h.2.2.2.1 Y hleaf x0 hx0) (h.2.2.1 Y x0 hx0 x hx) hfl hlab

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra
  X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮)
  (plusPasses (runWs X Cp r)) plusTabTurns (runText X Cp r)
local notation "𝐝𝐰" => chainDartW (𝐓𝐋𝐔) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
  (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
  (runWs X Cp r) 1 (runText X Cp r)

set_option maxHeartbeats 4000000 in
/-- **The name of the run at a turn carried by the letter of a labelled leaf at an occurrence** (Lemma 14.47, at the
text of a closed record): let the turn coordinate `(wordCoords …)[m]`, first at its place and with a chain, be carried
by the letter `x₁` of the leaf `Y` at its occurrence `x` alone, let the letters carrying one turn coordinate be reached
from the reader of at most one variable (`hone`, the first part of `PlusOneStart`) and `x₁` from a letter of at most
one dart at the tuple `z`, and let Lemma 14.47 hold at the codes of `z`. Then the reader `x₀` of the start of the run
of `Y` has a typed letter `a`, the carrier a typed letter `a'`, and `a_x ∘ w_Y` takes the slot of `a` named by the
label at the start to the slot of `a'` named by the name of the run. -/
theorem plusHiddenName_leaf {r : Record} {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []}
    {ps : List ℕ} {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)}
    (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r))
    (hd : 0 < 𝐝) {m : ℕ} (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m)
    (hmT : m < nTurns (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) (runText X Cp r))
    {p : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) (runText X Cp r) m = some p)
    {Y : ℕ} (hleaf : (𝐃𝐠).progNode Y = .leaf) {x0 : Occ} (hx0 : ((𝐃𝐠).path Y).head? = some x0)
    {x : Occ} (hx : x ∈ (𝐃𝐠).path Y) (hfl : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y)
    (hlab : Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y)
    (hcar : ∀ x', (x', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
      (runText X Cp r) 0 0 → x' = blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X
        Cp.tagPeriod) r x) 0)
    (hone : ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)),
      (x₀, v) ∈ varLetters (runText X Cp r) 0 0 → (x₀', v') ∈ varLetters (runText X Cp r) 0 0 →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀ s x₁ →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀' s' x₁' →
      (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns (runText X Cp r)
        0 0 →
      (x₁', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns (runText X Cp
        r) 0 0 →
      x₀ = x₀')
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
    (h1447 : Lemma1447At X Cp r (List.ofFn (plusCodes (runWs X Cp r) hE z)))
    {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)}
    (he : LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) e s₀
      (blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r x) 0))
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      SymPlGH.Paper.WalkTransport.Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (List.ofFn (plusCodes (runWs X Cp r) hE z)))
        d₁ d₂) :
    ∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters),
      (x₀, Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀) ∈ varLetters (runText X Cp r) 0 0 ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 (runText X Cp r) 0 x₀ a ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 (runText X Cp r) 0
        (blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r x) 0) a' ∧
      ∀ hn : slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z))
          (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀) <
          (plusTDatum X (routeTyping X) (concExtra X)).slots ((plusTDatum X (routeTyping X) (concExtra X)).letterSort
            a),
        ∃ h' : (plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val <
            (plusTDatum X (routeTyping X) (concExtra X)).slots ((plusTDatum X (routeTyping X) (concExtra
              X)).letterSort a'),
          listHom (concHτ X).act (concHτ X).mul
              ((𝐃𝐠).aOcc (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
                  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (List.ofFn (plusCodes (runWs X Cp r)
                    hE z)))
                  Y x.1 x.2 *
                (𝐃𝐠).wLeaf (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
                  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (List.ofFn (plusCodes (runWs X Cp r)
                    hE z))) Y)
            ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a,
              ⟨slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z))
                (Record.startLabel (concreteCat X) (recordKit X Cp.tagPeriod) r x₀), hn⟩⟩ =
            ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a',
              ⟨(plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  obtain ⟨x₀, hv₀, hpc⟩ := leaf_name_pairChain X h1447 hleaf hx0 hx hfl hlab
  obtain ⟨a, a', ha, ha', H⟩ := plusHiddenName_of_pairChain (hE := hE) hpass hd hm hfirst hmT hp hcar hone hv₀ z hpc he
    hbase
  exact ⟨x₀, a, a', hv₀, ha, ha', H⟩

end SymPlGH.Paper.Decorations
