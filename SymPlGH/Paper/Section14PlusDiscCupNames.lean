module

public import SymPlGH.Paper.Section14PlusDiscNamesOn
public import SymPlGH.Paper.Section14PlusLeafNames
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapReach

/-!
# The name of the run at a turn of another closed text carried by the image of the letter of a leaf (Lemma 14.47)

Let `c` be a closed text of the word program of the expansion of a record, with a map `lm` of the letters of the text
of the record to the letters of `c`, under which the names of Lemma 14.47 are compared along the chains of `c`
(`Record.EntriesOn`, `Record.StrandsOn`, at the codes of a tuple `z` of `c` and the text tuple `yT` of the record). At a
turn coordinate of `c` carried by the image of the letter of a labelled leaf `Y` at its occurrence `x` alone, the name
of the run is the slot that `a_x ∘ w_Y` (the lists of the leaves taken at `yT`) takes the code of the start variable
`v` of `Y` in `c` to (`plusHiddenName_leaf_on`): the chain of Lemma 14.47 along `c` (`leaf_name_pairChain_on`) is a
chain from the reader of `v` to the carrier whose transport follows `a_x ∘ w_Y`, and the name of the run along any
such chain is read off it (`plusHiddenName_of_pairChain`).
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

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra
  X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐂𝐚" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐖" => runWs X Cp r
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) c
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮)
  (plusPasses (runWs X Cp r)) plusTabTurns c
local notation "𝐝𝐰" => chainDartW (𝐓𝐋𝐔) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
  (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
  (runWs X Cp r) 1 c
local notation "𝐋𝐯" => Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
local notation "𝐱₁" => lm (blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r x) 0)

set_option maxHeartbeats 4000000 in
/-- **The name of the run at a turn of a closed text `c` carried by the image of the letter of a labelled leaf**
(Lemma 14.47, along the chains of `c`): let the names of Lemma 14.47 be compared along the chains of `c` through the map
`lm` (`Record.EntriesOn`, `Record.StrandsOn` at the codes of the tuple `z` of `c` and the text tuple `yT` of the
record); let the turn coordinate `(wordCoords …)[m]` of `c`, first at its place and with a chain, be carried by the
image `𝐱₁` of the letter of the labelled leaf `Y` at its occurrence `x` alone, let the letters of `c` carrying one turn
coordinate be reached from the reader of at most one variable (`hone`) and `𝐱₁` from a letter of at most one dart at
`z`. Then the reader `x₀` of a variable `v` of `c` with `SV Y v` has a typed letter `a`, the carrier a typed letter
`a'`, and `a_x ∘ w_Y` (at `yT`) takes the slot of `a` named by the code of `v` to the slot of `a'` named by the name of
the run. -/
theorem plusHiddenName_leaf_on {r : Record} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) c = some (⟨[], [], E⟩, ps)}
    {Lab : ℕ → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {SV : ℕ → ℕ → Prop}
    (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) c)
    (hd : 0 < 𝐝) {m : ℕ} (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m)
    (hmT : m < nTurns (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) c)
    {p : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) c m = some p)
    (hD : (𝐃𝐠).PathsWF) {Y : ℕ} (hleaf : (𝐃𝐠).progNode Y = .leaf) {x0 : Occ} (hx0 : ((𝐃𝐠).path Y).head? = some x0)
    {x : Occ} (hx : x ∈ (𝐃𝐠).path Y) (hfl : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y)
    (hlab : Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y)
    (hcar : ∀ x', (x', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
      c 0 0 → x' = 𝐱₁)
    (hone : ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)),
      (x₀, v) ∈ varLetters c 0 0 → (x₀', v') ∈ varLetters c 0 0 →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) c x₀ s x₁ →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) c x₀' s' x₁' →
      (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns c 0 0 →
      (x₁', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns c 0 0 →
      x₀ = x₀')
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
    (yT : List (Fin 𝐝))
    (hLab : ∀ P c' ch d b, Record.slotOf (concreteCat X) (recordKit X Cp.tagPeriod) r P c' = some (ch, d, b) →
      ch < P → ∀ p < ((runWs X Cp r).word ch).length, Lab ch p →
        Lab P (d + if b then ((runWs X Cp r).word ch).length - 1 - p else p))
    (hLeaf : ∀ Y, Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y → Lab Y 0)
    (hent : Record.EntriesOn (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) Lab c lm)
    (hS : Record.StrandsOn (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) Lab c lm SV
      (List.ofFn (plusCodes (runWs X Cp r) hE z)) yT)
    {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)}
    (he : LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) c e s₀ 𝐱₁)
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      SymPlGH.Paper.WalkTransport.Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (List.ofFn (plusCodes (runWs X Cp r) hE z)))
        d₁ d₂) :
    ∃ (x₀ : ℕ × ℕ) (v : ℕ) (a a' : Fin (𝐓𝐃).letters),
      (x₀, v) ∈ varLetters c 0 0 ∧ SV Y v ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 c 0 x₀ a ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 c 0 𝐱₁ a' ∧
      ∀ hn : slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v < (𝐓𝐃).slots ((𝐓𝐃).letterSort a),
        ∃ h' : (plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val < (𝐓𝐃).slots ((𝐓𝐃).letterSort a'),
          listHom (concHτ X).act (concHτ X).mul ((𝐃𝐠).aOcc (𝐋𝐯 yT) Y x.1 x.2 * (𝐃𝐠).wLeaf (𝐋𝐯 yT) Y)
              ⟨(𝐓𝐃).letterSort a, ⟨slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v, hn⟩⟩ =
            ⟨(𝐓𝐃).letterSort a', ⟨(plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  obtain ⟨x₀, v, hv, hsv, hpc⟩ := leaf_name_pairChain_on (plusLifts_mate X (routeTyping X) (concExtra X))
    (fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x) (plusTDatum_sort_dual X (routeTyping X) (concExtra X))
    hD hLab hLeaf hent hS hleaf hx0 hx hfl hlab
  obtain ⟨a, a', ha, ha', H⟩ := plusHiddenName_of_pairChain (hE := hE) hpass hd hm hfirst hmT hp hcar hone hv z hpc he
    hbase
  exact ⟨x₀, v, a, a', hv, hsv, ha, ha', H⟩

set_option maxHeartbeats 4000000 in
/-- **The name of the run at a turn of a closed text `c` with one start per run, carried by the image of the letter of
a labelled leaf** (Lemma 14.47, along the chains of `c`): as `plusHiddenName_leaf_on`, when every run of `c` has one
start (`PlusOneStart`) and the image `𝐱₁` of the letter of `Y` at `x` carries the turn index `m`. -/
theorem plusHiddenName_leaf_reach {r : Record} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) c = some (⟨[], [], E⟩, ps)}
    {Lab : ℕ → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {SV : ℕ → ℕ → Prop}
    (hone : PlusOneStart X (runWs X Cp r) c) {m : ℕ} (hm : m < (𝐰𝐜).length)
    (hD : (𝐃𝐠).PathsWF) {Y : ℕ} (hleaf : (𝐃𝐠).progNode Y = .leaf) {x0 : Occ} (hx0 : ((𝐃𝐠).path Y).head? = some x0)
    {x : Occ} (hx : x ∈ (𝐃𝐠).path Y) (hfl : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y)
    (hlab : Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y)
    (ht : (𝐱₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns c 0 0)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
    (yT : List (Fin 𝐝))
    (hLab : ∀ P c' ch d b, Record.slotOf (concreteCat X) (recordKit X Cp.tagPeriod) r P c' = some (ch, d, b) →
      ch < P → ∀ p < ((runWs X Cp r).word ch).length, Lab ch p →
        Lab P (d + if b then ((runWs X Cp r).word ch).length - 1 - p else p))
    (hLeaf : ∀ Y, Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y → Lab Y 0)
    (hent : Record.EntriesOn (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) Lab c lm)
    (hS : Record.StrandsOn (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) Lab c lm SV
      (List.ofFn (plusCodes (runWs X Cp r) hE z)) yT) :
    ∃ (x₀ : ℕ × ℕ) (v : ℕ) (a a' : Fin (𝐓𝐃).letters),
      (x₀, v) ∈ varLetters c 0 0 ∧ SV Y v ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 c 0 x₀ a ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 c 0 𝐱₁ a' ∧
      ∀ hn : slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v < (𝐓𝐃).slots ((𝐓𝐃).letterSort a),
        ∃ h' : (plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val <
            (𝐓𝐃).slots ((𝐓𝐃).letterSort a'),
          listHom (concHτ X).act (concHτ X).mul ((𝐃𝐠).aOcc (𝐋𝐯 yT) Y x.1 x.2 * (𝐃𝐠).wLeaf (𝐋𝐯 yT) Y)
              ⟨(𝐓𝐃).letterSort a, ⟨slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v, hn⟩⟩ =
            ⟨(𝐓𝐃).letterSort a', ⟨(plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z
              (𝐰𝐜)[m]).val, h'⟩⟩ := by
  obtain ⟨x₀, v, hv, hsv, s, hs, a, a', ha, ha', -, hf⟩ := leaf_name_pairChain_on
    (plusLifts_mate X (routeTyping X) (concExtra X))
    (fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x) (plusTDatum_sort_dual X (routeTyping X) (concExtra X))
    hD hLab hLeaf hent hS hleaf hx0 hx hfl hlab
  have hname := plusHiddenName_reach (hE := hE) (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, hE⟩)) hone z hm
    hv hs ht
  refine ⟨x₀, v, a, a', hv, hsv, ha, ha', fun hn => ?_⟩
  obtain ⟨hn', hΦ⟩ := hf _ hn
  exact ⟨hname ▸ hn', hΦ.trans (Sigma.ext rfl (heq_of_eq (Fin.ext hname.symm)))⟩

end SymPlGH.Paper.Decorations
