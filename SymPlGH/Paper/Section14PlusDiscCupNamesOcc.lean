module

public import SymPlGH.Paper.Section14PlusDiscCupNames
public import SymPlGH.Paper.Section14PlusDiscNamesCorr

/-!
# The name of the run at a turn of another closed text, at the occurrence of a labelled leaf (Lemma 14.47)

Let `c` be a closed text of the word program of the expansion of a record with one start per run, and let every letter
off the colour wires of an occurrence of a node of `D⁺` have a letter of `c` corresponding to it at every admissible
pair of text tuples (`Record.TotalA`). At a turn index `m` of `c` whose carrier is the image, under the letter map
`Record.lmA`, of the letter of a labelled leaf `Y` at its occurrence `x` (`Record.occOn`), the name of the run at an
admissible pair of the codes of a tuple `z` of `c` and a text tuple `yT` of the record is the slot that `a_x ∘ w_Y`
(at `yT`) takes the code of the start variable of `Y` in `c` to (`plusHiddenName_occOn`).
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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra
  X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) c
local notation "𝐋𝐯" => Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
local notation "𝐥𝐦" => Record.lmA (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X)
  (plusAct X (routeTyping X) (concExtra X)) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) κrel c Adm

set_option maxHeartbeats 4000000 in
/-- **The name of the run at a turn of a closed text `c` at the occurrence of a labelled leaf** (Lemma 14.47, along the
chains of `c`): when every run of `c` has one start, `κrel` relates at most one variable of `c` to a variable of `D⁺`,
and every letter off the colour wires of an occurrence of a node has a letter of `c` corresponding to it at every
admissible pair (`Record.TotalA`), at a turn index `m` of `c` with the occurrence `(Y, x)` of a labelled leaf
(`Record.occOn` for the letter map `Record.lmA`), and at an admissible pair of the codes of the tuple `z` of `c` and a
text tuple `yT` of the record at which Lemma 14.47 holds: the reader `x₀` of a variable `v` of `c` related by `κrel` to
the variable of a start of `D⁺` has a typed letter `a`, the carrier a typed letter `a'`, and `a_x ∘ w_Y` (at `yT`)
takes the slot of `a` named by the code of `v` to the slot of `a'` named by the name of the run. -/
theorem plusHiddenName_occOn {r : Record} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) c = some (⟨[], [], E⟩, ps)}
    {κrel : ℕ → ℕ → Prop} {Adm : List (Fin 𝐝) → List (Fin 𝐝) → Prop}
    (hone : PlusOneStart X (runWs X Cp r) c)
    (hκ : ∀ vD vD' vT, κrel vD vT → κrel vD' vT → vD = vD')
    (hT : Record.TotalA (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (plusAct X (routeTyping X) (concExtra X))
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) κrel c Adm)
    {m : ℕ} (hm : m < (𝐰𝐜).length) {Y : ℕ} {x : Occ}
    (hocc : Record.occOn (concreteCat X) (recordKit X Cp.tagPeriod) r c (𝐥𝐦) (𝐜𝐮) m = some (Y, x))
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
    (yT : List (Fin 𝐝)) (hA : Adm (List.ofFn (plusCodes (runWs X Cp r) hE z)) yT)
    (h47 : Lemma1447At X Cp r yT) :
    ∃ (x₀ : ℕ × ℕ) (v : ℕ) (a a' : Fin (𝐓𝐃).letters),
      (x₀, v) ∈ varLetters c 0 0 ∧ Record.svD (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X)
        (plusAct X (routeTyping X) (concExtra X)) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) κrel yT Y v ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 c 0 x₀ a ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 c 0
        (𝐥𝐦 (blockLetter (runWs X Cp r) Y (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r x) 0)) a' ∧
      ∀ hn : slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v < (𝐓𝐃).slots ((𝐓𝐃).letterSort a),
        ∃ h' : (plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val <
            (𝐓𝐃).slots ((𝐓𝐃).letterSort a'),
          listHom (concHτ X).act (concHτ X).mul ((𝐃𝐠).aOcc (𝐋𝐯 yT) Y x.1 x.2 * (𝐃𝐠).wLeaf (𝐋𝐯 yT) Y)
              ⟨(𝐓𝐃).letterSort a, ⟨slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v, hn⟩⟩ =
            ⟨(𝐓𝐃).letterSort a', ⟨(plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z
              (𝐰𝐜)[m]).val, h'⟩⟩ := by
  obtain ⟨hleaf, hlab, hx, ht⟩ := occOn_spec hocc
  obtain ⟨x0, hx0⟩ := RibbonDiagram.head?_some_of_mem hx
  have hfl : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y := by
    obtain ⟨c₀, o, hn, -⟩ := hlab
    have h1 := word_letter_len (ws := Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) hn
    unfold Record.flen
    omega
  exact plusHiddenName_leaf_reach X hone hm h47.1 hleaf hx0 hx hfl hlab ht z yT
    (fun _ _ _ _ _ hs hch _ hp hl => labD_part hs hch hp hl) (fun _ h => labD_leaf h)
    (entriesOn_of_totalA hT hA)
    (strandsOn_of_totalA (plusLifts_mate X (routeTyping X) (concExtra X))
      (fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x)
      (plusTDatum_sort_dual X (routeTyping X) (concExtra X)) h47.2.1 hκ hT hA)

end SymPlGH.Paper.Decorations
