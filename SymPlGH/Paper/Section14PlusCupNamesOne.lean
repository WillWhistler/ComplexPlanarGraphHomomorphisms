module

public import SymPlGH.Paper.Section14PlusCupNames
public import SymPlGH.Paper.Section14PlusOneStart

/-!
# Two turn coordinates carried by one letter carry one name, at one label per run (Lemma 14.47)

With one label per run of the text, at its start (`PlusOneStart`): the letters of readers of variables joined by chains
to a letter carrying one turn coordinate are one letter. So two turn coordinates carried by one letter, such as the
two readers of a read cup or a read cap, carry the same name (`plusHiddenName_eq_of_carrier_oneStart`, from
`plusHiddenName_eq_of_carrier`).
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
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
 

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X)) (plusWp X (routeTyping X) (concExtra X) ws) c
/-- The move along a chain of letters of the text at a text tuple. -/
local notation "𝐂𝐓" => chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws)
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws) (plusX X (routeTyping X) (concExtra X)) ws 1 c
/-- The darts of the chains of letters of the text. -/
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c
/-- The moves of the darts of the chains of letters of the text at a text tuple. -/
local notation "𝐝𝐰" => chainDartW (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws)
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws) (plusX X (routeTyping X) (concExtra X)) ws 1 c

variable {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)}


set_option maxHeartbeats 4000000 in
/-- **Two turn coordinates carried by one letter carry one name, at one label per run** (Lemma 14.47: a letter and its
dual have one name): as `plusHiddenName_eq_of_carrier`, the readers of the two chains being one letter by
`PlusOneStart` at the coordinate `m` carried by `x₁`. -/
theorem plusHiddenName_eq_of_carrier_oneStart (hO : PlusOneStart X ws c)
    (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws c) (hd : 0 < 𝐝) {m m' : ℕ}
    (hm : m < (𝐰𝐜).length) (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m)
    (hmT : m < nTurns (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) c)
    (hm' : m' < (𝐰𝐜).length) (hfirst' : (𝐰𝐜).idxOf (𝐰𝐜)[m'] = m')
    (hmT' : m' < nTurns (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) c) {p p' : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X (routeTyping X) (concExtra X) ws c m = some p)
    (hp' : plusChainAt X (routeTyping X) (concExtra X) ws c m' = some p') {x₁ : ℕ × ℕ}
    (hx₁ : (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0)
    (hcar : ∀ x, (x, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0 → x = x₁)
    (hcar' : ∀ x, (x, m') ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0 → x = x₁)
    (z : 𝒵) {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)}
    (he : LetterChainOK ws (plusPasses ws) c e s₀ x₁)
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (List.ofFn (plusCodes ws hE z))) d₁ d₂) :
    plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m] = plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m'] :=
  plusHiddenName_eq_of_carrier hpass hd hm hfirst hmT hm' hfirst' hmT' hp hp' hcar hcar'
    (fun x₀ x₀' v v' s s' hv hv' hs hs' => hO.1 x₀ x₀' x₁ x₁ v v' m s s' hv hv' hs hs' hx₁ hx₁) z he hbase

end SymPlGH.Paper.Section14Record
