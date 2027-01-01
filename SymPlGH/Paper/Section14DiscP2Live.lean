module

public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14DiscHiddenFidelity

/-!
# The turns named by the chains are the live turns off the colour wires (Section 14.10, Lemma 14.55 (b))

A turn coordinate carried by a letter linked to a variable of the text has a chain (`plusChainAt_isSome`), so the turn
that a turn tuple compatible at the root lift reads there is the turn of `plusDiscTurns`
(`plusDiscTurns_live_of_linked`). At the closed record of an outcome of the run every turn letter of the expansion
along the disc of the root off the colour wires is linked to a variable (`p2_run`); so at every such turn the turn of
`plusDiscTurns` is the live turn (`plusDiscTurns_live_run`): the code `0` of the turns without a chain is read at
no turn off the colour wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

/-- **A turn coordinate carried by a letter linked to a variable of the text has a chain.** -/
theorem plusChainAt_isSome {x₁ : ℕ × ℕ} {m : ℕ}
    (hx : (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0)
    (hv : VarLinked (P := plusDataAt X R ex) ws c x₁) : (plusChainAt X R ex ws c m).isSome := by
  have hv' : ∃ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters c 0 0 ∧
      Relation.EqvGen (fun x y => ∃ st, StepJoins ws (plusPasses ws) c st x y) x₀ x₁ := hv
  obtain ⟨x₀, v, hv0, hl⟩ := hv'
  obtain ⟨s, hs⟩ := stepLinked_letterChain (P := plusDataAt X R ex) ws (plusPasses ws) c hl
  have hex : ∃ (p : ℕ × List (FlowStep × Bool)) (x₀ x₁ : ℕ × ℕ), (x₀, p.1) ∈ varLetters c 0 0 ∧
      LetterChainOK ws (plusPasses ws) c x₀ p.2 x₁ ∧
        (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 := ⟨(v, s), x₀, x₁, hv0, hs, hx⟩
  unfold plusChainAt
  rw [dif_pos hex]
  rfl

/-- **At a turn coordinate carried by a letter linked to a variable of the text the live turn is the turn of the
chains** (Lemma 14.55 (b)): on `Inv`, every turn tuple of one turn per turn coordinate that is strand-compatible at the
root lift with the codes of the tuple reads there the turn of `plusDiscTurns`. -/
theorem plusDiscTurns_live_of_linked (carries : Fin (plusRD X R ex).signature.coupons → Bool)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z)
    (t : List (Fin 𝐝)) (ht : t.length = (𝐰𝐜).length)
    (hc : (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (𝐜𝐮) (plusCouponOutLS X R ex) carries
      (plusTabC X R ex ws) (plusTabF X R ex ws) 1 c (List.ofFn (plusCodes ws hE z)) t [])
    {x₁ : ℕ × ℕ} {m : ℕ} (hx : (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0)
    (hv : VarLinked (P := plusDataAt X R ex) ws c x₁) :
    t[m]? = (plusDiscTurns ws hE z)[m]? :=
  plusDiscTurns_fidelity_inv carries hz t ht hc (plusChainAt_isSome hx hv)

end Plus

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐞𝐱) (plusLo X 𝐑 𝐞𝐱)
  ((plusCore X 𝐑 𝐞𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐞𝐱)
/-- The program of the expansion of the record. -/
local notation "𝐰𝐬" => 𝐂.plusProgram r.program
/-- The expansion along the disc of the root. -/
local notation "𝐜𝐜" => (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ) :)
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X 𝐑 𝐞𝐱) (le_refl _) E
  (CExpr.selectOf (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE) j) → Fin (plusTDatum X 𝐑 𝐞𝐱).slotWidth
local notation "𝐰𝐜" => wordCoords 𝐰𝐬 (plusX X 𝐑 𝐞𝐱) (plusWp X 𝐑 𝐞𝐱 𝐰𝐬) 𝐜𝐜

/-- **The turns of the root named by the chains are the live turns at every turn off the colour wires**
(Lemma 14.55 (b)), at the closed record of an outcome of the run, read with the legs of its discs: at every turn
coordinate carried by a turn letter of the expansion along the disc of the root off the colour wires, on `Inv`, every
turn tuple of one turn per turn coordinate that is strand-compatible at the root lift with the codes of the tuple reads
the turn of `plusDiscTurns`. -/
theorem plusDiscTurns_live_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ}
    (hΔ : Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ)
    {E : Expr (plusRD X 𝐑 𝐞𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 𝐜𝐜 = some (⟨[], [], E⟩, ps))
    (carries : Fin (plusRD X 𝐑 𝐞𝐱).signature.coupons → Bool)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 hE words z)
    (t : List (Fin 𝐝)) (ht : t.length = (𝐰𝐜).length)
    (hc : (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐞𝐱) (inPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬)
      (outPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬) (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐞𝐱) carries
      (plusTabC X 𝐑 𝐞𝐱 𝐰𝐬) (plusTabF X 𝐑 𝐞𝐱 𝐰𝐬) 1 𝐜𝐜 (List.ofFn (plusCodes 𝐰𝐬 hE z)) t [])
    {x₁ : ℕ × ℕ} {m : ℕ} (hx : (x₁, m) ∈ turnLetters (plusX X 𝐑 𝐞𝐱) 𝐰𝐬 (𝐜𝐮) plusTabTurns 𝐜𝐜 0 0)
    (hnc : ¬ ColourTurnC 𝐂 r.program 𝐜𝐜 x₁) :
    t[m]? = (plusDiscTurns 𝐰𝐬 hE z)[m]? :=
  plusDiscTurns_live_of_linked carries hz t ht hc hx
    (p2_run H h hΔ (𝐜𝐮) x₁ m hx hnc)

end Run

end SymPlGH.Paper.Section14Record
