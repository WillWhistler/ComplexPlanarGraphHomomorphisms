module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeamFacts
public import SymPlGH.Paper.Section14PlusSeamKeyFactsOn

/-!
# The facts of the discs of the keys at the disc of the root with the seams (proof of Lemma 14.36)

Where the wires of the seams exist, the disc `Δ'` of the root of a closed record with the seams at the maps of rotated
forms is valid, has the empty front, its parts denote their values on listed letters and its pairings are closings or
rotations (`discAt'_valid`, `discAt'_front_nil`, `discAt'_partsDen`, `discAt'_plusPairings`). So, at the closed text of
the expansion of the term of `Δ'`:

* `plusFrontKinds_keys_discAt'`: the readers at the front variables of every key of the list of the fold of `Δ'` are
  the letters of the front of its disc at their lifts;
* `plusKeyDiscOn_facts_discAt'`: **every key of the list of the fold of `Δ'` stands in the text and its disc has the
  facts of Lemma 14.36**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit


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
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

set_option maxHeartbeats 4000000 in
/-- **The readers at the front variables of every key of the disc of the root with the seams are the letters of the
front of its disc at their lifts** (Lemmas 13.17, 14.43, 14.44, in the proof of Lemma 14.36): where the wires of the
seams exist, at the closed expression `E` of the expansion of the term of the disc `Δ'` of the root with the seams. -/
theorem plusFrontKinds_keys_discAt' (r₀ : Record) {dimE : ℕ → ℕ} {kit : RecordKit} {wk : ℕ → Word} {m : ℕ}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature}
    {cands : Bool → List Letter}
    (H : ValueHyps (concreteCat X) dimE kit wk m leg r₀) (hnc : NoColourLegs (concreteCat X) kit r₀)
    (hrot : RotLaws (concreteCat X) dimE kit) (hS : SeamWiresExist (concreteCat X) r₀.program cands)
    {root : ℕ} (hroot : root < r₀.exprs.length) (htgt : (nodeValue kit r₀ root).tgt = [])
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) leg cands kit r₀ root = some Δ') {E : Expr (𝐔).signature [] []}
    {ps : List ℕ}
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program (Δ'.term (𝐊 r₀))) = some (⟨[], [], E⟩, ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ' leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ'.term (𝐊 r₀))))) :
    FrontKinds (𝐓𝐋𝐔) E 1 k.2.2.1 ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (plusKeyFrontVars X r₀ E leaf Δ' k.2.1) :=
  plusFrontKinds_keys_on X r₀ H.pieces leaf (discAt'_valid H hnc hS hroot hΔ')
    (discAt'_front_nil H hnc hrot hS hroot htgt hΔ') (discAt'_partsDen H hnc hrot hS hroot hΔ')
    (discAt'_plusPairings H hnc hrot hS hroot hΔ') hR hk

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at the disc of the root with the seams** (Lemma 14.36,
with Lemmas 14.43, 14.50, 14.55): where the wires of the seams exist, at a closed text `t` whose closed expression is
the expansion of the term of the disc `Δ'` of the root of a closed record with the seams, every key of the list of the
fold of `Δ'` stands in the text and its disc has the facts of Lemma 14.36. -/
theorem plusKeyDiscOn_facts_discAt' {words : List GroupWordNode}
    (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ} {kit : RecordKit} {wk : ℕ → Word} {m : ℕ}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature}
    {cands : Bool → List Letter}
    (H : ValueHyps (concreteCat X) dimE kit wk m leg r₀) (hnc : NoColourLegs (concreteCat X) kit r₀)
    (hrot : RotLaws (concreteCat X) dimE kit) (hS : SeamWiresExist (concreteCat X) r₀.program cands)
    (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {root : ℕ} (hroot : root < r₀.exprs.length) (htgt : (nodeValue kit r₀ root).tgt = [])
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) leg cands kit r₀ root = some Δ')
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ'.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ'.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ' (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ'.term (𝐊 r₀))))) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscOn X (plusRouteHidOn X) fr dfl r₀ t k (words := words)).Facts N := by
  have hf0 := discAt'_front_nil H hnc hrot hS hroot htgt hΔ'
  refine plusKeyDiscOn_facts_of_list_partsAt' X fr dfl r₀ t hws H.pieces leg cands hroot hwt hwo hΔ'
    (discAt'_valid H hnc hS hroot hΔ') ?_ (discAt'_partsDen H hnc hrot hS hroot hΔ') hR hN hk
  intro a ha
  rw [hf0] at ha
  exact absurd ha List.not_mem_nil

end Keys

end SymPlGH.Paper.Section14Record
