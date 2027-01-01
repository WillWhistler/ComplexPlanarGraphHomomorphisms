module

public import SymPlGH.Paper.Section14PlusKeyFactsOn
public import SymPlGH.Paper.Section14PlusSeamRotSafe
public import SymPlGH.Paper.Section14PlusSeamRootFacts

/-!
# The facts of the discs of the keys at the family with the seams (proof of Lemma 14.36)

At the family of discs with the seams at the maps of rotated forms (`rotMapDisc'`), at a closed text of any compressed
expression (the flattened term of the disc of the root), every key of the list of the fold of the disc of a node has
the facts of Lemma 14.36: the seams are local tensors in their ports (C1) and add no pairing, so every listed disc has a
front of old letters (`partsAt'_plusDiscList_old`). At the root, with the disc of the root of the family with the seams
a disc with seams inserted into `D⁺` (`SeamRel`), the disc is valid, its front is empty and its parts denote values
(`seamRoot_valid`, `seamRoot_front_nil`, `seamRoot_partsDen`).

* `plusKeyDiscOn_facts_of_list_partsAt'`: at the disc of a node of the family with the seams;
* `plusKeyDiscOn_facts_seam_root`: **at the disc of the root of the family with the seams**.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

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
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text, for the disc of a node of the family
with the seams** (Lemma 14.36): `plusKeyDiscOn_facts_of_list` when `Δ` is the disc of a node `i` of the family with the
seams at the maps of rotated forms, with a front of old letters. -/
theorem plusKeyDiscOn_facts_of_list_partsAt' {words : List GroupWordNode}
    (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) (cands : Bool → List Letter)
    {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAtWith (concreteCat X) leg kit r₀
      (rotMapDisc' (concreteCat X) r₀.program leg cands kit (r₀.exprLegs kit)) i).disc = some Δ) (hv : Δ.Valid (𝐊 r₀))
    (hf : ∀ a ∈ Δ.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscOn X (plusRouteHidOn X) fr dfl r₀ t k (words := words)).Facts N :=
  plusKeyDiscOn_facts_of_list X fr dfl r₀ t hws h hv
    (fun _ he => (partsAt'_plusDiscList_old (concreteCat X) leg cands hwo hwt hi hΔ hv hf he).1) hdΔ hR hN hk


set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at the disc of the root of the family with the seams**
(Lemma 14.36, with Lemmas 14.43, 14.50, 14.55): at a closed record whose disc `D⁺` of the root is `Δ`, let the disc of
the root of the family with the seams be `Δ'`, a disc with seams inserted into `Δ` whose local tensors denote their
values, and let the closed text `t` be the closed expression of the expansion of the term of `Δ'`. Then every key of
the list of the fold of `Δ'` stands in the text and its disc has the facts of Lemma 14.36. -/
theorem plusKeyDiscOn_facts_seam_root {words : List GroupWordNode}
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
    (hrot : RotLaws (concreteCat X) dimE kit) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {root : ℕ} (hroot : root < r₀.exprs.length) (htgt : (nodeValue kit r₀ root).tgt = [])
    {Q : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Prop}
    {Δ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : Record.discAt (concreteCat X) leg kit r₀ root = some Δ)
    (hΔ' : Record.discAt' (concreteCat X) leg cands kit r₀ root = some Δ') (hrel : SeamRel (𝐊 r₀) Q Δ' Δ)
    (hQ : ∀ l, Q l → PartsDen (concreteCat X) r₀.program l)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ'.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ'.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ' (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ'.term (𝐊 r₀))))) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscOn X (plusRouteHidOn X) fr dfl r₀ t k (words := words)).Facts N := by
  have hv := seamRoot_valid H hnc hroot hΔ hrel
  have hf0 := seamRoot_front_nil H hnc hrot hroot htgt hΔ hrel
  refine plusKeyDiscOn_facts_of_list_partsAt' X fr dfl r₀ t hws H.pieces leg cands hroot hwt hwo hΔ' hv ?_
    (seamRoot_partsDen H hnc hrot hroot hΔ hrel hQ) hR hN hk
  intro a ha
  rw [hf0] at ha
  exact absurd ha List.not_mem_nil

end SymPlGH.Paper.Section14Record
