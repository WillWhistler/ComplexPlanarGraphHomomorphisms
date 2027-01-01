module

public import SymPlGH.Paper.Section14PlusC3BendRootOn
public import SymPlGH.Paper.Section14PlusC3PairAllOn
public import SymPlGH.Paper.Section14PlusSeamKeyFactsRoot
public import SymPlGH.Paper.Section14DiscP2SeamRun
public import SymPlGH.Paper.Section14PlusSeamRotSafe
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamClosed
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit

/-!
# The facts of the disc of the root with seams at an outcome of the run (proof of Lemma 14.36, Rule 3)

At an outcome `(r, root)` of the run of the concrete parts, the disc `Δ'` of the node `root` with the seams has the
facts taken by the values of the keys of bends and of pairings at the closed text of its flattened term: the piece
hypotheses, validity, the empty front, the parts denoting their values, the pairings (Lemma 14.43) and their safety for
the readout marker (`plusRootDisc'_facts`); the disc data of every key of its list at every closed text of its flattened
term (`plusRootDisc'_keyData`); and the turn letters off the colour turns linked to variables (Lemma 14.55,
`plusRootDisc'_linked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Exist

attribute [local instance] Classical.propDecidable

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
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The kit of the record. -/
local notation "𝐊𝐤" => recordKit X Cp.tagPeriod

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of the root with seams at an outcome of the run**: piece hypotheses, validity, the empty
front, the parts denoting their values, the pairings closings or rotations (Lemma 14.43), the pairings safe for the
readout marker, and the node of the root a node of the record with no target. -/
theorem plusRootDisc'_facts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (𝐊𝐤) r) (plusSeamCands X) (𝐊𝐤) r root =
      some Δ') :
    PieceHyps (concreteCat X) r.program (routeTable X (routeTyping X)).alphabet.dim ∧ Δ'.Valid (𝐊 r) ∧
      Δ'.front (𝐊 r) = [] ∧ PartsDen (concreteCat X) r.program (Δ'.term (𝐊 r)) ∧
      PlusPairings (concreteCat X) r.program Δ' ∧
      Δ'.SafePairs (𝐊 r) (fun a : Letter => a.1 ∈ (concreteCat X).oldNames) ∧
      root < r.exprs.length ∧ (nodeValue (𝐊𝐤) r root).tgt = [] := by
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hΔ, -⟩ := discAt'_exists hS hΔ'
  obtain ⟨hH, -, hlt, -, -⟩ := p2_run_facts H h hΔ
  obtain ⟨-, -, -, -, -, -, -, hroot, -, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have ht' : (nodeValue (𝐊𝐤) r root).tgt = [] := by rw [← hroot]; exact ht
  have hrot := route_rotLaws X Cp.tagPeriod
  refine ⟨hH.value.pieces, discAt'_valid hH.value hH.noColour hS hlt hΔ',
    discAt'_front_nil hH.value hH.noColour hrot hS hlt ht' hΔ',
    discAt'_partsDen hH.value hH.noColour hrot hS hlt hΔ', discAt'_plusPairings hH.value hH.noColour hrot hS hlt hΔ',
    ?_, hlt, ht'⟩
  exact (Record.partsAt'_safePairs (concreteCat X) (Record.discLeg (concreteCat X) (𝐊𝐤) r) (cands := plusSeamCands X)
    (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X)) hH.value.typed root hlt).1 Δ'
    (by rw [← discAt'_eq_partsAtWith]; exact hΔ')

set_option maxHeartbeats 4000000 in
/-- **The disc data of every key of the list of the disc of the root with seams** (Lemma 14.36, with Lemmas 14.43,
14.50, 14.55) at every closed text of its flattened term, at the names of the runs. -/
theorem plusRootDisc'_keyData {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (𝐊𝐤) r) (plusSeamCands X) (𝐊𝐤) r root =
      some Δ')
    {words : List GroupWordNode} (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r))))) :
    ∃ d : PlusDiscAtDataOn X r t, d.Valid (plusHidOn X r t) k := by
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hΔ, -⟩ := discAt'_exists hS hΔ'
  obtain ⟨hH, -, hlt, -, -⟩ := p2_run_facts H h hΔ
  obtain ⟨-, -, -, -, -, -, -, ht'⟩ := plusRootDisc'_facts X H h hΔ'
  exact (plusKeyDiscOn_facts_discAt' X (words := words) fr dfl r t rfl hH.value hH.noColour
    (route_rotLaws X Cp.tagPeriod) hS hH.value.typed (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X)) hlt ht'
    hΔ' t.hE (N := (Δ'.family.map fun e => e.1.port.length).sum)
    (fun e he => List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => e.1.port.length) he)) hk).1

set_option maxHeartbeats 4000000 in
/-- **The turn letters of the flattened term of the disc of the root with seams off the colour turns are linked to
variables** (Lemma 14.55), where the flattened term expands to a closed expression. -/
theorem plusRootDisc'_linked {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (𝐊𝐤) r) (plusSeamCands X) (𝐊𝐤) r root =
      some Δ')
    {E : Expr (𝐔).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
      (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))) = some (⟨[], [], E⟩, ps)) :
    ∀ x₁ m, (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
        (letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) 𝐥𝐨 (𝐡𝐝)) plusTabTurns
        (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))) 0 0 →
      ¬ ColourTurnC (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X))) r.program
          (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))) x₁ →
        VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r)
          (flatten (concreteCat X) r.program (Δ'.term (𝐊 r))) x₁ :=
  p2_run' H h hΔ' hE (letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) 𝐥𝐨 (𝐡𝐝))

end SymPlGH.Paper.Section14Record
