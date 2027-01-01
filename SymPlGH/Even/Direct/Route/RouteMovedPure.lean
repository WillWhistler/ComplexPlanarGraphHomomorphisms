module

public import SymPlGH.Even.Direct.Route.RoutePiecesPure

/-!
# The moved pieces of the keys are pure

Section 14 (the compilation reads its words at the addresses of a compressed
program carrying the same decorated words) and Lemmas 14.36 and 14.37 (Section 14: the rails are put back at their
places).

A pure piece moved by a map of nodes to a node of the compressed program with the same word is pure in the compressed
program followed by the standalone nodes of the positions with sharing (`moveOrigins_pure`; the move of the pieces
through the address map of a table, `movePiece (KeyRuns.phiOf tab)`, is such a map). So the pieces read at the origins
of the keys and inputs of the route, moved to the compressed program, are pure (`routeMovedOrigins_pure`,
`routeMovedInputs_pure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Moved

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **Pure pieces moved to nodes of the compressed program with the same words are pure** in the compressed program
followed by the standalone nodes of the positions with sharing (Lemma 14.34). -/
theorem moveOrigins_pure (S : SharedPositions R₀) {Pc P₀ : DecoProgram} {rail : Letter → Bool} (ψ : ℕ → ℕ)
    (f : KeyPiece R₀ → KeyPiece R₀) (hfl : ∀ s, f (.inl s) = .inl s)
    (hfr : ∀ w b s e i, f (.inr (w, b, s, e, i)) = .inr (ψ w, b, s, e, i))
    {origs : List (ℕ × List (KeyPiece R₀))} (hpure : ∀ x ∈ origs, ∀ q ∈ x.2, PiecePure P₀ rail q)
    (hmv : ∀ x ∈ origs, ∀ w b s e i, (.inr (w, b, s, e, i) : KeyPiece R₀) ∈ x.2 →
      ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w) :
    ∀ x ∈ origs.map (fun t => (t.1, t.2.map f)), ∀ q ∈ x.2, PiecePure (compactProg S Pc) rail q := by
  intro x hx q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  cases q₀ with
  | inl s => rw [hfl]; trivial
  | inr y =>
      obtain ⟨w, b, s, e, i⟩ := y
      obtain ⟨hlt, hw⟩ := hmv t ht w b s e i hq₀
      rw [hfr]
      refine PiecePure.moved (P := P₀) (w := w) ?_ (hpure t ht _ hq₀)
      rw [compactProg, DecoProgram.word_append _ _ hlt, hw]

end Moved

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The pieces at the origins of the keys of the route, moved to the compressed program, are
pure** (Lemmas 14.36 and 14.37): every entry of the table of origins reads the pieces of an origin
at the respelled terminal state, and the
address map carries each node of a piece to a node of the compressed program with the same word. -/
theorem routeMovedOrigins_pure {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (RD).readerCount a) (S : SharedPositions (RD)) (Pc : DecoProgram) (ψ : ℕ → ℕ)
    (f : KeyPiece (RD) → KeyPiece (RD)) (hfl : ∀ s, f (.inl s) = .inl s)
    (hfr : ∀ w b s e i, f (.inr (w, b, s, e, i)) = .inr (ψ w, b, s, e, i)) {origs : List (ℕ × List (KeyPiece (RD)))}
    (horig : ∀ x ∈ origs, ∃ o, x.2 = CutGraph.originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO
      (routeRail X) (respellState p) o)
    (hmv : ∀ x ∈ origs, ∀ w b s e i, (.inr (w, b, s, e, i) : KeyPiece (RD)) ∈ x.2 →
      ψ w < Pc.length ∧ Pc.word (ψ w) = ((routeDeco X p).prog (respellState p)).word w) :
    ∀ x ∈ origs.map (fun t => (t.1, t.2.map f)), ∀ q ∈ x.2, PiecePure (compactProg S Pc) (routeRail X) q :=
  moveOrigins_pure S ψ f hfl hfr (fun x hx q hq => by
    obtain ⟨o, ho⟩ := horig x hx
    rw [ho] at hq
    exact (CutGraph.routePieces_pure X hT hprobes typed hlabels hcaps hcups hpos).1 o q hq) hmv

/-- **The pieces at the inputs of the route, moved to the compressed program, are pure.** -/
theorem routeMovedInputs_pure {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (RD).readerCount a) (S : SharedPositions (RD)) (Pc : DecoProgram) (ψ : ℕ → ℕ)
    (f : KeyPiece (RD) → KeyPiece (RD)) (hfl : ∀ s, f (.inl s) = .inl s)
    (hfr : ∀ w b s e i, f (.inr (w, b, s, e, i)) = .inr (ψ w, b, s, e, i)) {origs : List (ℕ × List (KeyPiece (RD)))}
    (horig : ∀ x ∈ origs, ∃ o, x.2 = CutGraph.inputPieces (R := RD) (routeTableSide X).NT (routeDeco X p) TL
      (respellState p) o)
    (hmv : ∀ x ∈ origs, ∀ w b s e i, (.inr (w, b, s, e, i) : KeyPiece (RD)) ∈ x.2 →
      ψ w < Pc.length ∧ Pc.word (ψ w) = ((routeDeco X p).prog (respellState p)).word w) :
    ∀ x ∈ origs.map (fun t => (t.1, t.2.map f)), ∀ q ∈ x.2, PiecePure (compactProg S Pc) (routeRail X) q :=
  moveOrigins_pure S ψ f hfl hfr (fun x hx q hq => by
    obtain ⟨o, ho⟩ := horig x hx
    rw [ho] at hq
    exact (CutGraph.routePieces_pure X hT hprobes typed hlabels hcaps hcups hpos).2 o q hq) hmv

end Route

end SymPlGH.Record.Direct
