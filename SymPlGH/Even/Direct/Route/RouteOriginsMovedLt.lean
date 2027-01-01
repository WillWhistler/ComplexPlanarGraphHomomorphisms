module

public import SymPlGH.Even.Direct.Route.RouteLiveOrigins
public import SymPlGH.Even.Direct.Route.RouteStartsRoute
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Replay.ReplayOracleCap

/-!
# The moved pieces of the origins of the keys of the route lie in its compressed program

Lemmas 14.36 and 14.37 (Section 14).

The address map of the compressed program of the route moves every stretch of the pieces of the origins of its keys to
a node of the compressed program (`routeOrigins_movedLt`): each stretch reads a live node, which the address map moves
with its decorated word (`routeOrigins_movedW`). This is the hypothesis `hw` of `refsIn_routeFamOr_sorts` at the table
of origins of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every stretch of the pieces of the origins of the keys of the route, moved by the address map of the compressed
program, lies in the compressed program** (Lemmas 14.36 and 14.37): at the respelled terminal state of the route,
for every table of origins `routeOrigins X p hpos ks` (the table of origins of the tracking elimination among them). -/
theorem routeOrigins_movedLt {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (ks : List (ℕ × CutGraph.KeyOrigin)) :
    ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈
      ((moveOrigins (routeTab X p) (routeOrigins X p hpos ks)).lookup off).getD [] →
        w < (routePc X p).length := by
  intro off w b s e y h
  have hmv := routeOrigins_movedW X hT hprobes typed hlabels hLC (routeKeyWord_ok X hT hprobes typed hlabels) hpos ks
  unfold moveOrigins at h
  rw [lookup_map_snd] at h
  cases hl : (routeOrigins X p hpos ks).lookup off with
  | none => simp [hl] at h
  | some ps =>
    rw [hl] at h
    simp only [Option.map_some, Option.getD_some, List.mem_map] at h
    obtain ⟨q₀, hq₀, hq⟩ := h
    rcases q₀ with s₀ | ⟨w₀, b₀, s₁, e₀, y₀⟩
    · simp [movePiece] at hq
    · simp only [movePiece, Sum.inr.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      exact (hmv off w₀ b₀ s₁ e₀ y₀ (by rw [hl]; exact hq₀)).1

end Route

end SymPlGH.Record.Direct
