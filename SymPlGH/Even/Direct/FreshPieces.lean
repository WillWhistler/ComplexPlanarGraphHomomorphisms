module

public import SymPlGH.Even.Direct.Route.RouteListOne
public import SymPlGH.Even.Direct.Replay.ReplayTransportStart
public import SymPlGH.Even.Direct.Route.RouteIslandDecoders

/-!
# The fresh pieces of the owners

Lemma 14.34 (every strand has a start with a variable of the text), Lemma 14.34
(Lemma 14.34: the current arguments of a transport are bounded ends with their own positions), Lemma 14.37
(Lemma 14.37: the island owner reads its chart through the closure).

A table of an owner whose first output starts a strand (`headFresh`: a transport, or a chart whose first output has no
source) has a target whose first piece is a word of one letter (`FreshPiecesAt`). At a state whose list-`1` coupons are
shaped this holds: the new current of a transport is the first piece of its output word, and no owner holds a chart
(`freshPiecesAt_of_shaped`); the old current of a transport is the last piece of its input word
(`lastPieces_of_shaped`). The compiled word program of the drawing keeps the nodes and the words of the drawing at
their addresses, so the readers of the fresh outputs of the compiled node expressions read pieces of one letter
(`FreshPiecesAt.freshPiecesOne_drawing`, the hypothesis `FreshPiecesOne` of the representation of the nodes), and every
such target is not empty with a first piece of one letter (`FreshPiecesAt.heads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The tables of the owners whose first output starts a strand have a first piece of one letter** (Lemma 14.34): at
every coupon of an owner recipe whose label reads its first output (`headFresh`), the first piece of the spine of its
target is a word of one letter. -/
def FreshPiecesAt (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, headFresh transportLabel coreOf chartL c.1 = true →
    HeadOne p.1.1 c.2.2

/-- **A label whose first output starts a strand is the transport label or a chart.** -/
theorem eq_or_chart_of_headFresh {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool} {l : ℕ}
    (h : headFresh transportLabel coreOf chartL l = true) : l = transportLabel ∨ chartL l = true := by
  simp only [headFresh, lineOut, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.1

/-- **A shaped state has the fresh pieces of its owners** (Lemmas 14.34 and 14.37): the new current of a transport is
the first piece of its output word, and no owner holds a chart. -/
theorem freshPiecesAt_of_shaped {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {transportLabel : ℕ}
    {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop}
    {coreShape : ℕ → Word × Word → Prop} {cur : ℕ → Prop} (coreOf : ℕ → Option CoreKind) {p : MacroState}
    (h : p.ListOneShaped T transportLabel tr rail stripShape coreShape cur) :
    FreshPiecesAt transportLabel coreOf (routeChartL T) p := by
  intro v hv r hr c hc hf
  obtain ⟨-, -, -, -, head, nochart, -⟩ := h v hv r hr c hc
  rcases eq_or_chart_of_headFresh hf with e | e
  · exact (head e).1
  · simp only [routeChartL, decide_eq_true_eq] at e
    rcases e with e | e
    · exact absurd e (nochart false)
    · exact absurd e (nochart true)

/-- **The transports of a shaped state read their old current on a last piece of one letter** (Lemma 14.34): at every
transport of an owner recipe the last piece of the spine of its source is a word of one letter. -/
theorem lastPieces_of_shaped {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {transportLabel : ℕ}
    {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop}
    {coreShape : ℕ → Word × Word → Prop} {cur : ℕ → Prop} {p : MacroState}
    (h : p.ListOneShaped T transportLabel tr rail stripShape coreShape cur) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
      ∃ init c', spinePieces p.1.1 c.2.1 = init ++ [c'] ∧ (p.1.1.word c').length = 1 :=
  fun v hv r hr c hc e => ((h v hv r hr c hc).2.2.2.2.1 e).2

/-- The addresses of the drawing lie in the compiled word program. -/
theorem lt_length_compressWords_drawing (p : MacroState) {i : ℕ} (hi : i < p.1.1.length) :
    i < (compressWords drawingProg drawingAddr p).length := by
  obtain ⟨extra, he⟩ := (compressDeco_spec drawingProg drawingAddr p fun s _ => (drawingProg_spec p s.1).1).1
  have hw : (compressWords drawingProg drawingAddr p).length = (compressDeco drawingProg drawingAddr p).length := by
    simp [compressWords, eraseDecorated]
  rw [hw, he]
  simp only [List.length_append, List.length_singleton, drawingProg, liftWords, List.length_map]
  omega

/-- **The readers of the fresh outputs and of the read inputs read pieces of one letter** (Lemma 14.34): over
the flags of the route, the compiled word program of the drawing has, at every owner table reading a fresh output, a
first piece of one letter, and at every transport, whose source ends with a piece of one letter, a last piece of one
letter (`FreshPiecesOne`). -/
theorem FreshPiecesAt.freshPiecesOne_drawing {n : ℕ} {S : CouponSignature n} {NT : NodeTables S}
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) {p : MacroState}
    (h : FreshPiecesAt transportLabel coreOf chartL p)
    (hlast : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
      ∃ init c', spinePieces p.1.1 c.2.1 = init ++ [c'] ∧ (p.1.1.word c').length = 1) :
    FreshPiecesOne NT (compressWords drawingProg drawingAddr p) (drawingRa p) p.1 := by
  intro v hv r hr c hc _
  have hra : ∀ a, a < p.1.1.length → drawingRa p a = a := fun a ha => min_eq_left ha.le
  refine ⟨fun j x hx hflag => ?_, fun j x hx hflag => ?_⟩
  · rw [pieceFlags, hNT, getD_routeFreshFlags] at hflag
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hflag
    obtain ⟨⟨rfl, -⟩, hf⟩ := hflag
    have hh := h v hv r hr c hc hf
    have ha := hh.lt
    have hsp : spinePieces (compressWords drawingProg drawingAddr p) c.2.2 = spinePieces p.1.1 c.2.2 :=
      catSpine_agree c.2.2 _ _ ha (lt_length_compressWords_drawing p ha)
        fun i hi => RouteCoupons.getD_compressWords_drawing p (by omega)
    obtain ⟨c', rest, hs, hc'⟩ := hh
    rw [hra _ ha, hsp, hs] at hx
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    have hmem : c' ∈ catSpine p.1.1 p.1.1.length c.2.2 := by
      show c' ∈ spinePieces p.1.1 c.2.2
      rw [hs]
      exact List.mem_cons_self
    have hca := le_of_mem_catSpine p.1.1 _ c.2.2 c' hmem
    rw [← hx, ← hra c' (by omega), compressWords_drawingRa]
    exact hc'
  · -- a read input: the old current of a transport, the last piece of its source
    rw [pieceInFlags] at hflag
    have hjl : j < (spinePieces (compressWords drawingProg drawingAddr p) (drawingRa p c.2.1)).length := by
      by_contra hjl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hflag
      simp at hflag
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjl, Option.map_some, Option.getD_some,
      hIn] at hflag
    obtain ⟨htr, hjn⟩ := routeInFlags_spec hflag
    obtain ⟨init, c₀, hsp0, hc₀⟩ := hlast v hv r hr c hc htr
    have ha : c.2.1 < p.1.1.length := LastOne.lt ⟨init, c₀, hsp0, hc₀⟩
    have hsp : spinePieces (compressWords drawingProg drawingAddr p) c.2.1 = spinePieces p.1.1 c.2.1 :=
      catSpine_agree c.2.1 _ _ ha (lt_length_compressWords_drawing p ha)
        fun i hi => RouteCoupons.getD_compressWords_drawing p (by omega)
    rw [hra _ ha, hsp, hsp0, List.length_append, List.length_singleton] at hjn
    rw [hra _ ha, hsp, hsp0, show j = init.length by omega, List.getElem?_concat_length, Option.some.injEq] at hx
    have hmem : c₀ ∈ catSpine p.1.1 p.1.1.length c.2.1 := by
      show c₀ ∈ spinePieces p.1.1 c.2.1
      rw [hsp0]
      exact List.mem_append_right _ (List.mem_singleton_self c₀)
    have hca := le_of_mem_catSpine p.1.1 _ c.2.1 c₀ hmem
    rw [← hx, ← hra c₀ (by omega), compressWords_drawingRa]
    exact hc₀

/-- **The targets of the owner tables reading a fresh output** are not empty and have a first piece of one letter
(Lemma 14.34). -/
theorem FreshPiecesAt.heads {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    {p : MacroState} (h : FreshPiecesAt transportLabel coreOf chartL p) (listOne : ℕ → Bool) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      headFresh transportLabel coreOf chartL c.1 = true → p.1.1.word c.2.2 ≠ [] ∧
        ∃ c' rest, spinePieces p.1.1 c.2.2 = c' :: rest ∧ (p.1.1.word c').length = 1 :=
  fun v hv r hr c hc _ hf => ⟨(h v hv r hr c hc hf).word_ne_nil, h v hv r hr c hc hf⟩

end SymPlGH.Record.Direct
