module

public import SymPlGH.Even.Direct.Elim.ElimLabels
public import SymPlGH.Even.Direct.Cut.CutRunEnds

/-!
# The labels of the decorated letters at the keys of the oracle

Lemma 14.37 (letters carry the start variable of their strand; the forward replay of a recorded operation keeps the
origin and the transported position of every surviving old letter).

The decorated letters of a term with their members (`expandM`) carry every label read by a reference of the term
(`exists_expandM_of_refLabel`). So at a terminal state the decorated letters of the oracle value at a key carry the
label of the program at every end its origin in the tracking elimination reads (`expandM_decoFinalW_ends`), and every
decorated letter of the value of the positions with sharing at a key, read off the cut graph, has its label among those
of the decorated letters of the oracle value at the key (`expandM_build_decoFinalW`): both carry the labels of the
ends read by the origin of the key (`expandM_build_ends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The decorated letters of a term carry the labels of its references -/

section Expand

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (P : DecoProgram)

/-- **A label read by a reference of a term is the label of one of its decorated letters.** -/
theorem exists_expandM_of_refLabel : ∀ {σ : DecoSel R G} {ℓ : ℕ × ℕ}, RefLabel P σ ℓ →
    ∃ y ∈ expandM P σ, y.1.2.1 = ℓ
  | .lit _, _, ⟨_, hr, _⟩ => absurd hr List.not_mem_nil
  | .ref j x b, _, ⟨r, hr, u, hu, hl⟩ => by
      simp only [DecoSel.refs, List.mem_singleton] at hr
      subst hr
      exact ⟨(u, x), List.mem_map.mpr ⟨u, hu, rfl⟩, hl⟩
  | .cat x y, _, ⟨r, hr, h⟩ => by
      rw [expandM]
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨z, hz, hzl⟩ := exists_expandM_of_refLabel (σ := x) ⟨r, hr, h⟩
        exact ⟨z, List.mem_append_left _ hz, hzl⟩
      · obtain ⟨z, hz, hzl⟩ := exists_expandM_of_refLabel (σ := y) ⟨r, hr, h⟩
        exact ⟨z, List.mem_append_right _ hz, hzl⟩
  | .dupRef _ _ _ _, _, ⟨_, hr, _⟩ => absurd hr List.not_mem_nil

end Expand

/-! ## The labels at the keys of a terminal state -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **The decorated letters of the oracle value at a key carry the labels of the ends its origin reads**
(Lemma 14.34): at a terminal state, at every key of the oracle of the decorated replay, every end read by the origin of
the key in the tracking elimination has the label of the program there on a decorated letter of the value. -/
theorem expandM_decoFinalW_ends
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {off : ℕ}
    {σ : DecoSel R AccTerm} {o : KeyOrigin}
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (ho : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some o) :
    ∀ e d g, ReadItem.letter e d g ∈ originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p o →
      ∃ y ∈ expandM ((termDeco NT listOne tsrc rail p).prog p) σ,
        y.1.2.1 = (endLetter (termDeco NT listOne tsrc rail p) p e).2.1 :=
  fun e d g he => exists_expandM_of_refLabel _ (refLabel_decoFinalW_ends X NT T carries tableSrc stripL hpos
    transportLabel coreOf chartL listOne tsrc rail p hB hσ ho e d g he)

/-- **The positions with sharing keep the labels of the oracle key by key**
(Lemmas 14.34 and 14.37): at a terminal state,
whatever the starts list and the read lists of the cut graph, every decorated letter of the value of the positions at a
key has the label of a decorated letter of the oracle value at the key. Both carry the labels of the program at the
ends read by the origin of the key in the tracking elimination: the positions by `expandM_build_ends`, the oracle by
`expandM_decoFinalW_ends`. -/
theorem expandM_build_decoFinalW
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) :
    ∀ off τ σ, (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.turns.lookup off = some τ →
      (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
        some σ →
      ∀ x ∈ expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
          TP ss rd).build.extra τ,
        ∃ y ∈ expandM ((termDeco NT listOne tsrc rail p).prog p) σ, y.1.2.1 = x.1.2.1 := by
  intro off τ σ hτ hσ x hx
  obtain ⟨o, ho, -⟩ := refLabel_decoFinalW_keys X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hσ
  obtain ⟨e, d, g, he, hxe⟩ := expandM_build_ends X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd hτ ho x hx
  obtain ⟨y, hy, hyl⟩ := expandM_decoFinalW_ends X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hσ ho e d g he
  exact ⟨y, hy, hyl.trans hxe.symm⟩

end Terminal

end CutGraph

end SymPlGH.Record.Direct
