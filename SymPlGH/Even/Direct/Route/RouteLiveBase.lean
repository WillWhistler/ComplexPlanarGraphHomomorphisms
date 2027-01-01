module

public import SymPlGH.Even.Direct.Route.RouteLiveLabels
public import SymPlGH.Even.Direct.StripPositions

/-!
# The oracle values of the nodes read letters of their words

Section 14 (each segment of a word refers to an interval of a ribbon, forward or in reversed dual order, or starts
a fresh letter), Lemma 14.37.

The oracle values of the word nodes of an owner recipe refer only to segment nodes of the words of the recipe: the read
cups and caps to the segments of their words and their duals, the tables to the segments of their targets (the
transport to the first one, an island strip to its far word and its dual, a leaf to every segment at its four slots,
the other tables to none). So when the segment nodes of every word of the recipe carry letters with labels in a set,
so do the oracle values (`refsLabelled_passTurns`, with `refsLabelled_routeTabVOf`). The segments of a word that spell
it carry letters with the labels of the letters of the word, in both orientations (`segsLabelled_of_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Segments carrying letters with labels in a set -/

section Segs

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The segment nodes of a list of segments carry letters with labels in a set** `Cov`, in both orientations. -/
def SegsLabelled (P : DecoProgram) (Cov : ℕ × ℕ → Prop) (l : List (ℕ × Bool × Bool × ℕ)) : Prop :=
  ∀ σ ∈ l, ∀ b : Bool, ∀ u ∈ decoWordAt P σ.1 b, Cov u.2.1

/-- Segments at nodes of segments carrying letters with labels in a set carry such letters. -/
theorem SegsLabelled.of_nodes {P : DecoProgram} {Cov : ℕ × ℕ → Prop} {l l' : List (ℕ × Bool × Bool × ℕ)}
    (h : SegsLabelled P Cov l) (hl : ∀ σ ∈ l', ∃ σ' ∈ l, σ'.1 = σ.1) : SegsLabelled P Cov l' := by
  intro σ hσ b u hu
  obtain ⟨σ', hσ', he⟩ := hl σ hσ
  rw [← he] at hu
  exact h σ' hσ' b u hu

/-- Labelled segments are preserved by concatenation. -/
theorem SegsLabelled.append {P : DecoProgram} {Cov : ℕ × ℕ → Prop} {l l' : List (ℕ × Bool × Bool × ℕ)}
    (h : SegsLabelled P Cov l) (h' : SegsLabelled P Cov l') : SegsLabelled P Cov (l ++ l') := by
  intro σ hσ
  rcases List.mem_append.mp hσ with hσ | hσ
  · exact h σ hσ
  · exact h' σ hσ

/-- The dual segments sit at the nodes of the segments. -/
theorem nodes_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) : ∀ σ ∈ dualSegs l, ∃ σ' ∈ l, σ'.1 = σ.1 := by
  intro σ hσ
  obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hσ)
  exact ⟨σ', hσ', rfl⟩

/-- The segments of the slots of a leaf sit at the nodes of its segments. -/
theorem nodes_leafSegs (l : List (ℕ × Bool × Bool × ℕ)) : ∀ σ ∈ leafSegs l, ∃ σ' ∈ l, σ'.1 = σ.1 := by
  intro σ hσ
  obtain ⟨s, hs, hσs⟩ := List.mem_flatMap.mp hσ
  have key : ∀ x ∈ [s] ++ dualSegs [s] ++ dualSegs [s] ++ [s], x.1 = s.1 := by
    intro x hx
    simp only [dualSegs, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with ((h | h) | h) | h <;> rw [h]
  exact ⟨s, hs, (key σ hσs).symm⟩

/-- **The decorated word of segments carrying letters with labels in a set reads such letters.** -/
theorem refsLabelled_segSel {G : Type} {P : DecoProgram} {Cov : ℕ × ℕ → Prop} {l : List (ℕ × Bool × Bool × ℕ)}
    (h : SegsLabelled P Cov l) (ms : List G) : RefsLabelled (R := R) P Cov (segSel l ms) := by
  refine refsLabelled_catSels P Cov _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_zipWith]
  have hil : i < l.length := by simp at hi; omega
  exact h _ (List.getElem_mem hil) _

/-- **A letter of a node read in one orientation has the label of a letter of the node read in the other.** -/
theorem exists_label_decoWordAt (P : DecoProgram) (j : ℕ) {b : Bool} {u : DecoLetter} (hu : u ∈ decoWordAt P j b)
    (b' : Bool) : ∃ u' ∈ decoWordAt P j b', u'.2.1 = u.2.1 := by
  cases b <;> cases b'
  · exact ⟨u, hu, rfl⟩
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu ⊢
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨x, hx, rfl⟩
  · refine ⟨DecoLetter.dual u, ?_, rfl⟩
    simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu ⊢
    exact ⟨u, hu, rfl⟩
  · exact ⟨u, hu, rfl⟩

/-- **Segments that spell a word carry letters with the labels of the letters of the word**, in both orientations. -/
theorem segsLabelled_of_word {P : DecoProgram} {Cov : ℕ × ℕ → Prop} {l : List (ℕ × Bool × Bool × ℕ)} {a : ℕ}
    (hw : segDecoWord P l = P.word a) (hCov : ∀ u ∈ P.word a, Cov u.2.1) : SegsLabelled P Cov l := by
  intro σ hσ b u hu
  obtain ⟨u', hu', hl⟩ := exists_label_decoWordAt P σ.1 hu σ.2.1
  have hmem : u' ∈ segDecoWord P l := List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨σ, hσ, rfl⟩, hu'⟩
  rw [hw] at hmem
  rw [← hl]
  exact hCov u' hmem

end Segs

/-! ## The oracle values of an owner -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (cw cv : ℕ → List AccTerm) (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool)

/-- **The oracle values of the word nodes of a recipe read letters with labels in a set** (Section 12) when the
segment nodes of its words carry such letters and so do the table values at its tables of list `1`: the read cups and
caps read the segments of their words and their duals. -/
theorem refsLabelled_passTurns (P : DecoProgram) (Cov : ℕ × ℕ → Prop) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      (∀ w ∈ r.addresses, SegsLabelled P Cov (segs (ra w))) →
      (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ msIn msOut V,
        tabV c.1 (ra c.2.1) (ra c.2.2) msIn msOut = some V → RefsLabelled P Cov V) →
      ∀ t ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms, RefsLabelled P Cov t.2
  | .coupon l s t, offW, _, ms, _, htab, x, hx => by
      simp only [passTurns] at hx
      split_ifs at hx with hl
      · obtain ⟨V, hV, hxV⟩ : ∃ V, tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) = some V ∧
            (offW + inWords NT ws l (ra s) (ra t), V) = x := by simpa using hx
        subst hxV
        exact htab (l, s, t) (by simp [recipeTriples]) hl _ _ V hV
      · exact absurd hx List.not_mem_nil
  | .identity _, _, _, _, _, _, x, hx => by simp [passTurns] at hx
  | .cup w, offW, _, _, hseg, _, x, hx => by
      simp only [passTurns, List.mem_singleton] at hx
      subst hx
      have h := hseg w (by simp [Expr.addresses])
      exact refsLabelled_segSel (h.append (h.of_nodes (nodes_dualSegs _))) _
  | .cap w, offW, _, ms, hseg, _, x, hx => by
      simp only [passTurns] at hx
      split_ifs at hx
      · exact absurd hx List.not_mem_nil
      · simp only [List.mem_singleton] at hx
        subst hx
        have h := hseg w (by simp [Expr.addresses])
        exact refsLabelled_segSel ((h.of_nodes (nodes_dualSegs _)).append h) _
  | .comp f g, offW, offV, ms, hseg, htab, x, hx => by
      simp only [passTurns, List.mem_append] at hx
      rcases hx with hx | hx
      · exact refsLabelled_passTurns P Cov f _ _ _ (fun w hw => hseg w (by simp [Expr.addresses, hw]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) x hx
      · exact refsLabelled_passTurns P Cov g _ _ _ (fun w hw => hseg w (by simp [Expr.addresses, hw]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) x hx
  | .tensor f g, offW, offV, ms, hseg, htab, x, hx => by
      simp only [passTurns, List.mem_append] at hx
      rcases hx with hx | hx
      · exact refsLabelled_passTurns P Cov f _ _ _ (fun w hw => hseg w (by simp [Expr.addresses, hw]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) x hx
      · exact refsLabelled_passTurns P Cov g _ _ _ (fun w hw => hseg w (by simp [Expr.addresses, hw]))
          (fun c hc => htab c (by simp [recipeTriples, hc])) x hx

/-- **The segments of the words of a recipe typed by segments spell its words.** -/
theorem segDecoWord_of_wordsOK (P : DecoProgram) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) :
    ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r → ∀ w ∈ r.addresses,
      segDecoWord P (segs (ra w)) = P.word (ra w)
  | .coupon _ s t, h, w, hw => by
      simp only [Expr.addresses, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h.1
      · exact h.2.1
  | .identity _, h, w, hw => by
      simp only [Expr.addresses, List.mem_singleton] at hw
      subst hw
      exact h
  | .cup _, h, w, hw => by
      simp only [Expr.addresses, List.mem_singleton] at hw
      subst hw
      exact h
  | .cap _, h, w, hw => by
      simp only [Expr.addresses, List.mem_singleton] at hw
      subst hw
      exact h.1
  | .comp f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact segDecoWord_of_wordsOK P X carries f h.1 w hw
      · exact segDecoWord_of_wordsOK P X carries g h.2.1 w hw
  | .tensor f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact segDecoWord_of_wordsOK P X carries f h.1 w hw
      · exact segDecoWord_of_wordsOK P X carries g h.2 w hw

end Owner

/-! ## The table values of the route -/

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hpos : ∀ a, 0 < R.readerCount a)
  (X : CompressedExpansion R.signature) (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)

/-- **The table values of the route read letters with labels in a set** (Lemma 14.37) when the
segments of the target carry such letters, the target of the transport having a segment: the transport reads the first
segment of its target, an island strip its far word and its dual, a leaf every segment of its target at its four
slots, and the other tables no letter. -/
theorem refsLabelled_routeTabVOf (P : DecoProgram) (Cov : ℕ × ℕ → Prop) (p : MacroState) (v : MacroVertex)
    (l a b : ℕ) (msIn msOut : List AccTerm) (V : DecoSel R AccTerm)
    (hV : routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf (stripLetterVal segsAt) p v l a b msIn msOut =
      some V)
    (hb : SegsLabelled P Cov (segsAt p b)) (htr : l = transportLabel → segsAt p b ≠ []) : RefsLabelled P Cov V := by
  unfold routeTabVOf at hV
  split_ifs at hV with hl
  · obtain rfl := Option.some.inj hV
    refine refsLabelled_segSel (hb.of_nodes fun σ hσ => ?_) _
    rw [List.mem_singleton] at hσ
    subst hσ
    obtain ⟨σ', rest, e⟩ := List.exists_cons_of_ne_nil (htr hl)
    rw [e]
    exact ⟨σ', List.mem_cons_self, rfl⟩
  · split at hV
    · simp only [stripLetterVal, Option.some.injEq] at hV
      subst hV
      refine And.intro (refsLabelled_segSel (hb.of_nodes fun σ hσ => ⟨σ, List.mem_of_mem_take hσ, rfl⟩) _)
        (refsLabelled_segSel (hb.of_nodes fun σ hσ => ?_) _)
      obtain ⟨σ', hσ', he⟩ := nodes_dualSegs _ σ hσ
      exact ⟨σ', List.mem_of_mem_take hσ', he⟩
    · obtain rfl := Option.some.inj hV
      exact refsLabelled_segSel (hb.of_nodes (nodes_leafSegs _)) _
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hV
      trivial

end Tables

end SymPlGH.Record.Direct
