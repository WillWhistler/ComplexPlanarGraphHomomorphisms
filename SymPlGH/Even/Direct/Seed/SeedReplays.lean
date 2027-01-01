module

public import SymPlGH.Even.Direct.Seed.SeedMacro
public import SymPlGH.Even.Direct.RecordDecoReplay
public import SymPlGH.Even.Direct.Seed.SeedShapeWords
public import SymPlGH.Even.Direct.BundleEvents

/-!
# The record of the seed replays to its words

Lemma 14.23 (the history of the wiring, in which the entrance lists every ribbon `r` of the seed once, as
the continuation `[r, r]`; a strand runs through a strip) and Lemma 14.34: the replay of a continuation of a
whole ribbon onto itself leaves the labelled words unchanged (`applyEvent_self`), and the continuation of the input of a
strip of a tail onto its output copies the labelled letters of the input (`replayRecord_sources`); the two ribbons of
such a strip carry one word (`SeedPlan.macroWord_stripSource`), so the replay of the record of the seed from the
labelled words of the seed reproduces every ribbon word (`SeedPlan.seed_replays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- The letters of the entrance label are the word. -/
theorem entranceLabel_words (W : ℕ → Word) (e : ℕ) : (entranceLabel W e).map Prod.fst = W e := by
  simp only [entranceLabel,List.map_map,Function.comp_def]
  rw [← List.ofFn_eq_map]
  exact List.ofFn_get (W e)

/-- **The replay of continuations of whole ribbons from sources no other continuation writes**: every listed ribbon
receives the labelled letters of its source, every other ribbon keeps its own. -/
theorem replayRecord_sources (src : ℕ → ℕ) : ∀ (ps : List (ℕ × ℕ)) (L : ℕ → LabelledWord),
    (ps.map Prod.fst).Nodup → (∀ p ∈ ps, ∀ q ∈ ps, src q.1 ≠ q.1 → src p.1 ≠ q.1) →
    (∀ p ∈ ps, (L p.1).length ≤ p.2 ∧ (L (src p.1)).length ≤ p.2) → ∀ e,
      replayRecord L (ps.map fun p => (WiringEvent.continuation, [(src p.1, 0, p.2), (p.1, 0, p.2)])) e =
        if e ∈ ps.map Prod.fst then L (src e) else L e
  | [], L, _, _, _, e => by simp [replayRecord]
  | p :: ps, L, nd, apart, lens, e => by
      have nd' := List.nodup_cons.mp (by simpa using nd : (p.1 :: ps.map Prod.fst).Nodup)
      set L₁ := applyEvent L (WiringEvent.continuation, [(src p.1, 0, p.2), (p.1, 0, p.2)]) with hL₁
      have hp : (L p.1).length ≤ p.2 ∧ (L (src p.1)).length ≤ p.2 := lens p List.mem_cons_self
      have at₁ : L₁ p.1 = L (src p.1) := by
        rw [hL₁, applyEvent_continuation]
        simp [writeInto, sliceOf, List.drop_eq_nil_of_le hp.1, List.take_of_length_le hp.2]
      have off₁ : ∀ x, x ≠ p.1 → L₁ x = L x := fun x hx => by
        rw [hL₁, applyEvent_continuation]
        exact writeInto_other _ _ _ x hx
      have srcKeep : ∀ q ∈ ps, L₁ (src q.1) = L (src q.1) := by
        intro q hq
        by_cases h : src q.1 = p.1
        · have hpp : src p.1 = p.1 := by
            by_contra hne
            exact apart q (List.mem_cons_of_mem _ hq) p List.mem_cons_self hne h
          rw [h, at₁, hpp]
        · exact off₁ _ h
      have rest := replayRecord_sources src ps L₁ nd'.2
        (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun q hq => ⟨by
            rw [off₁ q.1 (fun h => nd'.1 (h ▸ List.mem_map_of_mem hq))]
            exact (lens q (List.mem_cons_of_mem _ hq)).1,
          by rw [srcKeep q hq]; exact (lens q (List.mem_cons_of_mem _ hq)).2⟩) e
      have rr : replayRecord L ((p :: ps).map fun p =>
            (WiringEvent.continuation, [(src p.1, 0, p.2), (p.1, 0, p.2)])) =
          replayRecord L₁ (ps.map fun p => (WiringEvent.continuation, [(src p.1, 0, p.2), (p.1, 0, p.2)])) := rfl
      rw [rr, rest]
      split_ifs with h₁ h₂ h₂
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h₁
        exact srcKeep q hq
      · exact absurd (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h₁) h₂
      · have hep : e = p.1 := by
          simp only [List.map_cons, List.mem_cons] at h₂
          exact h₂.resolve_right h₁
        rw [hep, at₁]
      · exact off₁ e fun h => h₂ (by simp [h])

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- **The input of a strip of a tail is a ribbon with the word of its output.** -/
theorem SeedPlan.stripSource_ribbon (S : SeedPlan) (inj : NamesInj nm)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    {e : ℕ} (he : e ∈ (S.ribbonWords T E nm).map Prod.fst) :
    S.stripSource nm e ∈ (S.ribbonWords T E nm).map Prod.fst ∧
      macroWord (S.macro T E nm) (S.stripSource nm e) = macroWord (S.macro T E nm) e := by
  rcases S.stripSource_cases nm e with h | ⟨v, hv, d, hd, rfl, h⟩
  · rw [h]
    exact ⟨he, rfl⟩
  · rw [h]
    obtain ⟨w, h₀, h₂⟩ := S.stripPairs_words T E nm ((S.mem_stripPairs nm).mpr ⟨v, hv, d, hd, rfl⟩)
    have w₀ : macroWord (S.macro T E nm) (nm 0 d) = w := S.word_of_mem T E nm inj darts states h₀
    have w₂ : macroWord (S.macro T E nm) (nm 2 d) = w := S.word_of_mem T E nm inj darts states h₂
    exact ⟨List.mem_map_of_mem h₂, by rw [w₂, w₀]⟩

/-- **The input of a strip of a tail is read at the address of its output**: the two ribbons carry one word of the
seed program. -/
theorem SeedPlan.lookup_stripSource (S : SeedPlan) (inj : NamesInj nm)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (e : ℕ) :
    (S.macro T E nm).2.1.lookup (S.stripSource nm e) = (S.macro T E nm).2.1.lookup e := by
  have nd := S.ribbons_nodup T E nm inj darts
  rcases S.stripSource_cases nm e with h | ⟨v, hv, d, hd, rfl, h⟩
  · rw [h]
  · rw [h]
    obtain ⟨w, h₀, h₂⟩ := S.stripPairs_words T E nm ((S.mem_stripPairs nm).mpr ⟨v, hv, d, hd, rfl⟩)
    have l₀ := lookup_map_of_nodup (S.ribbonWords T E nm) (seedAddr T E) nd h₀
    have l₂ := lookup_map_of_nodup (S.ribbonWords T E nm) (seedAddr T E) nd h₂
    exact l₂.trans l₀.symm

/-- **The record of the seed** as continuations of whole ribbons from their sources. -/
theorem SeedPlan.state_wiring (S : SeedPlan) :
    (S.state T E nm).wiring = ((S.ribbonWords T E nm).map fun p => (p.1, p.2.length)).map
      fun p => (WiringEvent.continuation, [(S.stripSource nm p.1, 0, p.2), (p.1, 0, p.2)]) := by
  simp [SeedPlan.state, MacroState.wiring, List.map_map, Function.comp_def]

/-- **The replay of the record of the seed**: every ribbon receives the labelled letters of its source, when the
labelled words of the ribbons have the lengths of their words. -/
theorem SeedPlan.replay_state (S : SeedPlan) (inj : NamesInj nm)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    (L : ℕ → LabelledWord)
    (lens : ∀ e ∈ (S.ribbonWords T E nm).map Prod.fst, (L e).length = (macroWord (S.macro T E nm) e).length) :
    ∀ e, replayRecord L (S.state T E nm).wiring e =
      if e ∈ (S.ribbonWords T E nm).map Prod.fst then L (S.stripSource nm e) else L e := by
  intro e
  have nd := S.ribbons_nodup T E nm inj darts
  have hm : ((S.ribbonWords T E nm).map fun p => (p.1, p.2.length)).map Prod.fst =
      (S.ribbonWords T E nm).map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  have lens' : ∀ p ∈ (S.ribbonWords T E nm).map (fun p => (p.1, p.2.length)),
      (L p.1).length ≤ p.2 ∧ (L (S.stripSource nm p.1)).length ≤ p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq₁ : q.1 ∈ (S.ribbonWords T E nm).map Prod.fst := List.mem_map_of_mem hq
    have hw : macroWord (S.macro T E nm) q.1 = q.2 := S.word_of_mem T E nm inj darts states hq
    obtain ⟨hs, hsw⟩ := S.stripSource_ribbon T E nm inj darts states hq₁
    refine ⟨le_of_eq ?_, le_of_eq ?_⟩
    · rw [lens q.1 hq₁, hw]
    · rw [lens _ hs, hsw, hw]
  rw [S.state_wiring T E nm, replayRecord_sources _ _ L (by rw [hm]; exact nd)
    (fun _ _ _ _ hq => S.stripSource_ne_output nm inj hq) lens' e, hm]

/-- **The record of the seed replays to its words** (for Lemma 14.13): the replay of the
continuations of the seed from the labelled words of the seed reproduces every ribbon word. -/
theorem SeedPlan.seed_replays (S : SeedPlan) (inj : NamesInj nm)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    (S.state T E nm).ReplaysTo (replayRecord (entranceLabel (entranceWords (S.state T E nm))) (S.state T E nm).wiring) := by
  have names : (S.state T E nm).1.2.1.map Prod.fst = (S.ribbonWords T E nm).map Prod.fst := by
    simp [SeedPlan.state, SeedPlan.macro, List.map_map, Function.comp_def]
  have ew : ∀ r ∈ (S.ribbonWords T E nm).map Prod.fst,
      (entranceLabel (entranceWords (S.state T E nm)) r).map Prod.fst = macroWord (S.macro T E nm) r := by
    intro r hr
    have hr' : r ∈ (S.state T E nm).1.2.1.map Prod.fst := by rw [names]; exact hr
    rw [entranceLabel_words, entranceWords]
    simp only [hr', ↓reduceIte]
    rfl
  intro e he
  rw [names] at he
  rw [S.replay_state T E nm inj darts states _ (fun r hr => by rw [← ew r hr, List.length_map]) e]
  simp only [he, ↓reduceIte]
  obtain ⟨hs, hsw⟩ := S.stripSource_ribbon T E nm inj darts states he
  rw [ew _ hs, hsw]
  rfl

end SymPlGH.Record.Direct
