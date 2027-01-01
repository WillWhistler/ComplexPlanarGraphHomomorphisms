module

public import SymPlGH.Paper.Section14PlusLegWalk
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys

/-!
# The coordinates of the front of a disc at an index, from the walk of its position (proof of Lemma 14.36)

The index maps read by the walk of a position become index maps as data (`legConv`): a shift by a symbolic string is a
shift by the sum of the lengths of its words, a pairing inserts as many coordinates as its readers have. At every disc of
the pruned family of the disc of a symbolic disc, with an empty front and fitting readers of the pairings, the coordinate
of its front at an index is the coordinate of the origin of the index through these maps: zero at the outermost front,
the coordinate of a reader of a pairing on the way otherwise (`frontVarsAt_legOrigin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData}

/-- The length of a spelled symbolic string, from the lengths of the words of the program. -/
def legWLen (lens : List ℕ) (w : List SItem) : ℕ := (w.map fun q => lens.getD q.1 0).sum

theorem legWLen_eq (Cat : PlusCatalogue P) (ws : WordProgram) (w : List SItem) :
    legWLen (SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws)) w = (spellW Cat ws w).length := by
  induction w with
  | nil => rfl
  | cons q w ih =>
      have e : (spellW Cat ws (q :: w)).length = (spellItem Cat ws q).length + (spellW Cat ws w).length := by
        simp [spellW]
      rw [e, ← ih]
      simp only [legWLen, List.map_cons, List.sum_cons]
      congr 1
      unfold spellItem portWordAt
      split_ifs <;> simp [WordNode.dualWord, SymPlGH.Record.Direct.CoreProg.word_length]

/-- **An index map read off the tokens as data**, from the lengths of the words and the numbers of the readers of the
pairings at the levels. -/
def legConv (lens : List ℕ) (capLen : ℕ → ℕ) (r : LegRawD) : LegPDesc :=
  if r.1 = 0 then .inl (legWLen lens r.2.1)
  else if r.1 = 1 then .inl r.2.2
  else .inr (legWLen lens r.2.1, capLen r.2.2, r.2.2)

variable (Cat : PlusCatalogue P) (ws : WordProgram)

theorem legConv_rel (capV : List Step → Disc Letter (Section14Composite.Piece P) → List ℕ) (Pf : List Step)
    (capLen : ℕ → ℕ) (cv : ℕ → ℕ → ℕ) (r : LegRawD) (d : LegDesc Letter (Section14Composite.Piece P))
    (h : LegRawRel Cat ws Pf r d)
    (hcap : ∀ k q δ, d = .inr (k, q, δ) → capLen q.length = (capV q δ).length ∧
      ∀ i < (capV q δ).length, cv q.length i = (capV q δ).getD i 0) :
    LegDescRel capV cv (legConv (SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws)) capLen r) d := by
  rcases d with a | ⟨k, q, δ⟩
  · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [legConv, h0, if_true, LegDescRel, legWLen_eq, h1]
    · simp only [legConv, h0, show ¬ (1 : ℕ) = 0 from by decide, if_false, if_true, LegDescRel, h1]
  · obtain ⟨h0, h1, h2, -⟩ := h
    obtain ⟨hl, hv⟩ := hcap k q δ rfl
    simp only [legConv, h0, show ¬ (2 : ℕ) = 0 from by decide, show ¬ (2 : ℕ) = 1 from by decide, if_false,
      LegDescRel, legWLen_eq, h1, h2, hl, true_and]
    exact fun i hi => hv i hi

variable (leaf : Disc Letter (Section14Composite.Piece P) → Bool)

mutual
/-- **The pairings of a chain are ancestors in the family.** -/
theorem legChainOf_pairs : ∀ (d : Disc Letter (Section14Composite.Piece P)) (pos : List Step)
    (ds : List (LegDesc Letter (Section14Composite.Piece P))) (e), e ∈ legChainOf List.length leaf pos ds d →
    ∀ k q δ, (.inr (k, q, δ) : LegDesc Letter (Section14Composite.Piece P)) ∈ e.2 →
      .inr (k, q, δ) ∈ ds ∨ ∃ q', q = pos ++ q' ∧ (δ, q') ∈ d.family
  | .local p none b, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legBodyChainOf_pairs b pos ds e he k q δ hm with h | ⟨q', rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨q', rfl, by simp [Disc.family, h]⟩
  | .local p (some l) b, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legBodyChainOf_pairs b _ ds e he k q δ hm with h | ⟨q', rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨Step.compR :: q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩⟩
  | .wrap p X chi d, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legChainOf_pairs d _ _ e he k q δ hm with h | ⟨q', rfl, h⟩
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · cases h
        · exact Or.inr ⟨wrapSteps ++ q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩⟩
  | .bend X, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_singleton] at he
      subst he
      exact Or.inl hm
  | .pairing d L Y R a, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · have he' : e ∈ legChainOf List.length leaf (pos ++ [Step.compL])
            (ds ++ [.inr (L.length, pos, .pairing d L Y R a)]) d := by
          split_ifs at he
          · exact List.mem_of_mem_tail he
          · exact he
        rcases legChainOf_pairs d _ _ e he' k q δ hm with h | ⟨q', rfl, h⟩
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact Or.inr ⟨[], by simp, by simp [Disc.family]⟩
        · exact Or.inr ⟨Step.compL :: q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩⟩
  | .bendFront p d X, pos, ds, e, he, k, q, δ, hm => by
      simp only [legChainOf, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hm
      · rcases legChainOf_pairs d _ _ e he k q δ hm with h | ⟨q', rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨bendFrontSteps ++ q', by simp, by
            simp only [Disc.family, List.mem_cons, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩⟩

theorem legBodyChainOf_pairs : ∀ (b : Body Letter (Section14Composite.Piece P)) (pos : List Step)
    (ds : List (LegDesc Letter (Section14Composite.Piece P))) (e), e ∈ legBodyChainOf List.length leaf pos ds b →
    ∀ k q δ, (.inr (k, q, δ) : LegDesc Letter (Section14Composite.Piece P)) ∈ e.2 →
      .inr (k, q, δ) ∈ ds ∨ ∃ q', q = pos ++ q' ∧ (δ, q') ∈ b.family
  | .nil, _, _, e, he, _, _, _, _ => by simp [legBodyChainOf] at he
  | .disc d r, pos, ds, e, he, k, q, δ, hm => by
      simp only [legBodyChainOf, List.mem_append] at he
      rcases he with he | he
      · rcases legChainOf_pairs d _ ds e he k q δ hm with h | ⟨q', rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨Step.tens_l :: q', by simp, by
            simp only [Body.family, List.mem_append, List.mem_map]; exact Or.inl ⟨_, h, rfl⟩⟩
      · rcases legBodyChainOf_pairs r _ _ e he k q δ hm with h | ⟨q', rfl, h⟩
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · cases h
        · exact Or.inr ⟨Step.tens_r :: q', by simp, by
            simp only [Body.family, List.mem_append, List.mem_map]; exact Or.inr ⟨_, h, rfl⟩⟩
  | .leg w r, pos, ds, e, he, k, q, δ, hm => by
      simp only [legBodyChainOf] at he
      rcases legBodyChainOf_pairs r _ _ e he k q δ hm with h | ⟨q', rfl, h⟩
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact Or.inl h
        · cases h
      · exact Or.inr ⟨Step.tens_r :: q', by simp, by
          simp only [Body.family, List.mem_map]; exact ⟨_, h, rfl⟩⟩
end

theorem legForall₂_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    List.Forall₂ (fun a b => R a b ∧ b ∈ l') l l'
  | [], [], _ => List.Forall₂.nil
  | _ :: _, b :: l', .cons h t =>
      .cons ⟨h, List.mem_cons_self ..⟩ ((legForall₂_mem t).imp fun _ _ h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩)

theorem legLookup_of_mem {α : Type} : ∀ {l : List (List Step × α)} {p : List Step}, p ∈ l.map Prod.fst →
    ∃ v, l.lookup p = some v
  | [], _, h => by simp at h
  | (a, b) :: l, p, h => by
      by_cases hp : p = a
      · subst hp; exact ⟨b, by simp⟩
      · have hb : (p == a) = false := by simpa using hp
        simp only [List.map_cons, List.mem_cons, hp, false_or] at h
        obtain ⟨v, hv⟩ := legLookup_of_mem h
        exact ⟨v, by simp only [List.lookup_cons, hb]; exact hv⟩

theorem legMem_of_lookup {α : Type} : ∀ {l : List (List Step × α)} {p : List Step} {v : α}, l.lookup p = some v →
    (p, v) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: l, p, v, h => by
      by_cases hp : p = a
      · subst hp
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self ..
      · have hb : (p == a) = false := by simpa using hp
        simp only [List.lookup_cons, hb] at h
        exact List.mem_cons_of_mem _ (legMem_of_lookup h)

/-- **The coordinate of the front of a disc of the pruned family at an index**, from the walk of its position on the
tokens of a symbolic disc spelling the outermost disc (with an empty front and fitting readers of the pairings): the
coordinate of the origin of the index through the index maps read, zero at the outermost front and the coordinate
`capC c i` of the reader `i` of the pairing at the level `c` on the way, where `capC` and `capLenC` give the
coordinates and the numbers of the readers of the pairings of the family before the position, at their levels. -/
theorem frontVarsAt_legOrigin (capV : List Step → Disc Letter (Section14Composite.Piece P) → List ℕ)
    (sΔ : SDisc P) (Δ : Disc Letter (Section14Composite.Piece P)) (hr : DRel Cat ws sΔ Δ)
    (hc : CapFits List.length capV [] Δ) (hf : dFrontLen List.length Δ = 0) {δ : Disc Letter (Section14Composite.Piece P)}
    {p : List Step} (hm : (δ, p) ∈ discPrunedFamily leaf Δ) (capLenC : ℕ → ℕ) (capC : ℕ → ℕ → ℕ)
    (hcap : ∀ q δ', (δ', q) ∈ Δ.family → q <+: p → capLenC q.length = (capV q δ').length ∧
      ∀ i < (capV q δ').length, capC q.length i = (capV q δ').getD i 0)
    (m : ℕ) (hml : m < (frontVarsAt leaf capV Δ p).length) :
    (frontVarsAt leaf capV Δ p).getD m 0 = legResolve (fun _ => 0) capC
      (legOriginOf (((legWalk p (legNorm (Disc.stoks Cat ws sΔ), 0, 0, [])).2.2.2).map
        (legConv (SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws)) capLenC)) m) := by
  have hpos : p ∈ (frontVarsOf List.length leaf capV [] [] Δ).map Prod.fst := by
    rw [map_fst_frontVarsOf_nil]
    exact List.mem_map.mpr ⟨(δ, p), hm, rfl⟩
  obtain ⟨fv, hfv⟩ := legLookup_of_mem hpos
  obtain ⟨ds, hds, hag⟩ := frontVarsAt_legChain leaf capV Δ hc hf hfv
  have hmem := legMem_of_lookup hds
  obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
    legWalk_chainOf Cat ws leaf sΔ Δ hr [] [] [] [] (p, ds) hmem
  simp only [List.nil_append, List.append_nil, List.length_nil] at h1 h2 h3
  subst h1
  subst h2
  have hfa : frontVarsAt leaf capV Δ p = fv := by
    unfold frontVarsAt; rw [hfv]; rfl
  rw [hfa] at hml ⊢
  rw [h3]
  simp only
  rw [hag m hml]
  apply legEval_eq_originOf
  rw [List.forall₂_map_left_iff]
  refine (legForall₂_mem h4).imp fun r d hrd => legConv_rel Cat ws capV p _ _ r d hrd.1 ?_
  intro k q δ' hd
  obtain ⟨hrd, hdm⟩ := hrd
  subst hd
  obtain ⟨-, -, hlen, hpre⟩ := hrd
  rcases legChainOf_pairs leaf Δ [] [] (p, ds) hmem k q δ' hdm with h | ⟨q', hq', h⟩
  · simp at h
  · simp only [List.nil_append] at hq'
    subst hq'
    exact hcap _ δ' h hpre

end SymPlGH.Paper.Section14Record
