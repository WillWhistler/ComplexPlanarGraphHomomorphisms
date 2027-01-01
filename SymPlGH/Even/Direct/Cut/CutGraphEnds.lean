module

public import SymPlGH.Even.Direct.Cut.CutGraphUnique

/-!
# The reads of the oracle name ends of the state

See Lemma 14.34.

At a terminal state the letters read at the keys and at the inputs of the oracle are at ends of the state
(`keyRead_ends`, `inputRead_ends`): the word nodes of an owner read letters of its words, at their places in the words,
and the rotations and the caps read the exposed ends of ports of the state. The member reads of the carried positions
of the final node read ends of the state (`carried_ends_finalKt`): those of the starting nodes read the exposed ends of
their ports, the letters of the words of their recipes and the letters of the starts of their read layers, and those a
cap adds read the runs of the two ports it caps, which are ports of the state (`runsIn_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- A recipe vertex has an index below the number of nodes. -/
theorem lt_of_vertexAt_inr {p : MacroState} {v : ℕ} {r : Recipe} (h : (vertexAt p v).1 = .inr r) :
    v < p.1.2.2.length := by
  by_contra hv
  rw [vertexAt, List.getD_eq_default _ _ (by omega)] at h
  cases h

/-- Shifting a member read does not change its ends. -/
theorem memberRead_ends_shift (n : ℕ) : ∀ m : MemberRead, (m.shift n).ends = m.ends
  | .at _ _ => rfl
  | .ratio t a b => by simp only [MemberRead.shift, MemberRead.ends, memberRead_ends_shift n t,
      memberRead_ends_shift n a, memberRead_ends_shift n b]

/-! ## The letters read at the keys and at the inputs -/

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState)

/-- **The word nodes of a recipe read letters of its words**, at their places in the words. -/
theorem passReads_letters : ∀ (r : Recipe) (offW : ℕ),
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → c.1 = transportLabel → Dd.segsAt p (Dd.raOf p c.2.2) ≠ []) →
    ∀ it ∈ passReads X NT Dd hpos transportLabel coreOf rail p r offW, ∀ e d g, ReadItem.letter e d g ∈ it.2 →
      ∃ a j b, e = .own (a, j) b ∧ a ∈ r.addresses ∧ j < (Dd.segsAt p (Dd.raOf p a)).length
  | .coupon l s t, offW, htr, it, hit, e, d, g, he => by
      simp only [passReads] at hit
      split_ifs at hit with hL htl
      · simp only [List.mem_singleton] at hit
        subst hit
        simp only [List.mem_singleton, ReadItem.letter.injEq] at he
        obtain ⟨rfl, -, -⟩ := he
        refine ⟨t, 0, true, rfl, by simp [Expr.addresses], ?_⟩
        have := htr (l, s, t) (by simp [recipeTriples]) hL htl
        exact List.length_pos_of_ne_nil this
      · split at hit
        · simp only [List.mem_singleton] at hit
          subst hit
          simp only [wordItems, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range,
            ReadItem.letter.injEq] at he
          rcases he with ⟨j, hj, rfl, -, -⟩ | ⟨j, hj, rfl, -, -⟩
          · exact ⟨t, j, true, rfl, by simp [Expr.addresses], by omega⟩
          · exact ⟨t, j, true, rfl, by simp [Expr.addresses], by omega⟩
        · simp only [List.mem_singleton] at hit
          subst hit
          simp only [List.mem_flatMap, List.mem_range, List.mem_cons, ReadItem.letter.injEq,
            List.not_mem_nil, or_false] at he
          obtain ⟨j, hj, h | h | h | h⟩ := he <;>
            exact ⟨t, j, true, h.1, by simp [Expr.addresses], hj⟩
        · obtain ⟨σ, -, rfl⟩ := Option.mem_toList.mp hit |> fun h => Option.map_eq_some_iff.mp h
          simp only [List.mem_map] at he
          obtain ⟨_, -, he⟩ := he
          cases he
      · simp at hit
  | .identity _, _, _, it, hit, _, _, _, _ => by simp [passReads] at hit
  | .cup w, offW, _, it, hit, e, d, g, he => by
      simp only [passReads, List.mem_singleton] at hit
      subst hit
      simp only [wordItems, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range,
        ReadItem.letter.injEq] at he
      rcases he with ⟨j, hj, rfl, -, -⟩ | ⟨j, hj, rfl, -, -⟩
      · exact ⟨w, j, true, rfl, by simp [Expr.addresses], hj⟩
      · exact ⟨w, j, false, rfl, by simp [Expr.addresses], hj⟩
  | .cap w, offW, _, it, hit, e, d, g, he => by
      simp only [passReads] at hit
      split_ifs at hit
      · simp at hit
      · simp only [List.mem_singleton] at hit
        subst hit
        simp only [wordItems, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range,
          ReadItem.letter.injEq] at he
        rcases he with ⟨j, hj, rfl, -, -⟩ | ⟨j, hj, rfl, -, -⟩
        · exact ⟨w, j, true, rfl, by simp [Expr.addresses], hj⟩
        · exact ⟨w, j, false, rfl, by simp [Expr.addresses], hj⟩
  | .comp f g, offW, htr, it, hit, e, d, g', he => by
      simp only [passReads, List.mem_append] at hit
      rcases hit with hit | hit
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passReads_letters f offW
          (fun c hc => htr c (by simp [recipeTriples, hc])) it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passReads_letters g _
          (fun c hc => htr c (by simp [recipeTriples, hc])) it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
  | .tensor f g, offW, htr, it, hit, e, d, g', he => by
      simp only [passReads, List.mem_append] at hit
      rcases hit with hit | hit
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passReads_letters f offW
          (fun c hc => htr c (by simp [recipeTriples, hc])) it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passReads_letters g _
          (fun c hc => htr c (by simp [recipeTriples, hc])) it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩

/-- **The inputs of the transports of a recipe read letters of its words.** -/
theorem passInputReads_letters : ∀ (r : Recipe) (offW : ℕ),
    ∀ it ∈ passInputReads NT Dd transportLabel p r offW, ∀ e d g, ReadItem.letter e d g ∈ it.2 →
      ∃ a j b, e = .own (a, j) b ∧ a ∈ r.addresses ∧ j < (Dd.segsAt p (Dd.raOf p a)).length
  | .coupon l s t, offW, it, hit, e, d, g, he => by
      simp only [passInputReads] at hit
      split_ifs at hit
      · simp only [List.mem_singleton] at hit
        subst hit
        simp only [wordItems, List.mem_map, List.mem_range, ReadItem.letter.injEq] at he
        obtain ⟨j, hj, rfl, -, -⟩ := he
        exact ⟨s, j, false, rfl, by simp [Expr.addresses], hj⟩
      · simp at hit
  | .identity _, _, it, hit, _, _, _, _ => by simp [passInputReads] at hit
  | .cup _, _, it, hit, _, _, _, _ => by simp [passInputReads] at hit
  | .cap _, _, it, hit, _, _, _, _ => by simp [passInputReads] at hit
  | .comp f g, offW, it, hit, e, d, g', he => by
      simp only [passInputReads, List.mem_append] at hit
      rcases hit with hit | hit
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passInputReads_letters f offW it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passInputReads_letters g _ it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
  | .tensor f g, offW, it, hit, e, d, g', he => by
      simp only [passInputReads, List.mem_append] at hit
      rcases hit with hit | hit
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passInputReads_letters f offW it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩
      · obtain ⟨a, j, b, h1, h2, h3⟩ := passInputReads_letters g _ it hit e d g' he
        exact ⟨a, j, b, h1, by simp [Expr.addresses, h2], h3⟩

end Letters

/-! ## The reads at a terminal state -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- A letter of a word of an owner, at its place in the word, is at ends of the state. -/
theorem own_mem_endsOf (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {v : ℕ} {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {a j : ℕ} (ha : a ∈ r.addresses)
    (hj : j < ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length)
    (b : Bool) : CEnd.own (a, j) b ∈ endsOf (fun _ => false) p := by
  have hv := lt_of_vertexAt_inr hr
  rw [segsLen_terminal hB.segs (vertexAt_mem p hv) hr ha] at hj
  exact mem_endsOf_own.mpr ⟨v, r, hv, hr, List.mem_flatMap.mpr ⟨a, ha, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hj⟩⟩,
    rfl⟩

/-- The exposed ends of a port of the state are ends of the state. -/
theorem portItems_ends (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (q : ℕ × Bool) (d : Bool) (P : AccTerm) :
    ∀ e d' g, ReadItem.letter e d' g ∈ portItems (R := R) p q d P → e ∈ endsOf (fun _ => false) p := by
  intro e d' g he
  have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  unfold portItems at he
  rcases hq : portVertex p q with _ | ⟨u, k⟩
  · rw [hq] at he
    simp at he
  · rw [hq] at he
    simp only [List.mem_map, List.mem_range, ReadItem.letter.injEq] at he
    obtain ⟨i, hi, rfl, -, -⟩ := he
    obtain ⟨hu, hk, hqe⟩ := portVertex_spec hq
    exact exposedEnd_mem hPF (railFacts_false listOne tsrc p) hu hk (by rw [hqe]; exact hi) rfl

/-- **The letters read at an origin of a key are at ends of the state** (Lemma 14.34). -/
theorem originRead_ends (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (o : KeyOrigin) : ∀ e d g, ReadItem.letter e d g ∈
      originRead X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o →
        e ∈ endsOf (fun _ => false) p := by
  intro e d g he
  cases o with
  | word v k =>
      simp only [originRead] at he
      rcases hv : (vertexAt p v).1 with l | r
      · rw [hv] at he
        simp at he
      · rw [hv] at he
        simp only at he
        rcases hlk : (passReads X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p r 0).lookup k
          with _ | items
        · rw [hlk] at he
          simp at he
        · rw [hlk, Option.getD_some] at he
          have hvm := vertexAt_mem p (lt_of_vertexAt_inr hv)
          obtain ⟨a, j, b, rfl, ha, hj⟩ := passReads_letters X NT (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail p r 0 (fun c hc hL ht => by
              obtain ⟨Xs, μ, ν, -, h2⟩ := hB.laws.transports _ hvm r hv c hc ht
              rw [h2]
              exact List.cons_ne_nil _ _) (k, items) (mem_of_lookup_eq hlk) e d g he
          exact own_mem_endsOf X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hv ha
            hj b
  | rotCup q P =>
      simp only [originRead, List.mem_append, List.mem_reverse] at he
      rcases he with he | he <;> exact portItems_ends X NT carries tableSrc stripL transportLabel coreOf chartL
        listOne tsrc rail p hB q _ P e d g he
  | rotCap q P =>
      simp only [originRead, List.mem_append, List.mem_reverse] at he
      rcases he with he | he <;> exact portItems_ends X NT carries tableSrc stripL transportLabel coreOf chartL
        listOne tsrc rail p hB q _ P e d g he
  | ribCap q₀ P₀ q₁ P₁ =>
      simp only [originRead, List.mem_append] at he
      rcases he with he | he
      · exact portItems_ends X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB q₀ _
          P₀ e d g he
      · exact portItems_ends X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB q₁ _
          P₁ e d g he

/-- **The letters read at a key of the oracle are at ends of the state.** -/
theorem keyRead_ends (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (off : ℕ) : ∀ e d g, ReadItem.letter e d g ∈
      keyRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off →
        e ∈ endsOf (fun _ => false) p := by
  intro e d g he
  unfold keyRead at he
  rcases hlk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off
    with _ | o
  · rw [hlk] at he
    simp at he
  · rw [hlk, Option.map_some, Option.getD_some] at he
    exact originRead_ends X NT carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB o e d g
      he

/-- **The letters read at an input of the oracle are at ends of the state.** -/
theorem inputRead_ends (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (off : ℕ) : ∀ e d g, ReadItem.letter e d g ∈
      inputRead X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p off →
        e ∈ endsOf (fun _ => false) p := by
  intro e d g he
  unfold inputRead at he
  rcases hlk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off
    with _ | o
  · rw [hlk] at he
    simp at he
  · rw [hlk, Option.bind_some] at he
    cases o with
    | word v k =>
        simp only at he
        rcases hv : (vertexAt p v).1 with l | r
        · rw [hv] at he
          simp at he
        · rw [hv] at he
          simp only at he
          rcases hl2 : (passInputReads NT (termDeco NT listOne tsrc rail p) transportLabel p r 0).lookup k
            with _ | items
          · rw [hl2] at he
            simp at he
          · rw [hl2, Option.getD_some] at he
            obtain ⟨a, j, b, rfl, ha, hj⟩ := passInputReads_letters NT (termDeco NT listOne tsrc rail p) transportLabel
              p r 0 (k, items) (mem_of_lookup_eq hl2) e d g he
            exact own_mem_endsOf X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hv
              ha hj b
    | rotCup _ _ => simp at he
    | rotCap _ _ => simp at he
    | ribCap _ _ _ _ => simp at he

end Terminal

end CutGraph

end SymPlGH.Record.Direct
