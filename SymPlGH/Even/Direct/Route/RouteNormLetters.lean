module

public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.Route.RouteTurnLetters
public import SymPlGH.Even.Direct.MidSegKeys

/-!
# The letters of a table split by the kinds of its word nodes

Lemmas 14.36 and 14.37: splitting the values of a table by the kinds of their
word nodes (`normTurns`) reads the same letters with their names and labels: a split value refers only to nodes of
the references of the value, in one orientation or the other (`exists_expandM_of_normAt`). So the letters read by the
split table carry the names of their labels when those of the table do (`turnLettersNamed_normTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section Norm

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {G : Type} (P : DecoProgram)

/-- **A letter read by a value is a letter of the word of one of its references**, under its member. -/
theorem exists_ref_of_mem_expandM : ∀ {σ : DecoSel R G} {x : DecoLetter × G}, x ∈ expandM P σ →
    ∃ r ∈ σ.refs, x.2 = r.2.1 ∧ x.1 ∈ decoWordAt P r.1 r.2.2
  | .lit _, _, h => absurd h List.not_mem_nil
  | .ref j g b, x, h => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact ⟨(j, g, b), List.mem_singleton_self _, rfl, hu⟩
  | .cat a b, x, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨r, hr, e, hu⟩ := exists_ref_of_mem_expandM h
        exact ⟨r, List.mem_append_left _ hr, e, hu⟩
      · obtain ⟨r, hr, e, hu⟩ := exists_ref_of_mem_expandM h
        exact ⟨r, List.mem_append_right _ hr, e, hu⟩
  | .dupRef _ _ _ _, _, h => absurd h List.not_mem_nil

/-- **A letter of the word of a reference is read by the value.** -/
theorem mem_expandM_of_ref : ∀ {σ : DecoSel R G} {r : ℕ × G × Bool}, r ∈ σ.refs → ∀ {u : DecoLetter},
    u ∈ decoWordAt P r.1 r.2.2 → (u, r.2.1) ∈ expandM P σ
  | .lit _, _, h, _, _ => absurd h List.not_mem_nil
  | .ref j g b, r, h, u, hu => by
      rw [DecoSel.refs, List.mem_singleton] at h
      subst h
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
  | .cat a b, r, h, u, hu => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (mem_expandM_of_ref h hu)
      · exact List.mem_append_right _ (mem_expandM_of_ref h hu)
  | .dupRef _ _ _ _, _, h, _, _ => absurd h List.not_mem_nil

/-- **A word of a node read in either orientation has the names and labels of the other.** -/
theorem exists_decoWordAt_flip {j : ℕ} {b : Bool} {u : DecoLetter} (hu : u ∈ decoWordAt P j b) (b' : Bool) :
    ∃ u' ∈ decoWordAt P j b', u'.1.1 = u.1.1 ∧ u'.2.1 = u.2.1 := by
  cases b <;> cases b'
  · exact ⟨u, hu, rfl, rfl⟩
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨v, by simpa [decoWordAt] using hv, rfl, rfl⟩
  · refine ⟨u.dual, ?_, rfl, rfl⟩
    simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse]
    exact ⟨u, by simpa [decoWordAt] using hu, rfl⟩
  · exact ⟨u, hu, rfl, rfl⟩

/-- A reference of a concatenation of values is a reference of one of them. -/
theorem mem_refs_catAll : ∀ (xs : List (DecoSel R G)) {r : ℕ × G × Bool}, r ∈ (DecoSel.catAll xs).refs →
    ∃ x ∈ xs, r ∈ x.refs
  | [], _, h => absurd h (by simp [DecoSel.catAll, DecoSel.refs])
  | x :: xs, _, h => by
      simp only [DecoSel.catAll, DecoSel.refs, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hr⟩ := mem_refs_catAll xs h
        exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- **A split value refers only to nodes of the references of the value, under their members.** -/
theorem refs_normAt (len : ℕ → ℕ) (k : ℕ) (σ : DecoSel R G) {r : ℕ × G × Bool} (hr : r ∈ (normAt len k σ).refs) :
    ∃ r' ∈ σ.refs, r'.1 = r.1 ∧ r'.2.1 = r.2.1 := by
  have hkeys : ∀ (ks : List (ℕ × Bool × G)), (∀ q ∈ ks, ∃ r' ∈ σ.refs, r'.1 = q.1 ∧ r'.2.1 = q.2.2) →
      ∀ b : (ℕ × Bool × G) → Bool, ∀ y ∈ ks.map (fun q => DecoSel.ref (R := R) q.1 q.2.2 (b q)),
        r ∈ y.refs → ∃ r' ∈ σ.refs, r'.1 = r.1 ∧ r'.2.1 = r.2.1 := by
    intro ks hks b y hy hry
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    rw [DecoSel.refs, List.mem_singleton] at hry
    subst hry
    exact hks q hq
  have hmid : ∀ (rs : List (ℕ × G × Bool)), (∀ r' ∈ rs, r' ∈ σ.refs) →
      ∀ q ∈ rs.map (fun r' => (r'.1, !r'.2.2, r'.2.1)), ∃ r' ∈ σ.refs, r'.1 = q.1 ∧ r'.2.1 = q.2.2 := by
    intro rs hrs q hq
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hq
    exact ⟨r', hrs r' hr', rfl, rfl⟩
  unfold normAt at hr
  split_ifs at hr
  · unfold cupNorm cupSegs at hr
    obtain ⟨y, hy, hry⟩ := mem_refs_catAll _ hr
    have hk := hmid (σ.refs.take (midRefs len σ)) (fun r' h => List.mem_of_mem_take h)
    rcases List.mem_append.mp hy with hy | hy
    · exact hkeys _ hk _ y hy hry
    · exact hkeys _ (fun q hq => hk q (List.mem_reverse.mp hq)) _ y hy hry
  · unfold capNorm capSegs at hr
    obtain ⟨y, hy, hry⟩ := mem_refs_catAll _ hr
    have hk := hmid (σ.refs.drop (midRefs len σ)) (fun r' h => List.mem_of_mem_drop h)
    rcases List.mem_append.mp hy with hy | hy
    · exact hkeys _ (fun q hq => hk q (List.mem_reverse.mp hq)) _ y hy hry
    · exact hkeys _ hk _ y hy hry
  · unfold stripNorm at hr
    split_ifs at hr
    · exact ⟨r, hr, rfl, rfl⟩
    · simp only [DecoSel.refs, List.mem_append, refs_refsCat] at hr
      rcases hr with hr | hr
      · exact ⟨r, List.mem_of_mem_take hr, rfl, rfl⟩
      · exact ⟨r, List.mem_of_mem_drop hr, rfl, rfl⟩
  · exact ⟨r, hr, rfl, rfl⟩

/-- **A letter read by a split value has the name and the label of a letter read by the value.** -/
theorem exists_expandM_of_normAt (len : ℕ → ℕ) (k : ℕ) (σ : DecoSel R G) {x : DecoLetter × G}
    (hx : x ∈ expandM P (normAt len k σ)) : ∃ z ∈ expandM P σ, z.1.1.1 = x.1.1.1 ∧ z.1.2.1 = x.1.2.1 := by
  obtain ⟨r, hr, -, hu⟩ := exists_ref_of_mem_expandM P hx
  obtain ⟨r', hr', e1, -⟩ := refs_normAt len k σ hr
  have hu' : x.1 ∈ decoWordAt P r'.1 r.2.2 := by
    rw [e1]
    exact hu
  obtain ⟨u', hu'', n1, l1⟩ := exists_decoWordAt_flip P hu' r'.2.2
  exact ⟨(u', r'.2.1), mem_expandM_of_ref P hr' hu'', n1, l1⟩

/-- **The letters read by a table split by the kinds of its word nodes carry the names of their labels** when those
read by the table do. -/
theorem turnLettersNamed_normTurns {Pc P₀ : DecoProgram} {turns : List (ℕ × DecoSel R ℕ)} (len : ℕ → ℕ)
    (kinds : List ℕ) (h : TurnLettersNamed Pc P₀ turns) : TurnLettersNamed Pc P₀ (normTurns len kinds turns) :=
  turnLettersNamed_of_names h fun off x hx => by
    rw [getD_lookup_normTurns] at hx
    obtain ⟨z, hz, hn, hl⟩ := exists_expandM_of_normAt Pc len _ _ hx
    exact ⟨off, z, hz, hn, hl⟩

end Norm

end SymPlGH.Record.Direct
