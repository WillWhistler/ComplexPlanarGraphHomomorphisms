module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreTable

/-!
# The types of the coupons of the island cores

Lemma 14.37 (the enlarged recipe of an island owner).

The coupons of the island cores sit at the words of their shapes (`IslandShape.source`, `IslandShape.target`), on the
strand of their side: the unit and the split of the enlarged COPY at fixed words, the strip on a word of old letters
(the empty word included, the bundled strip of Lemma 14.7), the leaf on a word of old letters, and the closure of a
chart from a current to the two rails, at a listed type of its label (`coreShapeAt`). These words form an infinite
family, so the typing of the route reads them as a predicate on the labels (`coreShapeOf`): a kind of island core
coupon read by the table with this label, at its shape. With distinct labels this is the shape of the kind the table
reads at the label (`coreShapeAt_of_coreShapeOf`). The kinds of a side are read by the table (`mem_coreKinds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (types : ℕ → List (Word × Word))
  (lab : IslandShape → ℕ)

/-- **The shape of a kind of island core coupon** at a pair of words (Lemma 14.37), on the strand `A_s` of its side:
the words of its island shape; a strip or a leaf on a word of old letters, the closure of a chart from a current, at
a listed type of its label. -/
def coreShapeAt : CoreKind → Word × Word → Prop
  | .cu s, t => t = ((IslandShape.cu (T.L.strand s)).source, (IslandShape.cu (T.L.strand s)).target)
  | .dp s, t => t = ((IslandShape.dp (T.L.strand s)).source, (IslandShape.dp (T.L.strand s)).target)
  | .sl s, t => ∃ Y : Word, (∀ y ∈ Y, y.1 ∈ T.oldLetters) ∧
      t = ((IslandShape.sl (T.L.strand s) Y).source, (IslandShape.sl (T.L.strand s) Y).target)
  | .dl s, t => ∃ Z : Word, (∀ y ∈ Z, y.1 ∈ T.oldLetters) ∧
      t = ((IslandShape.dl (T.L.strand s) Z).source, (IslandShape.dl (T.L.strand s) Z).target)
  | .cl s ch, t =>
      (∃ N, t = ((IslandShape.cl (T.L.strand s) N ch).source, (IslandShape.cl (T.L.strand s) N ch).target)) ∧
        t ∈ types (lab (.cl (T.L.strand s) 0 ch))

/-- **The types of the island core coupons at a label** (Lemma 14.37): a kind of island core coupon read by the
table with this label, at its shape. -/
def coreShapeOf (l : ℕ) (t : Word × Word) : Prop :=
  ∃ k ∈ coreKinds T, coreLabel T lab k = l ∧ coreShapeAt T types lab k t

variable {T types lab}

/-- **The kinds of a side are read by the table**: the unit, the split, the strip, the leaf and the closure of every
chart of the side. -/
theorem mem_coreKinds {s : Bool} {k : CoreKind}
    (h : (k = .cu s ∨ k = .dp s ∨ k = .sl s ∨ k = .dl s) ∨ ∃ ch ∈ T.charts s, k = .cl s ch) : k ∈ coreKinds T := by
  unfold coreKinds
  refine List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_append.mpr ?_⟩
  rcases h with h | ⟨ch, hch, rfl⟩
  · left
    rcases h with rfl | rfl | rfl | rfl <;> simp
  · exact Or.inr (List.mem_map.mpr ⟨ch, hch, rfl⟩)

/-- A coupon of a kind read by the table, at its shape, is at a type of its label. -/
theorem coreShapeOf_of_shapeAt {k : CoreKind} (hk : k ∈ coreKinds T) {t : Word × Word}
    (h : coreShapeAt T types lab k t) : coreShapeOf T types lab (coreLabel T lab k) t :=
  ⟨k, hk, rfl, h⟩

/-- **With distinct labels, a type at a label is the shape of the kind the table reads there.** -/
theorem coreShapeAt_of_coreShapeOf (hnd : ((coreList T lab).map Prod.fst).Nodup) {l : ℕ} {k : CoreKind}
    (hk : routeCoreOf T lab l = some k) {t : Word × Word} (h : coreShapeOf T types lab l t) :
    coreShapeAt T types lab k t := by
  obtain ⟨k', hk', hl, ht⟩ := h
  obtain ⟨hl₀, hk₀⟩ := routeCoreOf_mem hk
  have hmap : (coreList T lab).map Prod.fst = (coreKinds T).map (coreLabel T lab) := by
    simp [coreList, Function.comp_def]
  rw [hmap] at hnd
  rwa [← List.inj_on_of_nodup_map hnd hk' hk₀ (hl.trans hl₀)]

end SymPlGH.Record.Direct
