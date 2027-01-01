module

public import SymPlGH.Even.Direct.IslandEnlargedValue

/-!
# The coupon labels of the island owners

Lemma 14.37 (the coupons of the enlarged recipe of an island owner, of kind
(F) with boundedly many legs), Lemma 14.22. The enlarged recipe `islandJE` of an island owner reads five kinds of
coupon on the strand letter of its shore (`IslandShape`). Their labels are read off the strand letter and, for the
closure, off the chart (`ReplayTable.islandLabel`); no word is read, the words of a coupon being
read off its type. No island label is an old label, a physical label, a strip, a decoder, a chart,
the transport or the host passage
(`ReplayTable.islandLabel_apart`; `ReplayTable.islandLabel_ne_transportLabel`,
`ReplayTable.islandLabel_not_mem_charts`), so the table reads them from its old table, where they have the entries of
Lemma 14.37: the laws `ReplayTable.EnlargedUnitLaw`, `EnlargedSplitLaw`, `EnlargedStripLaw`, `EnlargedLeafLaw` and
`EnlargedClosureLaw` hold at `T.islandLabel` (`ReplayTable.enlargedUnitLaw`, …). The labels of the
shapes on the strand of a shore are its island
labels (`ReplayTable.islandLabel_mem_islandLabels`), and these are labels of the record
(`ReplayTable.islandLabel_mem_recordLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The coupon label of an island shape** (for Lemma 14.13): read off the strand letter of the
shape and, for a closure,
off its chart; no word is read. -/
def ReplayTable.islandLabel : IslandShape → ℕ
  | .cl a _ ch => T.islandClose a ch
  | .cu a => T.islandUnit a
  | .dp a => T.islandDup a
  | .sl a _ => T.islandStrip a
  | .dl a _ => T.islandLeaf a

/-- **The island labels read no word**: those of the strip, the leaf and the closure do not depend on the word or the
current letter of the shape. -/
theorem ReplayTable.islandLabel_wordFree (a N ch : ℕ) (Y Z : Word) :
    T.islandLabel (.sl a Y) = T.islandLabel (.sl a []) ∧ T.islandLabel (.dl a Z) = T.islandLabel (.dl a []) ∧
      T.islandLabel (.cl a N ch) = T.islandLabel (.cl a 0 ch) :=
  ⟨rfl,rfl,rfl⟩

/-- **No island label is an old label, a physical label, a strip, a decoder, a chart, the transport or the host
passage.** -/
theorem ReplayTable.islandLabel_apart (sh : IslandShape) :
    T.islandLabel sh ∉ T.oldLabels ∧ T.islandLabel sh ≠ T.L.copy ∧ T.islandLabel sh ≠ T.L.cornerP ∧
      T.islandLabel sh ≠ T.L.cornerQ ∧ T.islandLabel sh ≠ T.transportLabel ∧ T.islandLabel sh ≠ T.hostPass ∧
      ∀ s, T.islandLabel sh ≠ T.strip s ∧ T.islandLabel sh ∉ T.decoders s ∧ T.islandLabel sh ∉ T.charts s := by
  cases sh with
  | cl a N ch => exact T.islandApart a ch _ (by simp [ReplayTable.islandLabel])
  | cu a => exact T.islandApart a 0 _ (by simp [ReplayTable.islandLabel])
  | dp a => exact T.islandApart a 0 _ (by simp [ReplayTable.islandLabel])
  | sl a Y => exact T.islandApart a 0 _ (by simp [ReplayTable.islandLabel])
  | dl a Z => exact T.islandApart a 0 _ (by simp [ReplayTable.islandLabel])

/-- **No island label is the transport label.** -/
theorem ReplayTable.islandLabel_ne_transportLabel (sh : IslandShape) : T.islandLabel sh ≠ T.transportLabel :=
  (T.islandLabel_apart sh).2.2.2.2.1

/-- **No island label is a chart** of either shore. -/
theorem ReplayTable.islandLabel_not_mem_charts (sh : IslandShape) (s : Bool) : T.islandLabel sh ∉ T.charts s :=
  ((T.islandLabel_apart sh).2.2.2.2.2.2 s).2.2

/-- **The table reads an island label from its old table.** -/
theorem ReplayTable.alphabet_coupon_islandLabel (sh : IslandShape) :
    T.alphabet.coupon (T.islandLabel sh) = T.old.coupon (T.islandLabel sh) := by
  obtain ⟨-,hc,hp,hq,-,-,hs⟩ := T.islandLabel_apart sh
  rw [T.alphabet_coupon_physical (hs false).1 (hs true).1]
  funext U V o i
  simp [physicalAlphabet,hc,hp,hq]

/-- **The entry of the unit of the enlarged COPY** at the island label (for Lemma 14.13). -/
theorem ReplayTable.enlargedUnitLaw (s : Bool) : T.EnlargedUnitLaw T.islandLabel s := by
  intro z x z' c x'
  rw [T.alphabet_coupon_islandLabel,T.alphabet_coupon_copy]
  have h := T.islandUnitEntry s z x z' c x'
  have one : AllEqual [c] := fun a ha b hb => by simp at ha hb; rw [ha,hb]
  simp only [one,↓reduceIte,mul_one]
  exact h

/-- **The entry of the split of an enlarged leg** at the island label (for Lemma 14.13). -/
theorem ReplayTable.enlargedSplitLaw (s : Bool) : T.EnlargedSplitLaw T.islandLabel s := by
  intro z c x z₁ c₁ x₁ z₂ c₂ x₂
  rw [T.alphabet_coupon_islandLabel,T.alphabet_coupon_copy]
  exact T.islandDupEntry s z c x z₁ c₁ x₁ z₂ c₂ x₂

/-- **The entry of the enlarged strip** at the island label (Lemma 14.37): the strip coupon of the chain is the
block of its word. -/
theorem ReplayTable.enlargedStripLaw (s : Bool) : T.EnlargedStripLaw T.islandLabel s := by
  intro Y z c x z' c' x' yo yo' hz hc hx hz' hc' hx' vyo vyo'
  rw [T.alphabet_coupon_islandLabel]
  refine (T.islandStripEntry s Y z c x z' c' x' yo yo' hz hc hx hz' hc' hx' vyo vyo').trans ?_
  refine sumOver_congr _ _ fun yi vyi => sumOver_congr _ _ fun yi' vyi' => ?_
  have ly : yi.length = Y.length := valid_length vyi
  have ly' : yi'.reverse.length = Y.length := by
    rw [List.length_reverse,valid_length vyi']
    simp [WordNode.dualWord]
  rw [T.alphabet_coupon_strip]
  have e := stripEntry_eq' T.q (T.pass s) (T.L.strand s,false) (T.L.strand s,true) Y c c' yi yi'.reverse ly ly'
  rw [List.reverse_reverse] at e
  rw [e]

/-- **The entry of the enlarged leaf** at the island label (for Lemma 14.13). -/
theorem ReplayTable.enlargedLeafLaw (s : Bool) : T.EnlargedLeafLaw T.islandLabel s := by
  intro Z z x r w hz hx vr vw
  rw [T.alphabet_coupon_islandLabel]
  exact T.islandLeafEntry s Z z x r w hz hx vr vw

/-- **The entry of the closure of a chart** at the island label (Lemma 14.37): the chart, its letter bent to the input
`Nᵛ`. -/
theorem ReplayTable.enlargedClosureLaw (s : Bool) : T.EnlargedClosureLaw T.islandLabel s := by
  intro N ch hch tt z x
  rw [T.alphabet_coupon_islandLabel]
  obtain ⟨-,hc,hp,hq,hs,-⟩ := T.chartsApart s ch hch
  rw [T.alphabet_coupon_physical (hs false).1 (hs true).1]
  simp only [physicalAlphabet,hc,hp,hq,↓reduceIte]
  exact T.islandCloseEntry s N ch hch tt z x

/-- **The labels of the shapes on the strand of a shore are its island labels**, a closure being that of a chart of
the shore. -/
theorem ReplayTable.islandLabel_mem_islandLabels (s : Bool) {sh : IslandShape}
    (hsh : sh = .cu (T.L.strand s) ∨ sh = .dp (T.L.strand s) ∨ (∃ Y, sh = .sl (T.L.strand s) Y) ∨
      (∃ Z, sh = .dl (T.L.strand s) Z) ∨ ∃ N, ∃ ch ∈ T.charts s, sh = .cl (T.L.strand s) N ch) :
    T.islandLabel sh ∈ T.islandLabels s := by
  rcases hsh with rfl | rfl | ⟨Y,rfl⟩ | ⟨Z,rfl⟩ | ⟨N,ch,hch,rfl⟩
  · simp [ReplayTable.islandLabel,ReplayTable.islandLabels,PhysicalLabels.strand]
  · simp [ReplayTable.islandLabel,ReplayTable.islandLabels,PhysicalLabels.strand]
  · simp [ReplayTable.islandLabel,ReplayTable.islandLabels,PhysicalLabels.strand]
  · simp [ReplayTable.islandLabel,ReplayTable.islandLabels,PhysicalLabels.strand]
  · simp only [ReplayTable.islandLabel,ReplayTable.islandLabels,PhysicalLabels.strand]
    exact List.mem_append_right _ (List.mem_map_of_mem hch)

end SymPlGH.Record.Direct
