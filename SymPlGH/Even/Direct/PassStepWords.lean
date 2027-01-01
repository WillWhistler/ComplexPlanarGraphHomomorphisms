module

public import SymPlGH.Even.Direct.PassStepRegion
public import SymPlGH.Even.Direct.SlideStepLabels

/-!
# The words and the origins of the corner pass

Lemmas 14.8 and 14.23. After the corner pass the bundled
wires `B` and `B'` carry the concatenated word of the crossings, and the crossed ribbons keep their words
(`ReplayTable.passStep_bundleWords`; the renamed old ribbons carry the words of their originals by
`ReplayTable.passStep_words`). The letters of the concatenated word are the letters of the crossings at their places,
up to the flag (`crossWord_fst`).

The events of the pass carry the `i`-th letter of the crossings to the `i`-th letters of `B` and `B'`, and every
letter of `e` to the letter of `σ e` at its place; these are the only origins, since the events write distinct
ribbons (`passEvents_strands_bundle`, `passEvents_strand_renamed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The length of the concatenated word of the crossings. -/
theorem length_crossWord (word : ℕ → Word) (ξ : List (ℕ × Bool)) :
    (crossWord word ξ).length = crossLength (fun e => (word e).length) ξ := by
  induction ξ with
  | nil => rfl
  | cons q ξ ih =>
      simp only [crossWord, List.flatMap_cons, List.length_append, crossLength, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
      congr 1
      unfold portWord
      split <;> simp [WordNode.dualWord]

/-- **The letters of the concatenated word are the letters of the crossings at their places**, up to the flag. -/
theorem crossWord_fst (word : ℕ → Word) : ∀ (ξ : List (ℕ × Bool)) (k : ℕ) (x : ℕ × ℕ),
    (crossPos (fun e => (word e).length) ξ)[k]? = some x →
      ((crossWord word ξ)[k]?).map Prod.fst = ((word x.1)[x.2]?).map Prod.fst
  | [], k, x, hx => by simp [crossPos] at hx
  | q :: ξ, k, x, hx => by
      have hl : (portWord word q).length = (word q.1).length := by
        unfold portWord
        split <;> simp [WordNode.dualWord]
      simp only [crossWord, List.flatMap_cons]
      rcases crossPos_head _ q ξ hx with ⟨hk, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ | ⟨hk, hx'⟩
      · rw [List.getElem?_append_left (by rw [hl]; exact hk)]
        simp [portWord, hq]
      · rw [List.getElem?_append_left (by rw [hl]; exact hk)]
        simp only [portWord, hq, ↓reduceIte, WordNode.dualWord]
        have hk' : k < (word q.1).length := hk
        rw [List.getElem?_map, List.getElem?_reverse' (j := (word q.1).length - 1 - k) (by omega),
          Option.map_map]
        rcases (word q.1)[(word q.1).length - 1 - k]? with _ | ⟨a, b⟩ <;> rfl
      · rw [List.getElem?_append_right (by rw [hl]; exact hk), hl]
        exact crossWord_fst word ξ _ x hx'

/-- **An old letter of a ribbon carrying the concatenated word has a place among the crossings**, an old letter
there. -/
theorem bundle_place {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {p p' : MacroState}
    {ξ : List (ℕ × Bool)} {y i : ℕ} (hy : macroWord p'.1 y = crossWord (macroWord p.1) ξ)
    (old : OldPlace T p' (y, i)) :
    ∃ z, (crossPos (fun e => (macroWord p.1 e).length) ξ)[i]? = some z ∧ OldPlace T p z := by
  obtain ⟨c, hc, hold⟩ := old
  simp only at hc
  rw [hy] at hc
  have hi : i < (crossPos (fun e => (macroWord p.1 e).length) ξ).length := by
    rw [length_crossPos, ← length_crossWord]
    exact (List.getElem?_eq_some_iff.mp hc).1
  refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
  have hfst := crossWord_fst (macroWord p.1) ξ i _ (List.getElem?_eq_getElem hi)
  have hfst' : ((macroWord p.1 (crossPos (fun e => (macroWord p.1 e).length) ξ)[i].1)[
      (crossPos (fun e => (macroWord p.1 e).length) ξ)[i].2]?).map Prod.fst = some c.1 := by
    rw [← hfst, hc]
    rfl
  obtain ⟨c', hc', e'⟩ := Option.map_eq_some_iff.mp hfst'
  exact ⟨c', hc', e' ▸ hold⟩

/-- The places of the crossings depend only on the lengths of their ribbons. -/
theorem crossPos_congr {len len' : ℕ → ℕ} : ∀ {ξ : List (ℕ × Bool)}, (∀ q ∈ ξ, len' q.1 = len q.1) →
    crossPos len' ξ = crossPos len ξ
  | [], _ => rfl
  | q :: ξ, h => by
      have ih := crossPos_congr (len := len) (len' := len') (ξ := ξ) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      have hq := h q List.mem_cons_self
      simp only [crossPos, List.flatMap_cons] at ih ⊢
      rw [hq, ih]

/-- **The strands into the bundled wires**: the `i`-th letter of the crossings reaches the `i`-th letter of `B` through
the events of the wire, and the `i`-th letter of `B'` through its continuation. -/
theorem passEvents_strands_bundle (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) {i : ℕ} {z : ℕ × ℕ}
    (hz : (crossPos len (pathCrossings fs))[i]? = some z) :
    Relation.TransGen (StrandStep (passEvents len tmp σ fs B B')) z (B, i) ∧
      Relation.TransGen (StrandStep (passEvents len tmp σ fs B B')) z (B', i) := by
  have hB := transGen_strandStep_mono (E' := passEvents len tmp σ fs B B')
    (fun ev hev => List.mem_append_left _ (List.mem_append_left _ hev))
    (strands_bundleEvents len tmp B (pathCrossings fs) i z hz)
  have hi : i < crossLength len (pathCrossings fs) := by
    rw [← length_crossPos]
    exact (List.getElem?_eq_some_iff.mp hz).1
  refine ⟨hB, hB.tail ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
    step_continuation.mpr ⟨i, hi, rfl, rfl⟩⟩⟩

/-- **The strand into a renamed old ribbon**: the letter of its original at its place. -/
theorem passEvents_strand_renamed (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) {e k : ℕ}
    (he : e ∈ fs.flatMap leafOld) (hk : k < len e) :
    StrandStep (passEvents len tmp σ fs B B') (e, k) (σ e, k) :=
  ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun e => (WiringEvent.continuation,
    [(e, 0, len e), (σ e, 0, len e)])) he), step_continuation.mpr ⟨k, hk, rfl, rfl⟩⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Pass

variable {st st' : MacroState} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B B' e₀ : ℕ}
  {tmp : ℕ → ℕ}

/-- **The words of the crossings and of the bundled wires after the corner pass**: the crossed ribbons keep their words
and are written by no event, and the two bundled wires carry the concatenated word of the crossings. -/
theorem passStep_bundleWords
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) :
    (∀ e ∈ fs.flatMap leafOld, e ∈ st.1.ribbonNames ∧ e ∈ st'.1.ribbonNames ∧ macroWord st'.1 e = macroWord st.1 e ∧
      ∀ ev ∈ passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B', ∀ iv ∈ ev.outputs, iv.1 ≠ e) ∧
    macroWord st'.1 B = crossWord (macroWord st.1) (pathCrossings fs) ∧
    macroWord st'.1 B' = crossWord (macroWord st.1) (pathCrossings fs) := by
  set ξ := pathCrossings fs with hξ
  have oldIn : ∀ e ∈ fs.flatMap leafOld, e ∈ st.1.ribbonNames := fun e he => by
    obtain ⟨v, hv, q, hq, hqe⟩ := T.leafOld_port fs he
    exact hqe ▸ h.wf.ports v (h.nodes v (List.mem_cons_of_mem _ hv)) q hq
  have oldIn' : ∀ e ∈ fs.flatMap leafOld, e ∈ st'.1.ribbonNames := fun e he => by
    obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨fl, hc⟩ := leafOld_crossing f e he'
    have hb : bundleNode e₀ (st.1.crossAt ξ) B' ξ ∈ st'.1.2.2 := by
      rw [h.nodes_eq]
      exact List.mem_append_right _ (by simp [bundlePassNodes, hξ])
    have hq : (e, !fl) ∈ (bundleNode e₀ (st.1.crossAt ξ) B' ξ).2 := by
      simp only [bundleNode]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(e, fl),
        List.mem_reverse.mpr (List.mem_flatMap.mpr ⟨f, hf, hc⟩), rfl⟩)
    exact h.wf'.ports _ hb _ hq
  have crossIn : ∀ e ∈ ξ.map Prod.fst, e ∈ st.1.2.1.map Prod.fst := fun e he =>
    oldIn e ((pathCrossings_perm fs).subset he)
  have cw : (st.1.1 ++ crossNodes st.1.address st.1.1.length ξ).word (st.1.crossAt ξ) =
      crossWord (macroWord st.1) ξ := st.1.word_crossAt h.wf ξ crossIn
  refine ⟨fun e he => ⟨oldIn e he, oldIn' e he, (h.both_ribbon (oldIn' e he) (oldIn e he)).1,
    (h.both_ribbon (oldIn' e he) (oldIn e he)).2⟩, ?_, ?_⟩
  · rw [h.fresh_word (e := B) (a := st.1.crossAt ξ) (by simp [bundlePassFresh]) BNew]
    exact cw
  · rw [h.fresh_word (e := B') (a := st.1.crossAt ξ) (by simp [bundlePassFresh]) B'New]
    exact cw

end Pass

end ReplayTable

end SymPlGH.Record.Direct
