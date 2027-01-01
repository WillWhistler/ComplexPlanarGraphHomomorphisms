module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerFrames

/-!
# The consumption keys of the weights

See Section 17. The weight of a vertex is consumed at a key: twice the
position of the step at which it is consumed, plus one for a vertex of degree one. Distinct
vertices have distinct keys (`vertexKey_inj`), so the lines of the weights not yet consumed
before key `T` (`linesFrom T`, last line consumed first) lose exactly the line of the vertex of
key `T` when `T` passes (`linesFrom_feed`, `linesFrom_skip`). At a step the key `2k` belongs to
the vertex of the step exactly when its weight is due there (`vertexKey_leg`, `vertexKey_up`),
the key `2k + 1` to the child of degree one of a down step (`vertexKey_odd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {steps : List WalkStep}

/-- A count of a predicate on an initial segment passes through every smaller value at a
position where the predicate holds. -/
theorem exists_filter_range_length (P : ℕ → Prop) [DecidablePred P] : ∀ (m c : ℕ),
    c < ((List.range m).filter fun i => P i).length →
      ∃ d < m, P d ∧ ((List.range d).filter fun i => P i).length = c
  | 0, c, h => by simp at h
  | m + 1, c, h => by
    rw [filter_range_succ_length] at h
    by_cases hc : c < ((List.range m).filter fun i => P i).length
    · obtain ⟨d, hd, hP, hcnt⟩ := exists_filter_range_length P m c hc
      exact ⟨d, by omega, hP, hcnt⟩
    · by_cases hPm : P m
      · simp only [hPm, ↓reduceIte] at h
        exact ⟨m, by omega, hPm, by omega⟩
      · simp only [hPm, ↓reduceIte] at h
        omega

/-- The number of vertices is the child counter after the last step. -/
theorem vertexCountN_eq : vertexCountN steps = childAt steps steps.length := rfl

variable (hv : ValidWalk steps)
include hv

omit hv in
/-- **The vertices**: the root and the children of the down steps. -/
theorem vertex_cases {u : ℕ} (hu : u < vertexCountN steps) :
    u = 0 ∨ ∃ d < steps.length, tagAt steps d = 0 ∧ childAt steps d = u := by
  rcases Nat.eq_zero_or_pos u with h | h
  · exact Or.inl h
  · right
    obtain ⟨d, hd, hP, hcnt⟩ := exists_filter_range_length (fun j => tagAt steps j = 0)
      steps.length (u - 1) (by unfold vertexCountN at hu; omega)
    exact ⟨d, hd, hP, by unfold childAt; omega⟩

omit hv in
/-- A child created at step `k` is a valid vertex. -/
theorem childAt_lt {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 0) :
    childAt steps k < vertexCountN steps := by
  unfold childAt vertexCountN
  have := filter_range_length_lt (fun j => tagAt steps j = 0) hk h
  omega

/-- The vertex of each step is a valid vertex. -/
theorem vertexAt_lt {k : ℕ} (hk : k < steps.length) : vertexAt steps k < vertexCountN steps := by
  have h1 := vertexAt_lt_next hv (show k < k + 1 by omega) hk
  rw [next_eq_childAt hv (k + 1) hk] at h1
  have h2 : childAt steps (k + 1) ≤ childAt steps steps.length := by
    unfold childAt
    have := filter_range_length_mono (fun j => tagAt steps j = 0) (show k + 1 ≤ steps.length by omega)
    omega
  rw [vertexCountN_eq]
  omega

omit hv in
/-- The first step is at the root vertex `0`. -/
theorem vertexAt_zero (hm : 0 < steps.length) : vertexAt steps 0 = 0 := by
  rw [vertexAt_eq steps hm]; rfl

/-- A vertex other than the root is visited by a step. -/
theorem visited {u : ℕ} (hu : u < vertexCountN steps) :
    u = 0 ∨ ∃ k < steps.length, vertexAt steps k = u := by
  rcases vertex_cases hu with h | ⟨d, hd, h0, hc⟩
  · exact Or.inl h
  · obtain ⟨p, -, -, hp, -, hvert⟩ := upOf_childAt hv hd h0
    exact Or.inr ⟨p, hp, hc ▸ hvert⟩

omit hv in
/-- The child counter is never `0`. -/
theorem childAt_ne_zero (k : ℕ) : childAt steps k ≠ 0 := by unfold childAt; omega

/-- The first step is a leg of the root. -/
theorem legPos_zero_zero (hm : 0 < steps.length) : legPos steps 0 0 = 0 := by
  have hl : isLegAt steps 0 = true := by
    have := vertexAt_up_ne_zero hv hm
    rcases tag_cases hv hm with h | h | h
    · simp [isLegAt, h]
    · exact absurd (vertexAt_zero hm) (this h)
    · simp [isLegAt, h]
  have := legPos_legIndex (steps := steps) hm hl
  rwa [vertexAt_zero hm, show legIndex steps 0 = 0 from rfl] at this

/-- **The keys**: twice a step at the vertex, or twice the down step into a vertex of degree
one plus one. -/
theorem vertexKey_cases (hm : 0 < steps.length) {u : ℕ} (hu : u < vertexCountN steps) :
    (∃ p < steps.length, vertexAt steps p = u ∧ vertexKey steps u = 2 * p) ∨
      (u ≠ 0 ∧ legCount steps u = 0 ∧ downInto steps u < steps.length ∧
        tagAt steps (downInto steps u) = 0 ∧ childAt steps (downInto steps u) = u ∧
        vertexKey steps u = 2 * downInto steps u + 1) := by
  have hdeg := degreeAt_eq hv (visited hv hu)
  by_cases hev : degreeAt steps u % 2 = 0
  · left
    by_cases h0 : u = 0
    · subst h0
      exact ⟨0, hm, vertexAt_zero hm, by simp [vertexKey, hev]⟩
    · by_cases h2 : 2 ≤ legCount steps u
      · obtain ⟨hp, hvp, -, -⟩ := legPos_spec (steps := steps) (show 1 < legCount steps u by omega)
        exact ⟨_, hp, hvp, by simp [vertexKey, hev, h0, h2]⟩
      · rcases vertex_cases hu with h | ⟨d, hd, hd0, hc⟩
        · exact absurd h h0
        · obtain ⟨p, hup, -, hp, -, hvert⟩ := upOf_childAt hv hd hd0
          rw [hc] at hup hvert
          exact ⟨p, hp, hvert, by simp [vertexKey, hev, h0, h2, hup]⟩
  · by_cases hl : u ≠ 0 ∧ legCount steps u = 0
    · right
      rcases vertex_cases hu with h | ⟨d, hd, hd0, hc⟩
      · exact absurd h hl.1
      · have hdi : downInto steps u = d := hc ▸ downInto_childAt hd hd0
        refine ⟨hl.1, hl.2, by omega, by rw [hdi]; exact hd0, by rw [hdi]; exact hc, ?_⟩
        simp [vertexKey, hev, hl]
    · left
      have hK : 1 ≤ legCount steps u := by
        by_cases h0 : u = 0
        · subst h0; simp only [↓reduceIte, Nat.add_zero] at hdeg; omega
        · omega
      obtain ⟨hp, hvp, -, -⟩ := legPos_spec (steps := steps) (show legCount steps u - 1 < legCount steps u by omega)
      refine ⟨_, hp, hvp, ?_⟩
      simp only [vertexKey, hev, hl, fieldLegOf, ↓reduceIte]

/-- **Distinct vertices have distinct keys.** -/
theorem vertexKey_inj (hm : 0 < steps.length) {u v : ℕ} (hu : u < vertexCountN steps)
    (hv' : v < vertexCountN steps) (h : vertexKey steps u = vertexKey steps v) : u = v := by
  rcases vertexKey_cases hv hm hu with ⟨p, -, hp, hk⟩ | ⟨-, -, -, -, hc, hk⟩ <;>
    rcases vertexKey_cases hv hm hv' with ⟨q, -, hq, hk'⟩ | ⟨-, -, -, -, hc', hk'⟩
  · rw [← hp, ← hq, show p = q by omega]
  · omega
  · omega
  · rw [← hc, ← hc', show downInto steps u = downInto steps v by omega]

/-- Every vertex key is less than twice the number of steps. -/
theorem vertexKey_lt (hm : 0 < steps.length) {u : ℕ} (hu : u < vertexCountN steps) :
    vertexKey steps u < 2 * steps.length := by
  rcases vertexKey_cases hv hm hu with ⟨p, hp, -, hk⟩ | ⟨-, -, hd, -, -, hk⟩ <;> omega

/-- A key `2k` belongs to the vertex of the step `k`. -/
theorem vertexKey_even (hm : 0 < steps.length) {u k : ℕ} (hu : u < vertexCountN steps)
    (h : vertexKey steps u = 2 * k) : u = vertexAt steps k := by
  rcases vertexKey_cases hv hm hu with ⟨p, -, hp, hk⟩ | ⟨-, -, -, -, -, hk⟩
  · rw [← hp, show p = k by omega]
  · omega

/-- **The key `2k + 1`** belongs to the child of degree one of the down step `k`. -/
theorem vertexKey_odd (hm : 0 < steps.length) {u k : ℕ} (hu : u < vertexCountN steps)
    (h : vertexKey steps u = 2 * k + 1) :
    tagAt steps k = 0 ∧ childAt steps k = u ∧ legCount steps u = 0 := by
  rcases vertexKey_cases hv hm hu with ⟨p, -, -, hk⟩ | ⟨-, hK, -, ht, hc, hk⟩
  · omega
  · have : downInto steps u = k := by omega
    rw [this] at ht hc
    exact ⟨ht, hc, hK⟩

/-- A leaf child created at step `k` has key `2k + 1`. -/
theorem vertexKey_child {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 0)
    (hK : legCount steps (childAt steps k) = 0) :
    vertexKey steps (childAt steps k) = 2 * k + 1 := by
  have hdeg := degreeAt_eq hv (visited hv (childAt_lt hk h))
  have hne := childAt_ne_zero (steps := steps) k
  simp only [hne, ↓reduceIte, hK] at hdeg
  simp [vertexKey, hdeg, hne, hK, downInto_childAt hk h]

/-- **The key `2k` at a leg** `k` of `u` with index `j`: the even weight of `u` is due before
the leg, or the leg is its last. -/
theorem vertexKey_leg {k u : ℕ} (hk : k < steps.length) (hl : isLegAt steps k = true)
    (hu : vertexAt steps k = u) :
    vertexKey steps u = 2 * k ↔
      (degreeAt steps u % 2 = 0 ∧ (if u = 0 then legIndex steps k = 0 else legIndex steps k = 1)) ∨
      (degreeAt steps u % 2 = 1 ∧ legIndex steps k + 1 = legCount steps u) := by
  have hm : 0 < steps.length := by omega
  have hjK : legIndex steps k < legCount steps u := hu ▸ legIndex_lt_legCount hk hl
  have hpos : legPos steps u (legIndex steps k) = k := hu ▸ legPos_legIndex hk hl
  have hdeg : degreeAt steps u = legCount steps u + if u = 0 then 0 else 1 :=
    degreeAt_eq hv (visited hv (hu ▸ vertexAt_lt hv hk))
  have hidx : ∀ i, i < legCount steps u → (legPos steps u i = k ↔ i = legIndex steps k) := by
    intro i hi
    constructor
    · intro e; have := (legPos_spec hi).2.2.2; rw [e] at this; exact this.symm
    · intro e; rw [e, hpos]
  by_cases hev : degreeAt steps u % 2 = 0
  · rw [or_iff_left (fun h : _ ∧ _ => by have := h.1; omega), and_iff_right hev]
    by_cases h0 : u = 0
    · subst h0
      simp only [vertexKey, hev, ↓reduceIte, Nat.mul_zero]
      constructor
      · intro e
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      · intro e
        rw [e, legPos_zero_zero hv hm] at hpos
        omega
    · simp only [vertexKey, hev, h0, ↓reduceIte]
      by_cases h2 : 2 ≤ legCount steps u
      · simp only [h2, ↓reduceIte]
        rw [show (2 * legPos steps u 1 = 2 * k) ↔ (legPos steps u 1 = k) from
          ⟨fun e => by omega, fun e => by omega⟩, hidx 1 (by omega)]
        exact ⟨Eq.symm, Eq.symm⟩
      · simp only [h2, ↓reduceIte]
        have hup : tagAt steps (upOf steps u) = 1 := by
          rcases vertex_cases (hu ▸ vertexAt_lt hv hk) with h | ⟨d, hd, hd0, hc⟩
          · exact absurd h h0
          · obtain ⟨p, hup, -, -, ht, -⟩ := upOf_childAt hv hd hd0
            rw [← hc, hup]; exact ht
        constructor
        · intro e
          have : upOf steps u = k := by omega
          rw [this] at hup; simp [isLegAt, hup] at hl
        · intro e; omega
  · have hodd : degreeAt steps u % 2 = 1 := by omega
    rw [or_iff_right (fun h : _ ∧ _ => hev h.1), and_iff_right hodd]
    have hnl : ¬ (u ≠ 0 ∧ legCount steps u = 0) := by omega
    simp only [vertexKey, hev, hnl, fieldLegOf, ↓reduceIte]
    rw [show (2 * legPos steps u (legCount steps u - 1) = 2 * k) ↔
      (legPos steps u (legCount steps u - 1) = k) from ⟨fun e => by omega, fun e => by omega⟩,
      hidx _ (by omega)]
    exact ⟨fun e => by omega, fun e => by omega⟩

/-- **The key `2k` at an up step** `k` of `u`: the even weight of a vertex with at most one leg. -/
theorem vertexKey_up {k u : ℕ} (hk : k < steps.length) (h : tagAt steps k = 1)
    (hu : vertexAt steps k = u) :
    vertexKey steps u = 2 * k ↔ degreeAt steps u % 2 = 0 ∧ legCount steps u ≤ 1 := by
  have h0 : u ≠ 0 := hu ▸ vertexAt_up_ne_zero hv hk h
  have hupk : upOf steps u = k := hu ▸ (upOf_eq_of_up hv hk h).1
  have hnotleg : ∀ i, i < legCount steps u → legPos steps u i ≠ k := by
    intro i hi e
    have := (legPos_spec hi).2.2.1
    rw [e] at this; simp [isLegAt, h] at this
  by_cases hev : degreeAt steps u % 2 = 0
  · simp only [hev, true_and]
    by_cases h2 : 2 ≤ legCount steps u
    · simp only [vertexKey, hev, h0, h2, ↓reduceIte]
      have := hnotleg 1 (by omega)
      constructor
      · intro e; exact absurd (by omega) this
      · intro e; omega
    · simp only [vertexKey, hev, h0, h2, ↓reduceIte]
      rw [hupk]
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hev, false_and, iff_false]
    intro e
    by_cases hl : u ≠ 0 ∧ legCount steps u = 0
    · unfold vertexKey at e
      rw [ite_eq_right_of_eq_false _ _ (eq_false hev), ite_eq_left_of_eq_true _ _ (eq_true hl)] at e
      omega
    · simp only [vertexKey, hev, hl, fieldLegOf, ↓reduceIte] at e
      have := hnotleg (legCount steps u - 1) (by omega)
      omega

omit hv in
/-- In a list sorted by `f`, the entries with `T ≤ f` are those with `f = T` followed by those
with `T + 1 ≤ f`. -/
theorem filter_le_split {α : Type} (f : α → ℕ) (T : ℕ) : ∀ (l : List α),
    l.Pairwise (fun a b => f a ≤ f b) →
      l.filter (fun a => T ≤ f a) = l.filter (fun a => f a = T) ++ l.filter (fun a => T + 1 ≤ f a)
  | [], _ => rfl
  | a :: l, hs => by
    rw [List.pairwise_cons] at hs
    have ih := filter_le_split f T l hs.2
    by_cases h1 : f a = T
    · simp [h1, ih]
    · by_cases h2 : T < f a
      · have hnil : l.filter (fun a => f a = T) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb; have := hs.1 b hb; simp only [decide_eq_true_eq]; omega
        have e1 : (a :: l).filter (fun a => T ≤ f a) = a :: l.filter (fun a => T ≤ f a) :=
          List.filter_cons_of_pos (by simpa using (show T ≤ f a by omega))
        have e2 : (a :: l).filter (fun a => f a = T) = l.filter (fun a => f a = T) := by simp [h1]
        have e3 : (a :: l).filter (fun a => T + 1 ≤ f a) = a :: l.filter (fun a => T + 1 ≤ f a) :=
          List.filter_cons_of_pos (by simpa using (show T + 1 ≤ f a by omega))
        rw [e1, e2, e3, ih, hnil]; rfl
      · have e1 : (a :: l).filter (fun a => T ≤ f a) = l.filter (fun a => T ≤ f a) :=
          List.filter_cons_of_neg (by simpa using (show ¬ T ≤ f a by omega))
        have e2 : (a :: l).filter (fun a => f a = T) = l.filter (fun a => f a = T) := by simp [h1]
        have e3 : (a :: l).filter (fun a => T + 1 ≤ f a) = l.filter (fun a => T + 1 ≤ f a) :=
          List.filter_cons_of_neg (by simpa using (show ¬ T + 1 ≤ f a by omega))
        rw [e1, e2, e3, ih]

omit hv in
/-- The consumption order lists the vertices in increasing key order. -/
theorem consumptionOrder_pairwise :
    (consumptionOrder steps).Pairwise (fun a b => vertexKey steps a ≤ vertexKey steps b) := by
  have := List.pairwise_mergeSort (le := fun u v => decide (vertexKey steps u ≤ vertexKey steps v))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.range (vertexCountN steps))
  simpa [consumptionOrder] using this

omit hv in
/-- The consumption order contains exactly the vertices of the walk. -/
theorem mem_consumptionOrder {u : ℕ} : u ∈ consumptionOrder steps ↔ u < vertexCountN steps := by
  simp [consumptionOrder]

omit hv in
/-- The consumption order lists each vertex once. -/
theorem consumptionOrder_nodup : (consumptionOrder steps).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr List.nodup_range

omit hv in
/-- The lines of the weights with key at least `T`, the line consumed first last. -/
def linesFrom (hN : 0 < N) (steps : List WalkStep) (T : ℕ) : List (LineLetter N) :=
  (((consumptionOrder steps).filter fun u => T ≤ vertexKey steps u).map (vertexLine hN steps)).reverse

omit hv in
/-- The lines consumed from key `0` on are all consumed lines, reversed. -/
theorem linesFrom_zero (hN : 0 < N) : linesFrom hN steps 0 = (consumedLines hN steps).reverse := by
  simp [linesFrom, consumedLines]

/-- No lines are consumed from the last key on. -/
theorem linesFrom_end (hN : 0 < N) (hm : 0 < steps.length) : linesFrom hN steps (2 * steps.length) = [] := by
  simp only [linesFrom, List.reverse_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    decide_eq_true_eq, not_le]
  intro u hu
  exact vertexKey_lt hv hm (mem_consumptionOrder.mp hu)

/-- **The line of the vertex of key `T` is consumed when `T` passes.** -/
theorem linesFrom_feed (hN : 0 < N) (hm : 0 < steps.length) {T u : ℕ} (hu : u < vertexCountN steps)
    (hT : vertexKey steps u = T) :
    linesFrom hN steps T = linesFrom hN steps (T + 1) ++ [vertexLine hN steps u] := by
  unfold linesFrom
  rw [filter_le_split _ T _ consumptionOrder_pairwise]
  have hone : (consumptionOrder steps).filter (fun a => vertexKey steps a = T) = [u] := by
    have hnd : ((consumptionOrder steps).filter (fun a => vertexKey steps a = T)).Nodup :=
      consumptionOrder_nodup.filter _
    have hall : ∀ x ∈ (consumptionOrder steps).filter (fun a => vertexKey steps a = T), x = u := by
      intro x hx
      rw [List.mem_filter, mem_consumptionOrder, decide_eq_true_eq] at hx
      exact vertexKey_inj hv hm hx.1 hu (hx.2.trans hT.symm)
    have hmem : u ∈ (consumptionOrder steps).filter (fun a => vertexKey steps a = T) := by
      rw [List.mem_filter, mem_consumptionOrder, decide_eq_true_eq]; exact ⟨hu, hT⟩
    cases hl : (consumptionOrder steps).filter (fun a => vertexKey steps a = T) with
    | nil => rw [hl] at hmem; simp at hmem
    | cons a t =>
      rw [hl] at hnd hall
      have ha := hall a List.mem_cons_self
      cases t with
      | nil => rw [ha]
      | cons b t =>
        have hb := hall b (by simp)
        rw [List.nodup_cons] at hnd
        exact absurd (by rw [ha, hb]; exact List.mem_cons_self) hnd.1
  rw [hone]
  simp

omit hv in
/-- Without a vertex of key `T` nothing is consumed. -/
theorem linesFrom_skip (hN : 0 < N) {T : ℕ} (h : ∀ u < vertexCountN steps, vertexKey steps u ≠ T) :
    linesFrom hN steps T = linesFrom hN steps (T + 1) := by
  unfold linesFrom
  rw [filter_le_split _ T _ consumptionOrder_pairwise]
  have hnil : (consumptionOrder steps).filter (fun a => vertexKey steps a = T) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simpa using h x (mem_consumptionOrder.mp hx)
  rw [hnil, List.nil_append]

/-- **The lines at the key `2k`.** -/
theorem linesFrom_even (hN : 0 < N) {k : ℕ} (hk : k < steps.length) :
    linesFrom hN steps (2 * k) =
      linesFrom hN steps (2 * k + 1) ++
        (if vertexKey steps (vertexAt steps k) = 2 * k then [vertexLine hN steps (vertexAt steps k)]
         else []) := by
  have hm : 0 < steps.length := by omega
  split_ifs with h
  · exact linesFrom_feed hv hN hm (vertexAt_lt hv hk) h
  · rw [List.append_nil]
    apply linesFrom_skip hN
    intro u hu e
    rw [vertexKey_even hv hm hu e] at e
    exact h e

/-- **The lines at the key `2k + 1`.** -/
theorem linesFrom_odd (hN : 0 < N) {k : ℕ} (hk : k < steps.length) :
    linesFrom hN steps (2 * k + 1) =
      linesFrom hN steps (2 * (k + 1)) ++
        (if tagAt steps k = 0 ∧ legCount steps (childAt steps k) = 0 then
          [vertexLine hN steps (childAt steps k)] else []) := by
  have hm : 0 < steps.length := by omega
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  split_ifs with h
  · exact linesFrom_feed hv hN hm (childAt_lt hk h.1) (vertexKey_child hv hk h.1 h.2)
  · rw [List.append_nil]
    apply linesFrom_skip hN
    intro u hu e
    obtain ⟨h1, h2, h3⟩ := vertexKey_odd hv hm hu e
    exact h ⟨h1, h2 ▸ h3⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord
