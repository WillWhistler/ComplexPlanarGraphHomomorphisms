module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScan

/-!
# The vertices of a walk of a plane tree

Lemma 17.26 (the tree); facts on the list functions of
`CompilerScan` used by the typing of the compiled expression.

The stack of the walk before each step (`stackState`: the vertices from the current one to the
root, and the next fresh vertex) gives the vertex of every position (`vertexAt_eq`). On a
**valid walk** (`ValidWalk`: every step is a down step, an up step from a vertex other than the
root, or a leg, and the walk returns to the root) the stack is strictly decreasing with the root
at its bottom, every position has a vertex below the next fresh one, and the leg of index `i` of
a vertex is found at the position whose leg index is `i` (`legPos_legIndex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

/-- One step of the stack of a walk. -/
def stackStep (st : List ℕ × ℕ) (s : WalkStep) : List ℕ × ℕ :=
  match s.1 with
  | 0 => (st.2 :: st.1, st.2 + 1)
  | 1 => (st.1.tail, st.2)
  | _ => st

/-- The stack before a position (the current vertex first) and the next fresh vertex. -/
def stackState (steps : List WalkStep) (k : ℕ) : List ℕ × ℕ :=
  (steps.take k).foldl stackStep ([0], 1)

/-- The auxiliary walk vertices are the vertices of the steps. -/
theorem walkVerticesAux_eq : ∀ (l : List WalkStep) (s : List ℕ) (n : ℕ),
    walkVerticesAux s n l =
      (List.range l.length).map fun k => ((l.take k).foldl stackStep (s, n)).1.headD 0
  | [], _, _ => rfl
  | a :: l, s, n => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [walkVerticesAux, List.take_zero, List.foldl_nil]
    congr 1
    obtain ⟨t, e⟩ := a
    rcases t with _ | _ | t
    · simp only [walkVerticesAux_eq l, Function.comp_def, List.take_succ_cons, List.foldl_cons,
        stackStep]
    · simp only [walkVerticesAux_eq l, Function.comp_def, List.take_succ_cons, List.foldl_cons,
        stackStep]
    · simp only [walkVerticesAux_eq l, Function.comp_def, List.take_succ_cons, List.foldl_cons,
        stackStep]

variable (steps : List WalkStep)

/-- The vertex of step `k` is the top of the stack before it. -/
theorem vertexAt_eq {k : ℕ} (hk : k < steps.length) :
    vertexAt steps k = (stackState steps k).1.headD 0 := by
  simp [vertexAt, walkVertices, walkVerticesAux_eq, stackState, List.getD_eq_getElem?_getD, hk]

/-- The stack after step `k` is one stack step applied to the stack before it. -/
theorem stackState_succ {k : ℕ} (hk : k < steps.length) :
    stackState steps (k + 1) = stackStep (stackState steps k) (steps.getD k (0, 0)) := by
  simp only [stackState, List.take_add_one, List.foldl_append, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_cons, List.foldl_nil,
    Option.getD_some]

/-- The initial stack holds the root, with next vertex `1`. -/
theorem stackState_zero : stackState steps 0 = ([0], 1) := rfl

/-- **A valid walk**: every step is a down step, an up step from a vertex other than the root,
or a leg, and the walk ends at the root. -/
structure ValidWalk : Prop where
  tag_le : ∀ k < steps.length, tagAt steps k ≤ 2
  up_ok : ∀ k < steps.length, tagAt steps k = 1 → 2 ≤ (stackState steps k).1.length
  returns : (stackState steps steps.length).1 = [0]

/-- A good stack: nonempty, the root at the bottom, strictly decreasing, below the next fresh
vertex. -/
def StackGood (st : List ℕ × ℕ) : Prop :=
  st.1 ≠ [] ∧ st.1.getLast? = some 0 ∧ st.1.Pairwise (· > ·) ∧ ∀ x ∈ st.1, x < st.2

variable {steps}

/-- Along a valid walk every stack state is well formed. -/
theorem stackGood_stackState (hv : ValidWalk steps) :
    ∀ k ≤ steps.length, StackGood (stackState steps k) := by
  intro k
  induction k with
  | zero => intro _; simp [StackGood, stackState_zero]
  | succ k ih =>
    intro hk
    have hk' : k < steps.length := by omega
    obtain ⟨hne, hlast, hpw, hlt⟩ := ih (by omega)
    rw [stackState_succ steps hk']
    have htag := hv.tag_le k hk'
    have hup := hv.up_ok k hk'
    unfold tagAt at htag hup
    generalize steps.getD k (0, 0) = st at htag hup ⊢
    obtain ⟨t, e⟩ := st
    simp only at htag hup
    rcases t with _ | _ | t
    · simp only [stackStep]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons]
        cases h : (stackState steps k).1 with
        | nil => exact absurd h hne
        | cons a l =>
          rw [h] at hlast
          rw [hlast]; rfl
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hlt x hx; omega
    · have h2 := hup rfl
      simp only [stackStep]
      obtain ⟨a, b, l, hl⟩ : ∃ a b l, (stackState steps k).1 = a :: b :: l := by
        match h : (stackState steps k).1, h2 with
        | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
      rw [hl] at hlast hpw hlt ⊢
      refine ⟨by simp, ?_, (List.pairwise_cons.mp hpw).2, fun x hx => hlt x (by simp_all)⟩
      simpa [List.getLast?_cons_cons] using hlast
    · have ht : t = 0 := by omega
      subst ht
      exact ⟨hne, hlast, hpw, hlt⟩

/-- A down step pushes a new vertex. -/
theorem stackState_succ_down {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 0) :
    stackState steps (k + 1) = ((stackState steps k).2 :: (stackState steps k).1,
      (stackState steps k).2 + 1) := by
  rw [stackState_succ steps hk]
  unfold tagAt at h
  generalize steps.getD k (0, 0) = st at h ⊢
  obtain ⟨t, e⟩ := st
  simp only at h
  subst h
  rfl

/-- An up step pops the top vertex. -/
theorem stackState_succ_up {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 1) :
    stackState steps (k + 1) = ((stackState steps k).1.tail, (stackState steps k).2) := by
  rw [stackState_succ steps hk]
  unfold tagAt at h
  generalize steps.getD k (0, 0) = st at h ⊢
  obtain ⟨t, e⟩ := st
  simp only at h
  subst h
  rfl

/-- A leg step leaves the stack unchanged. -/
theorem stackState_succ_leg {k : ℕ} (hk : k < steps.length) (h : tagAt steps k = 2) :
    stackState steps (k + 1) = stackState steps k := by
  rw [stackState_succ steps hk]
  unfold tagAt at h
  generalize steps.getD k (0, 0) = st at h ⊢
  obtain ⟨t, e⟩ := st
  simp only at h
  subst h
  rfl

/-- Each step of a valid walk is a down step, an up step or a leg. -/
theorem tag_cases (hv : ValidWalk steps) {k : ℕ} (hk : k < steps.length) :
    tagAt steps k = 0 ∨ tagAt steps k = 1 ∨ tagAt steps k = 2 := by
  have := hv.tag_le k hk; omega

/-- The next fresh vertex never decreases. -/
theorem next_mono (hv : ValidWalk steps) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps.length) :
    (stackState steps j).2 ≤ (stackState steps k).2 := by
  induction k with
  | zero => simp_all
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_refl _
    · have hk' : k < steps.length := by omega
      have := ih (by omega) (by omega)
      rcases tag_cases hv hk' with h | h | h
      · rw [stackState_succ_down hk' h]; simp only; omega
      · rw [stackState_succ_up hk' h]; exact this
      · rw [stackState_succ_leg hk' h]; exact this

/-- The vertex of a position is on top of its stack. -/
theorem vertexAt_mem (hv : ValidWalk steps) {k : ℕ} (hk : k < steps.length) :
    vertexAt steps k ∈ (stackState steps k).1 := by
  rw [vertexAt_eq steps hk]
  obtain ⟨hne, -⟩ := stackGood_stackState hv k (le_of_lt hk)
  cases h : (stackState steps k).1 with
  | nil => exact absurd h hne
  | cons a l => simp

/-- The vertex of an earlier step is below the next vertex counter. -/
theorem vertexAt_lt_next (hv : ValidWalk steps) {j k : ℕ} (hjk : j < k) (hk : k ≤ steps.length) :
    vertexAt steps j < (stackState steps k).2 :=
  lt_of_lt_of_le ((stackGood_stackState hv j (by omega)).2.2.2 _ (vertexAt_mem hv (by omega)))
    (next_mono hv (le_of_lt hjk) hk)

/-- A vertex off the stack and below the next fresh vertex never returns. -/
theorem not_mem_stack_of_le (hv : ValidWalk steps) {c j : ℕ} (hc : c ∉ (stackState steps j).1)
    (hcn : c < (stackState steps j).2) : ∀ k, j ≤ k → k ≤ steps.length → c ∉ (stackState steps k).1 := by
  intro k hjk hk
  induction k with
  | zero => simp_all
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hc
    · have hk' : k < steps.length := by omega
      have ih' := ih (by omega) (by omega)
      have hn := next_mono hv (show j ≤ k by omega) (by omega)
      rcases tag_cases hv hk' with h | h | h
      · rw [stackState_succ_down hk' h]
        simp only [List.mem_cons, not_or]
        exact ⟨by omega, ih'⟩
      · rw [stackState_succ_up hk' h]
        exact fun hm => ih' (List.mem_of_mem_tail hm)
      · rw [stackState_succ_leg hk' h]; exact ih'

/-- The first position of `range m` satisfying a predicate. -/
theorem findIdx_range_eq {m k : ℕ} (P : ℕ → Bool) (hk : k < m) (hP : P k = true)
    (hmin : ∀ j < k, P j = false) : (List.range m).findIdx P = k := by
  rw [List.findIdx_eq (by simpa using hk)]
  refine ⟨by simpa using hP, fun j hj => ?_⟩
  simpa using hmin j hj

/-- The number of `i < k + 1` satisfying `P` is that for `i < k`, plus one if `P k`. -/
theorem filter_range_succ_length (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((List.range (k + 1)).filter fun j => P j).length =
      ((List.range k).filter fun j => P j).length + if P k then 1 else 0 := by
  rw [List.range_succ, List.filter_append]
  by_cases h : P k <;> simp [h]

/-- The number of `i < j` satisfying `P` is monotone in `j`. -/
theorem filter_range_length_mono (P : ℕ → Prop) [DecidablePred P] {j k : ℕ} (hjk : j ≤ k) :
    ((List.range j).filter fun i => P i).length ≤ ((List.range k).filter fun i => P i).length := by
  induction k with
  | zero => simp_all
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_refl _
    · rw [filter_range_succ_length]; have := ih (by omega); omega

/-- If `P j` and `j < k`, fewer `i < j` than `i < k` satisfy `P`. -/
theorem filter_range_length_lt (P : ℕ → Prop) [DecidablePred P] {j k : ℕ} (hjk : j < k)
    (hj : P j) :
    ((List.range j).filter fun i => P i).length < ((List.range k).filter fun i => P i).length := by
  have h1 := filter_range_succ_length P j
  have h2 := filter_range_length_mono P (show j + 1 ≤ k by omega)
  simp only [hj, ↓reduceIte] at h1
  omega

/-- Along a valid walk, the next vertex counter is the child counter. -/
theorem next_eq_childAt (hv : ValidWalk steps) : ∀ k ≤ steps.length,
    (stackState steps k).2 = childAt steps k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk' : k < steps.length := by omega
    have ih' := ih (by omega)
    unfold childAt at ih' ⊢
    rw [filter_range_succ_length]
    rcases tag_cases hv hk' with h | h | h
    · rw [stackState_succ_down hk' h]; simp only [h, ↓reduceIte]; omega
    · rw [stackState_succ_up hk' h]; simp only [h]; simp [ih']
    · rw [stackState_succ_leg hk' h]; simp only [h]; simp [ih']

/-- **The legs of a vertex have increasing indices**, so the leg of index `legIndex k` is at
`k`. -/
theorem legPos_legIndex {k : ℕ} (hk : k < steps.length) (hleg : isLegAt steps k = true) :
    legPos steps (vertexAt steps k) (legIndex steps k) = k := by
  unfold legPos
  apply findIdx_range_eq _ hk (by simp [hleg])
  intro j hj
  simp only [decide_eq_false_iff_not, not_and]
  intro hv hl hidx
  have := filter_range_length_lt
    (fun i => vertexAt steps i = vertexAt steps k ∧ isLegAt steps i = true) hj ⟨hv, hl⟩
  unfold legIndex at hidx
  rw [hv] at hidx
  omega

/-- Along a valid walk, the top vertex of the stack does not reappear below it. -/
theorem head_not_mem_tail (hv : ValidWalk steps) {k : ℕ} (hk : k ≤ steps.length) {a : ℕ}
    {l : List ℕ} (h : (stackState steps k).1 = a :: l) : a ∉ l := by
  have hpw := (stackGood_stackState hv k hk).2.2.1
  rw [h] at hpw
  intro hm
  have := (List.pairwise_cons.mp hpw).1 a hm
  omega

/-- **The vertex entered by a down step is left by exactly one up step**, after which it never
returns. -/
theorem exit_exists (hv : ValidWalk steps) {d : ℕ} (hd : d < steps.length) (h : tagAt steps d = 0) :
    ∃ p, d < p ∧ p < steps.length ∧ tagAt steps p = 1 ∧ vertexAt steps p = childAt steps d ∧
      (∀ j, d < j → j ≤ p → childAt steps d ∈ (stackState steps j).1) ∧
      childAt steps d ∉ (stackState steps (p + 1)).1 := by
  set c := childAt steps d with hc
  have hcn : (stackState steps d).2 = c := next_eq_childAt hv d (le_of_lt hd)
  have hin : c ∈ (stackState steps (d + 1)).1 := by
    rw [stackState_succ_down hd h, hcn]; simp
  have hc0 : c ≠ 0 := by simp [hc, childAt]
  have hout : c ∉ (stackState steps steps.length).1 := by rw [hv.returns]; simpa using hc0
  have hex : ∃ q, d < q ∧ q ≤ steps.length ∧ c ∉ (stackState steps q).1 :=
    ⟨steps.length, hd, le_refl _, hout⟩
  classical
  obtain ⟨q, ⟨hq1, hq2, hq3⟩, hmin'⟩ : ∃ q, (d < q ∧ q ≤ steps.length ∧
      c ∉ (stackState steps q).1) ∧ ∀ j < q, ¬ (d < j ∧ j ≤ steps.length ∧
      c ∉ (stackState steps j).1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hmin : ∀ j, d < j → j < q → c ∈ (stackState steps j).1 := by
    intro j hj1 hj2
    by_contra hn
    exact hmin' j hj2 ⟨hj1, by omega, hn⟩
  have hqd : d + 1 < q := by
    rcases Nat.lt_or_ge (d + 1) q with h' | h'
    · exact h'
    · exfalso; have : q = d + 1 := by omega
      rw [this] at hq3; exact hq3 hin
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hp : p < steps.length := by omega
  have hcp : c ∈ (stackState steps p).1 := hmin p (by omega) (by omega)
  have htag : tagAt steps p = 1 := by
    rcases tag_cases hv hp with h' | h' | h'
    · rw [stackState_succ_down hp h'] at hq3; exact absurd (List.mem_cons_of_mem _ hcp) hq3
    · exact h'
    · rw [stackState_succ_leg hp h'] at hq3; exact absurd hcp hq3
  refine ⟨p, by omega, hp, htag, ?_, fun j hj1 hj2 => hmin j hj1 (by omega), hq3⟩
  rw [stackState_succ_up hp htag] at hq3
  rw [vertexAt_eq steps hp]
  cases hs : (stackState steps p).1 with
  | nil => rw [hs] at hcp; simp at hcp
  | cons a l =>
    rw [hs] at hcp hq3
    simp only [List.tail_cons] at hq3
    rcases List.mem_cons.mp hcp with h' | h'
    · simp [h']
    · exact absurd h' hq3

/-- The up step of the vertex entered at a down step is its exit. -/
theorem upOf_eq_of_exit (hv : ValidWalk steps) {d : ℕ} (hd : d < steps.length)
    {p : ℕ} (hp : p < steps.length)
    (htag : tagAt steps p = 1) (hvert : vertexAt steps p = childAt steps d)
    (hstay : ∀ j, d < j → j ≤ p → childAt steps d ∈ (stackState steps j).1) :
    upOf steps (childAt steps d) = p := by
  unfold upOf
  apply findIdx_range_eq _ hp (by simp [htag, hvert])
  intro j hj
  simp only [decide_eq_false_iff_not, not_and]
  intro hvj htj
  have hjm : j < steps.length := by omega
  rcases Nat.lt_or_ge d j with hdj | hdj
  · have hmem := hstay (j + 1) (by omega) (by omega)
    rw [stackState_succ_up hjm htj] at hmem
    rw [vertexAt_eq steps hjm] at hvj
    cases hs : (stackState steps j).1 with
    | nil => rw [hs] at hvj; simp at hvj; exact absurd hvj.symm (by simp [childAt])
    | cons a l =>
      rw [hs] at hvj hmem
      simp only [List.headD_cons, List.tail_cons] at hvj hmem
      exact head_not_mem_tail hv (le_of_lt hjm) hs (hvj ▸ hmem)
  · have hlt : vertexAt steps j < (stackState steps d).2 :=
      lt_of_lt_of_le ((stackGood_stackState hv j (by omega)).2.2.2 _ (vertexAt_mem hv hjm))
        (next_mono hv hdj (le_of_lt hd))
    rw [next_eq_childAt hv d (le_of_lt hd)] at hlt
    omega

/-- The up step of the vertex entered at a down step. -/
theorem upOf_childAt (hv : ValidWalk steps) {d : ℕ} (hd : d < steps.length) (h : tagAt steps d = 0) :
    ∃ p, upOf steps (childAt steps d) = p ∧ d < p ∧ p < steps.length ∧ tagAt steps p = 1 ∧
      vertexAt steps p = childAt steps d := by
  obtain ⟨p, hdp, hp, htag, hvert, hstay, -⟩ := exit_exists hv hd h
  exact ⟨p, upOf_eq_of_exit hv hd hp htag hvert hstay, hdp, hp, htag, hvert⟩

/-- The down step into the vertex it enters. -/
theorem downInto_childAt {d : ℕ} (hd : d < steps.length)
    (h : tagAt steps d = 0) : downInto steps (childAt steps d) = d := by
  unfold downInto
  apply findIdx_range_eq _ hd (by simp [h])
  intro j hj
  simp only [decide_eq_false_iff_not, not_and]
  intro htj hc
  have h1 : childAt steps j < childAt steps d := by
    unfold childAt
    have := filter_range_length_lt (fun i => tagAt steps i = 0) hj htj
    omega
  omega

/-- Every vertex on the stack other than the root was entered by a down step. -/
theorem down_of_mem (hv : ValidWalk steps) : ∀ k ≤ steps.length, ∀ x ∈ (stackState steps k).1,
    x ≠ 0 → ∃ d < k, tagAt steps d = 0 ∧ childAt steps d = x := by
  intro k
  induction k with
  | zero => intro _ x hx hx0; simp [stackState_zero] at hx; exact absurd hx hx0
  | succ k ih =>
    intro hk x hx hx0
    have hk' : k < steps.length := by omega
    rcases tag_cases hv hk' with h | h | h
    · rw [stackState_succ_down hk' h] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨k, by omega, h, (next_eq_childAt hv k (le_of_lt hk')).symm⟩
      · obtain ⟨d, hd, h1, h2⟩ := ih (by omega) x hx hx0; exact ⟨d, by omega, h1, h2⟩
    · rw [stackState_succ_up hk' h] at hx
      obtain ⟨d, hd, h1, h2⟩ := ih (by omega) x (List.mem_of_mem_tail hx) hx0
      exact ⟨d, by omega, h1, h2⟩
    · rw [stackState_succ_leg hk' h] at hx
      obtain ⟨d, hd, h1, h2⟩ := ih (by omega) x hx hx0; exact ⟨d, by omega, h1, h2⟩

/-- The vertex of an up step is not the root. -/
theorem vertexAt_up_ne_zero (hv : ValidWalk steps) {p : ℕ} (hp : p < steps.length)
    (h : tagAt steps p = 1) : vertexAt steps p ≠ 0 := by
  have h2 := hv.up_ok p hp h
  obtain ⟨-, hlast, hpw, -⟩ := stackGood_stackState hv p (le_of_lt hp)
  rw [vertexAt_eq steps hp]
  match hs : (stackState steps p).1, h2 with
  | a :: b :: l, _ =>
    rw [hs] at hlast hpw
    simp only [List.headD_cons]
    have hb : b ∈ b :: l := List.mem_cons_self
    have hlm : (0 : ℕ) ∈ b :: l :=
      List.mem_of_getLast? (by rwa [List.getLast?_cons_cons] at hlast)
    have := (List.pairwise_cons.mp hpw).1 0 (by simp_all)
    omega

/-- **The up step of a vertex is unique**: it is `upOf`, and the vertex was entered by
`downInto`. -/
theorem upOf_eq_of_up (hv : ValidWalk steps) {p : ℕ} (hp : p < steps.length)
    (h : tagAt steps p = 1) :
    upOf steps (vertexAt steps p) = p ∧ tagAt steps (downInto steps (vertexAt steps p)) = 0 ∧
      downInto steps (vertexAt steps p) < p ∧
      childAt steps (downInto steps (vertexAt steps p)) = vertexAt steps p := by
  obtain ⟨d, hdp, hd0, hdc⟩ := down_of_mem hv p (le_of_lt hp) _ (vertexAt_mem hv hp)
    (vertexAt_up_ne_zero hv hp h)
  have hdm : d < steps.length := by omega
  obtain ⟨p', hdp', hp', htag', hvert', hstay, hgone⟩ := exit_exists hv hdm hd0
  have hpp : p = p' := by
    rcases lt_trichotomy p p' with hlt | heq | hgt
    · exfalso
      have hmem := hstay (p + 1) (by omega) (by omega)
      rw [stackState_succ_up hp h, hdc] at hmem
      have hvp := vertexAt_eq steps hp
      cases hs : (stackState steps p).1 with
      | nil => simp [hs] at hmem
      | cons a l =>
        rw [hs] at hmem hvp
        simp only [List.headD_cons, List.tail_cons] at hmem hvp
        exact head_not_mem_tail hv (le_of_lt hp) hs (hvp ▸ hmem)
    · exact heq
    · exfalso
      have hcn : childAt steps d < (stackState steps (p' + 1)).2 := by
        have := vertexAt_lt_next hv (show p' < p' + 1 by omega) (by omega)
        rw [hvert'] at this; exact this
      have := not_mem_stack_of_le hv hgone hcn p (by omega) (le_of_lt hp)
      exact this (hdc ▸ vertexAt_mem hv hp)
  subst hpp
  have hdi := downInto_childAt hdm hd0
  have hup := upOf_eq_of_exit hv hdm hp' htag' hvert' hstay
  rw [← hdc, hdi, hup]
  exact ⟨rfl, hd0, hdp, rfl⟩

/-- **The leg of every index below the number of legs exists.** -/
theorem exists_leg {u i : ℕ} (hi : i < legCount steps u) :
    ∃ k < steps.length, vertexAt steps k = u ∧ isLegAt steps k = true ∧ legIndex steps k = i := by
  classical
  let cnt : ℕ → ℕ := fun j =>
    ((List.range j).filter fun x => vertexAt steps x = u ∧ isLegAt steps x = true).length
  have hex : ∃ j, i < cnt j := ⟨steps.length, hi⟩
  obtain ⟨q, hq, hmin⟩ : ∃ q, i < cnt q ∧ ∀ j < q, ¬ i < cnt j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp [cnt] at hq
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk := hmin k (by omega)
  have hstep := filter_range_succ_length
    (fun x => vertexAt steps x = u ∧ isLegAt steps x = true) k
  change cnt (k + 1) = cnt k + _ at hstep
  by_cases hP : vertexAt steps k = u ∧ isLegAt steps k = true
  · simp only [hP, and_self, ↓reduceIte] at hstep
    have hkm : k < steps.length := by
      by_contra hn
      have := filter_range_length_mono
        (fun x => vertexAt steps x = u ∧ isLegAt steps x = true) (show steps.length ≤ k by omega)
      change legCount steps u ≤ cnt k at this
      omega
    refine ⟨k, hkm, hP.1, hP.2, ?_⟩
    unfold legIndex
    rw [hP.1]
    change cnt k = i
    omega
  · simp only [hP, ↓reduceIte] at hstep
    omega

/-- The position of the leg of index `i` of `u`. -/
theorem legPos_spec {u i : ℕ} (hi : i < legCount steps u) :
    legPos steps u i < steps.length ∧ vertexAt steps (legPos steps u i) = u ∧
      isLegAt steps (legPos steps u i) = true ∧ legIndex steps (legPos steps u i) = i := by
  obtain ⟨k, hk, hu, hl, hidx⟩ := exists_leg (steps := steps) hi
  have := legPos_legIndex hk hl
  rw [hu, hidx] at this
  rw [this]
  exact ⟨hk, hu, hl, hidx⟩

/-- The leg index of a leg is below the number of legs of its vertex. -/
theorem legIndex_lt_legCount {k : ℕ} (hk : k < steps.length) (hl : isLegAt steps k = true) :
    legIndex steps k < legCount steps (vertexAt steps k) :=
  filter_range_length_lt (fun x => vertexAt steps x = vertexAt steps k ∧ isLegAt steps x = true)
    hk ⟨rfl, hl⟩

/-- Counting `i < m` satisfying `P` splits according to `Q`. -/
theorem filter_range_split (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (m : ℕ) :
    ((List.range m).filter fun i => P i).length =
      ((List.range m).filter fun i => P i ∧ Q i).length +
        ((List.range m).filter fun i => P i ∧ ¬ Q i).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [filter_range_succ_length, filter_range_succ_length (fun i => P i ∧ Q i),
      filter_range_succ_length (fun i => P i ∧ ¬ Q i), ih]
    by_cases hP : P m <;> by_cases hQ : Q m <;> simp [hP, hQ] <;> omega

/-- The vertex of a position is the root or was entered by a down step. -/
theorem down_of_vertexAt (hv : ValidWalk steps) {k : ℕ} (hk : k < steps.length)
    (h0 : vertexAt steps k ≠ 0) : ∃ d < k, tagAt steps d = 0 ∧ childAt steps d = vertexAt steps k :=
  down_of_mem hv k (le_of_lt hk) _ (vertexAt_mem hv hk) h0

/-- **The number of up steps at a vertex**: one at a vertex other than the root, none at the
root. -/
theorem ups_count (hv : ValidWalk steps) {u : ℕ} (hu : u = 0 ∨ ∃ k < steps.length, vertexAt steps k = u) :
    ((List.range steps.length).filter fun j => vertexAt steps j = u ∧ tagAt steps j = 1).length =
      if u = 0 then 0 else 1 := by
  split_ifs with h0
  · subst h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj
    simp only [List.mem_range] at hj
    simp only [decide_eq_true_eq, not_and]
    intro hvj htj
    exact vertexAt_up_ne_zero hv hj htj hvj
  · rcases hu with hu | ⟨k, hk, hvk⟩
    · exact absurd hu h0
    · obtain ⟨d, hdk, hd0, hdc⟩ := down_of_vertexAt hv hk (by rw [hvk]; exact h0)
      have hdm : d < steps.length := by omega
      obtain ⟨p, hup, -, hp, htag, hvert⟩ := upOf_childAt hv hdm hd0
      rw [hdc, hvk] at hup hvert
      have hall : ∀ j ∈ (List.range steps.length).filter
          (fun j => vertexAt steps j = u ∧ tagAt steps j = 1), j = p := by
        intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have := (upOf_eq_of_up hv hj.1 hj.2.2).1
        rw [hj.2.1, hup] at this
        exact this.symm
      have hmem : p ∈ (List.range steps.length).filter
          (fun j => vertexAt steps j = u ∧ tagAt steps j = 1) := by
        simp [hp, hvert, htag]
      have hnd : ((List.range steps.length).filter
          (fun j => vertexAt steps j = u ∧ tagAt steps j = 1)).Nodup :=
        (List.nodup_range).filter _
      obtain ⟨l, hl⟩ : ∃ l, (List.range steps.length).filter
          (fun j => vertexAt steps j = u ∧ tagAt steps j = 1) = l := ⟨_, rfl⟩
      rw [hl] at hall hmem hnd ⊢
      match l, hall, hmem, hnd with
      | [a], _, _, _ => rfl
      | [], _, hm, _ => simp at hm
      | a :: b :: l, ha, _, hn =>
        have h1 := ha a (by simp)
        have h2 := ha b (by simp)
        simp [h1, h2] at hn

/-- **The degree of a vertex**: its legs, and its parent leg unless it is the root. -/
theorem degreeAt_eq (hv : ValidWalk steps) {u : ℕ}
    (hu : u = 0 ∨ ∃ k < steps.length, vertexAt steps k = u) :
    degreeAt steps u = legCount steps u + if u = 0 then 0 else 1 := by
  unfold degreeAt legCount
  rw [filter_range_split (fun j => vertexAt steps j = u) (fun j => isLegAt steps j = true),
    ← ups_count hv hu]
  congr 1
  congr 1
  apply List.filter_congr
  intro j _
  simp [isLegAt]

end SymPlGH.Evaluation.Ordinary.TypedRecord
