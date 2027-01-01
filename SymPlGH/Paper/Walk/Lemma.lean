module

public import SymPlGH.Paper.Walk.Moves

/-!
# Lemma 51.1, the walk on the plane map

The walk of a plane connected gadget with two distinct left terminals `x₁`, `x₂` and chosen
corners on the outer face (`walk G n`, the state after `n` moves), all parts of Lemma 51.1:

* (a) `StepConditions`, `EndConditions`: each step can be made, and the conditions at the end;
* (b) `StageMoves`: each of the six insertions of a step is one of the three moves at the
  moment at which it is made, and the map is connected and plane after each; after the step
  the corner of `r'` after its second edge lies on the face of the corner at which the walk
  stands;
* (c) the walk ends after at most `3|E|` moves, with distinct entering darts, at the corner
  of `d₂` exactly when the zigzag through `d₀` passes `d₂`, and at the corner of `d₀`
  otherwise;
* (d) `OneFace`: one face of the threaded gadget carries `x₁, r₀, r_k, x₂` or
  `x₁, r₀, x₂, r_k`;
* (e) `StepAtPair`, `NewColumnVertices`: a step at a new column vertex is made at one of its
  pairs, and the new column vertex of such a step is never split again; a new column vertex
  is split at most once at each of its two pairs (`walk_split_once`); a step at a pair
  replaces it by edges of the same kinds to `r_s`, `r_{s-1}`, a pair from then on
  (`walk_pair_replaced`); at the new column vertex of such a step the four edges form two
  pairs of an edge and a conjugate edge in two ways (`walk_frozen_pairings`); every new
  column vertex has four edges, and the pairs of each step are linked by chains.

`walk_lemma` states all parts together.

In the dart model the new column vertex `c*` of a step is recorded by `Cst`: the darts `t`
(the edge to `a_{n-1}`), `A` (to `r_{n-1}`), `A'` (to `r_n`) and `f` (to `a_n`) at `c*`, its
dotted dart `j`, the darts `B` (to `r_{n-1}`) and `B'` (to `r_n`) at the split vertex `c`, and
`fz`, whether `c` was itself a new column vertex.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (zOf tauP finalTie)
open SymPlGH.Hardness.Sorted.ThreadFace (phi Cyc4)

/-! ### The parts of the lemma -/

section Parts

variable {D₀ : Type} [DecidableEq D₀]

/-- **Lemma 51.1(a), a step.** When a step is to be made at the corner `(f, t)` of the column
vertex `c`, arriving from the row `a` by the dart `t = α e`: the dart `e` after the entering
dart `d` is the next dart of the rotation and solid (no dotted line in the corner of `a`
after the entering edge); `f` is directly before `t` (no dotted line in the corner of `c`);
and, if the step is not the first, the last dart `b₋` of the last row `r` of the thread is at
a vertex other than `a`, `r` has exactly two darts, both solid, and its corner after `b₋` lies
on the face of the corner after `d`. -/
def StepConditions (s : State D₀) : Prop :=
  s.e = s.T.left s.d ∧ s.isK (s.T.left s.d) = true ∧
    s.T.left s.f = s.t ∧ s.f ≠ s.t ∧ s.isK s.f = true ∧ s.isK s.t = true ∧
    StageHyp s.T s.d s.bm ∧ s.t = tOf s.T s.d ∧ s.f = fOf s.T s.d ∧
    (s.bm = none ↔ s.steps = 0) ∧
    ∀ b0, s.bm = some b0 → ¬ s.T.left.SameCycle b0 s.d ∧ s.T.left (s.T.left b0) = b0 ∧
      s.T.left b0 ≠ b0 ∧ s.isK b0 = true ∧ s.isK (s.T.left b0) = true ∧
      (phi s.T).SameCycle (s.T.left s.d) (s.T.left b0)

/-- **Lemma 51.1(a), the end.** When the walk ends, the last row of the thread has the same
three properties with respect to the current row; and the only dotted line that can lie in
the corner of the current row after the entering edge is the one to `r₀` (the dart `w₂₁` of
the inserted equality from `x₁` to `r₀`), which lies there exactly when the walk ends at
`x₁` and no column vertex was passed before the first step. -/
def EndConditions (s : State D₀) : Prop :=
  (∃ b0, s.bm = some b0 ∧ ¬ s.T.left.SameCycle b0 s.d ∧ s.T.left (s.T.left b0) = b0 ∧
      s.T.left b0 ≠ b0 ∧ s.isK b0 = true ∧ s.isK (s.T.left b0) = true ∧
      (phi s.T).SameCycle (s.T.left s.d) (s.T.left b0)) ∧
    (s.isK (s.T.left s.d) = true ∨
      ∃ w r, s.w21 = some w ∧ s.r0 = some r ∧ s.T.left s.d = w ∧ s.isK w = false ∧
        s.isK (s.T.left w) = true ∧ s.T.left.SameCycle (s.T.right w) r) ∧
    (s.isK (s.T.left s.d) = false ↔ s.d = s.d0 ∧ s.prePass = false)

/-- **Lemma 51.1(d).** The last inserted equality, from `r_k` (after `b₋`) to the current row
(after `d`), keeps the map plane, and one face of the threaded gadget carries the corners of
`x₁` (after `w₂₁`), `r₀` (the dart `b₁`), `r_k` (the new dotted dart) and `x₂` (after `d₂`)
in the cyclic order `x₁, r₀, r_k, x₂` if the walk ends at `x₂`, and `x₁, r₀, x₂, r_k` if it
ends at `x₁`. -/
def OneFace (s : State D₀) : Prop :=
  ∃ b0 b1 w21, s.bm = some b0 ∧ s.r0 = some b1 ∧ s.w21 = some w21 ∧
    (finalTie s.T b0 s.d).planarEulerMeasure = 0 ∧
    (finalTie s.T b0 s.d).left.SameCycle (.inl w21) (.inl s.d0) ∧
    (finalTie s.T b0 s.d).left.SameCycle (.inr (0, true)) (.inl b0) ∧
    (finalTie s.T b0 s.d).left.SameCycle (.inl (s.T.left s.d2)) (.inl s.d2) ∧
    (s.d = s.d2 → s.T.left s.d = s.T.left s.d2 ∧
      Cyc4 (phi (finalTie s.T b0 s.d)) ![.inl w21, .inl b1, .inr (0, true), .inl (s.T.left s.d)]) ∧
    (s.d = s.d0 →
      Cyc4 (phi (finalTie s.T b0 s.d)) ![.inl w21, .inl b1, .inl (s.T.left s.d2), .inr (0, true)])

/-- **Lemma 51.1(e), the step at a new column vertex.** A step made at a new column vertex
`c*` is made at the corner between the two edges of one of its pairs, `(t, A)` (to
`a_{n-1}`, `r_{n-1}`) or `(A', f)` (to `r_n`, `a_n`), and `c*` was made at a column vertex of
the gadget: the new column vertex of a step made at a pair is never split again. -/
def StepAtPair (s : State D₀) : Prop :=
  ∀ c ∈ s.cst, s.T.left.SameCycle s.t c.j →
    c.fz = false ∧ ((s.f = c.t ∧ s.t = c.A) ∨ (s.f = c.A' ∧ s.t = c.f))

/-- **Lemma 51.1(e), the new column vertices.**

* each pair of a new column vertex consists of an edge and a conjugate edge;
* a new column vertex is split at most once at each of its two pairs: two steps made at
  the same pair are the same step;
* a step at the pair `P` of a new column vertex `v` (its `f`, `t` are the darts of `P`, so the
  rows of `P` are `a_s` and `a_{s-1}`) replaces, at `v`, the two edges of `P` by the edges
  `B'`, `B` of the same kinds, to `r_s` (the row of `A'`) and `r_{s-1}` (the row of `A`), which
  form a pair of `v` from then on;
* at the new column vertex `c*_s` of such a step the four edges form two pairs of an edge and
  a conjugate edge in two ways: `{a_{s-1}, r_{s-1}}, {a_s, r_s}` (the darts `t, A` and `A', f`)
  and `{a_{s-1}, a_s}, {r_{s-1}, r_s}` (the darts `f, t` and `A, A'`);
* every new column vertex has four edges, in two pairs of an edge and a conjugate edge;
* for every step there is a chain of at most three new column vertices from the pair
  `(t, A)` to the pair `(A', f)`, consecutive ones sharing the rows of a pair, and each shared
  pair going to the rows `r_{s-1}`, `r_s` of the edges `A`, `A'` of a step made at a pair. -/
def NewColumnVertices (s : State D₀) : Prop :=
  (∀ c ∈ s.cst, s.sg c.A ≠ s.sg c.t ∧ s.sg c.A' ≠ s.sg c.f) ∧
  (∀ c ∈ s.cst, ∀ c₁ ∈ s.cst, ∀ c₂ ∈ s.cst, c₁.fz = true → c₂.fz = true →
    ((c₁.f = c.t ∧ c₁.t = c.A) → (c₂.f = c.t ∧ c₂.t = c.A) → c₁ = c₂) ∧
    ((c₁.f = c.A' ∧ c₁.t = c.f) → (c₂.f = c.A' ∧ c₂.t = c.f) → c₁ = c₂)) ∧
  (∀ c ∈ s.cst, ∀ c' ∈ s.cst, c'.fz = true →
    ((c'.f = c.t ∧ c'.t = c.A) ∨ (c'.f = c.A' ∧ c'.t = c.f)) →
      s.sg c'.B' = s.sg c'.f ∧ s.sg c'.B = s.sg c'.t ∧
      s.T.left.SameCycle (s.T.right c'.B') (s.T.right c'.A') ∧
      s.T.left.SameCycle (s.T.right c'.B) (s.T.right c'.A) ∧
      ∃ y, Link s c.j (c'.B', c'.B) y) ∧
  (∀ c ∈ s.cst, c.fz = true →
    Link s c.j (c.t, c.A) (c.A', c.f) ∧ Link s c.j (c.f, c.t) (c.A, c.A')) ∧
  (∀ c ∈ s.cst, ∃ x y, Link s c.j x y) ∧
  (∀ c ∈ s.cst,
    ∃ links : List (s.D × (s.D × s.D) × (s.D × s.D)), links.length ≤ 3 ∧
      (∀ L ∈ links, Link s L.1 L.2.1 L.2.2) ∧
      (∃ V y, links.head? = some (V, (c.t, c.A), y)) ∧
      (∃ V x, links.getLast? = some (V, x, (c.A', c.f))) ∧
      links.IsChain (fun L L' => SameRows s L.2.2 L'.2.1 ∧
        ∃ c' ∈ s.cst, c'.fz = true ∧ SameRows s L.2.2 (c'.A, c'.A')))

end Parts

/-! ### The new column vertices in one state -/

section OneState

variable {D₀ : Type} [DecidableEq D₀] {s : State D₀} {vc : s.D → ℕ} {R : List s.D}

theorem EInv.eq_of_vc (E : EInv s vc R) {c₁ c₂ : Cst s.D} (h₁ : c₁ ∈ s.cst) (h₂ : c₂ ∈ s.cst)
    (h : vc c₁.j = vc c₂.j) : c₁ = c₂ := by
  by_contra hne
  have : Std.Symm (fun c c' : Cst s.D => vc c.j ≠ vc c'.j) := ⟨fun _ _ h => Ne.symm h⟩
  exact E.dist.forall h₁ h₂ hne h

/-- The darts of a new column vertex of a step made at a pair. -/
theorem EInv.frozen (E : EInv s vc R) {c : Cst s.D} (hc : c ∈ s.cst) (hz : c.fz = true) :
    ∃ u12 u34, ECur s vc R c (c.t, c.A) (c.A', c.f) u12 u34 ∧ u12 = false ∧ u34 = false := by
  obtain ⟨p, q, u12, u34, C⟩ := E.cur c hc
  obtain ⟨h1, h2⟩ := C.F hz
  obtain ⟨-, hp⟩ := C.P0 h1
  obtain ⟨-, hq⟩ := C.Q0 h2
  subst hp hq
  exact ⟨u12, u34, C, h1, h2⟩

theorem EInv.vc_t (E : EInv s vc R) {c : Cst s.D} (hc : c ∈ s.cst) (hz : c.fz = true) :
    vc c.t = vc c.j ∧ vc c.f = vc c.j := by
  obtain ⟨_, _, C, -, -⟩ := E.frozen hc hz
  exact ⟨((C.K c.t).mpr (.inl rfl)).2, ((C.K c.f).mpr (.inr (.inr (.inr rfl)))).2⟩

/-- Two steps made at a pair with the same dart `t`, or the same dart `f`, are the same. -/
theorem EInv.eq_of_t (E : EInv s vc R) {c₁ c₂ : Cst s.D} (h₁ : c₁ ∈ s.cst) (h₂ : c₂ ∈ s.cst)
    (hz₁ : c₁.fz = true) (hz₂ : c₂.fz = true) (h : c₁.t = c₂.t ∨ c₁.f = c₂.f) : c₁ = c₂ := by
  refine E.eq_of_vc h₁ h₂ ?_
  rcases h with h | h
  · rw [← (E.vc_t h₁ hz₁).1, ← (E.vc_t h₂ hz₂).1, h]
  · rw [← (E.vc_t h₁ hz₁).2, ← (E.vc_t h₂ hz₂).2, h]

/-- **A step at a pair replaces it.** -/
theorem EInv.replaced (E : EInv s vc R) {c c' : Cst s.D} (hc : c ∈ s.cst) (hc' : c' ∈ s.cst)
    (hz' : c'.fz = true) (hP : (c'.f = c.t ∧ c'.t = c.A) ∨ (c'.f = c.A' ∧ c'.t = c.f)) :
    ∃ p q u12 u34, ECur s vc R c p q u12 u34 ∧
      ((c'.f = c.t ∧ c'.t = c.A) → p = (c'.B', c'.B)) ∧
      ((c'.f = c.A' ∧ c'.t = c.f) → q = (c'.B', c'.B)) := by
  obtain ⟨p, q, u12, u34, C⟩ := E.cur c hc
  -- `c` is not `c'`
  have hne : c ≠ c' := by
    rintro rfl
    obtain ⟨_, _, C', -, -⟩ := E.frozen hc hz'
    have hnd := C'.nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨-, -, n14⟩, -, -, -⟩ := hnd
    rcases hP with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact n14 h1.symm
    · exact n14 h2
  refine ⟨p, q, u12, u34, C, fun h => ?_, fun h => ?_⟩
  · cases hu : u12
    · obtain ⟨-, hp⟩ := C.P0 hu
      subst hp
      have hv : vc c.t = vc c.j := ((C.K c.t).mpr (.inl rfl)).2
      exact absurd (E.eq_of_vc hc hc' (by rw [← hv, ← h.1, (E.vc_t hc' hz').2])) hne
    · obtain ⟨-, -, c₁, hc₁, hz₁, hf₁, ht₁, hp⟩ := C.P1 hu
      have := E.eq_of_t hc₁ hc' hz₁ hz' (.inl (ht₁.trans h.2.symm))
      subst this
      exact hp
  · cases hu : u34
    · obtain ⟨-, hq⟩ := C.Q0 hu
      subst hq
      have hv : vc c.f = vc c.j := ((C.K c.f).mpr (.inr (.inr (.inr rfl)))).2
      exact absurd (E.eq_of_vc hc hc' (by rw [← hv, ← h.2, (E.vc_t hc' hz').1])) hne
    · obtain ⟨-, -, c₁, hc₁, hz₁, hf₁, ht₁, hq⟩ := C.Q1 hu
      have := E.eq_of_t hc₁ hc' hz₁ hz' (.inl (ht₁.trans h.2.symm))
      subst this
      exact hq

end OneState

/-! ### Along the walk -/

variable (G : Gadget)

/-- **The map stays connected along the walk.** -/
theorem walk_conn (n : ℕ) : ThreadConn.Conn (walk G n).T := by
  induction n with
  | zero => exact G.conn
  | succ n ih =>
    rw [walk_succ]
    by_cases hE : (walk G n).Ended
    · rw [show (walk G n).move = walk G n by simp [State.move, hE]]
      exact ih
    by_cases hp : (walk G n).IsPass
    · rw [show (walk G n).move = (walk G n).pass by simp [State.move, hE, hp]]
      exact ih
    · rw [show (walk G n).move = (walk G n).step by simp [State.move, hE, hp]]
      exact ThreadConn.stage_connected (walk_step_possible G rfl hE hp).2.2.2.2.2.2.1 ih

/-- **Lemma 51.1(b) along the walk.** -/
theorem walk_step_moves {n : ℕ} {s : State G.D} (hs : walk G n = s) (hE : ¬ s.Ended)
    (hp : ¬ s.IsPass) : StageMoves s.T s.d s.bm := by
  subst hs
  exact stage_moves (walk_step_possible G rfl hE hp).2.2.2.2.2.2.1 (walk_conn G n)

/-- **A new column vertex is split at most once at each of its two pairs.** -/
theorem walk_split_once {n : ℕ} {s : State G.D} (hs : walk G n = s) {c c₁ c₂ : Cst s.D}
    (hc₁ : c₁ ∈ s.cst) (hc₂ : c₂ ∈ s.cst) (hz₁ : c₁.fz = true) (hz₂ : c₂.fz = true) :
    ((c₁.f = c.t ∧ c₁.t = c.A) → (c₂.f = c.t ∧ c₂.t = c.A) → c₁ = c₂) ∧
    ((c₁.f = c.A' ∧ c₁.t = c.f) → (c₂.f = c.A' ∧ c₂.t = c.f) → c₁ = c₂) := by
  subst hs
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := walk_invE G n
  exact ⟨fun h₁ h₂ => E.eq_of_t hc₁ hc₂ hz₁ hz₂ (.inl (h₁.2.trans h₂.2.symm)),
    fun h₁ h₂ => E.eq_of_t hc₁ hc₂ hz₁ hz₂ (.inl (h₁.2.trans h₂.2.symm))⟩

/-- **A step at a pair replaces it** by the edges `B'`, `B` of the same kinds, to the rows of
`A'` and `A` (`r_s` and `r_{s-1}`), which form a pair of the vertex from then on. -/
theorem walk_pair_replaced {n : ℕ} {s : State G.D} (hs : walk G n = s) {c c' : Cst s.D}
    (hc : c ∈ s.cst) (hc' : c' ∈ s.cst) (hz' : c'.fz = true)
    (hP : (c'.f = c.t ∧ c'.t = c.A) ∨ (c'.f = c.A' ∧ c'.t = c.f)) :
    s.sg c'.B' = s.sg c'.f ∧ s.sg c'.B = s.sg c'.t ∧
      s.T.left.SameCycle (s.T.right c'.B') (s.T.right c'.A') ∧
      s.T.left.SameCycle (s.T.right c'.B) (s.T.right c'.A) ∧
      ∃ y, Link s c.j (c'.B', c'.B) y := by
  subst hs
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := walk_invE G n
  generalize walk G n = s at *
  have hvc := I.W.parts.hvc
  have F := E.fix c' hc'
  obtain ⟨p, q, u12, u34, C, hpP, hqP⟩ := E.replaced hc hc' hz' hP
  refine ⟨F.sgB', F.sgB, (hvc _ _).mpr F.row_a'.symm, (hvc _ _).mpr F.rowA.symm, ?_⟩
  have L := link_of_cur hvc C
  rcases hP with h | h
  · rw [← hpP h]; exact ⟨q, L⟩
  · rw [← hqP h]; exact ⟨p, link_swap L⟩

/-- **The two pairings at the new column vertex of a step made at a pair**:
`{a_{s-1}, r_{s-1}}, {a_s, r_s}` and `{a_{s-1}, a_s}, {r_{s-1}, r_s}`. -/
theorem walk_frozen_pairings {n : ℕ} {s : State G.D} (hs : walk G n = s) {c : Cst s.D}
    (hc : c ∈ s.cst) (hz : c.fz = true) :
    Link s c.j (c.t, c.A) (c.A', c.f) ∧ Link s c.j (c.f, c.t) (c.A, c.A') := by
  subst hs
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := walk_invE G n
  generalize walk G n = s at *
  have hvc := I.W.parts.hvc
  obtain ⟨u12, u34, C, -, -⟩ := E.frozen hc hz
  exact ⟨link_of_cur hvc C, link_frozen hvc (E.fix c hc) hz C⟩

theorem walk_newColumnVertices (n : ℕ) : NewColumnVertices (walk G n) := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, E⟩ := walk_invE G n
  refine ⟨fun c hc => ?_, fun c _ c₁ hc₁ c₂ hc₂ hz₁ hz₂ => walk_split_once G rfl hc₁ hc₂ hz₁ hz₂,
    fun c hc c' hc' hz' hP => walk_pair_replaced G rfl hc hc' hz' hP,
    fun c hc hz => walk_frozen_pairings G rfl hc hz, fun c hc => walk_four_edges G rfl hc,
    fun c hc => walk_chains G rfl hc⟩
  have F := E.fix c hc
  refine ⟨?_, ?_⟩
  · rw [F.sgA]; cases (walk G n).sg c.t <;> decide
  · rw [F.sgA']; cases (walk G n).sg c.f <;> decide

/-- **Lemma 51.1, the walk on the plane map.** Let `G` be a plane connected gadget with two
distinct left terminals `x₁`, `x₂` and chosen corners on the outer face, and consider its walk.

* (a) Each step can be made, and at the end the last row of the thread and the current row
  satisfy the conditions of a step, with the only possible dotted line after the entering
  dart the one to `r₀`, there exactly when the walk ends at `x₁` and no column vertex was
  passed before the first step.
* (b) Under (a), each of the six insertions of a step, in order, is one of the three moves
  at the moment at which it is made, and after each of them the map is connected and
  plane; after the step the corner of `r'` after its second edge lies on the face of the
  corner at which the walk then stands.
* (c) The walk ends after at most `3|E|` moves; the entering darts of its moves are distinct;
  it ends at the chosen corner of `x₂` if the zigzag that starts at the chosen corner of `x₁`
  passes the chosen corner of `x₂`, and at the chosen corner of `x₁` otherwise.
* (d) One face of the threaded gadget carries `x₁, r₀, r_k, x₂` in this cyclic order if the
  walk ends at `x₂`, and `x₁, r₀, x₂, r_k` if it ends at `x₁`.
* (e) A step at a new column vertex is made only at one of its pairs, and its new column
  vertex is never split again; the new column vertices satisfy `NewColumnVertices`. -/
theorem walk_lemma :
    (∀ n, ¬ (walk G n).Ended → ¬ (walk G n).IsPass → StepConditions (walk G n)) ∧
    (∀ n, (walk G n).Ended → EndConditions (walk G n)) ∧
    (∀ n, ¬ (walk G n).Ended → ¬ (walk G n).IsPass →
      StageMoves (walk G n).T (walk G n).d (walk G n).bm ∧ walk G (n + 1) = (walk G n).step ∧
      (phi (walk G n).step.T).SameCycle ((walk G n).step.T.left (walk G n).step.d)
        ((walk G n).step.T.left (nd 5 true))) ∧
    (∃ N ≤ 3 * numEdges G, (walk G N).Ended ∧ (∀ k < N, ¬ (walk G k).Ended) ∧
      (walk G N).past.Nodup ∧ (walk G N).past.length = N ∧
      ((walk G N).d = (walk G N).d2 ↔ (tauP G.T).SameCycle G.d0 G.d2) ∧
      ((walk G N).d = (walk G N).d0 ↔ ¬ (tauP G.T).SameCycle G.d0 G.d2)) ∧
    (∀ n, (walk G n).Ended → OneFace (walk G n)) ∧
    (∀ n, (¬ (walk G n).Ended → ¬ (walk G n).IsPass → StepAtPair (walk G n)) ∧
      NewColumnVertices (walk G n)) := by
  refine ⟨fun n hE hp => walk_step_possible G rfl hE hp, fun n hE => walk_end G rfl hE,
    fun n hE hp => ?_, walk_terminates G, fun n hE => walk_one_face G rfl hE,
    fun n => ⟨fun hE hp c hc hct => walk_step_at_pair G rfl hE hp hc hct,
      walk_newColumnVertices G n⟩⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ := walk_step_plane G rfl hE hp
  exact ⟨walk_step_moves G rfl hE hp, h1, h2⟩

end SymPlGH.Paper.Walk
