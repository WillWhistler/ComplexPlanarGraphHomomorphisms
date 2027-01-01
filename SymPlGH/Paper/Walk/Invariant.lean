module

public import SymPlGH.Paper.Walk.Defs

/-!
# The walk on the plane map: the invariant of the walk

`RunInv` is the invariant that the walk keeps from move to move. It
consists of the invariant `ThreadRun.WInv` of the threaded run (the map is
plane; the future entering darts `R` up to the first of `d₀`, `d₂` are
joined by the transitions of the zigzag; the last row of the thread lies on
the face of the corner at which the walk stands; the column vertices with
their parts; the history of the networks), together with:

* the future ends at `d₀` or `d₂`, and passes neither before; before the
  first step, the future contains a transition that is not a pass;
* the entering darts of the moves made so far are distinct, and none of
  them is a future entering dart other than `d₀` at the end; `d₂` is not
  among them;
* the last row of the thread has exactly two darts, both solid, and is
  not the current row;
* a dotted dart follows a dart of a row only if that dart was the entering
  dart of a step, or a dart of the list `aD` (the darts `a` of the steps,
  directly followed by the inserted equality to the row of the step);
* `d₀` was the entering dart of a step exactly when the first move was a
  step; after the first step, the dotted dart of the inserted equality of
  the first step at `x₁` joins `x₁` to `r₀`, and follows `d₀` if the first
  step was made at `d₀`.

`RunInv.pass` and `RunInv.step` show that a pass and a step keep it, and
that the weight of the future (`ThreadWalk.weight`) drops.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (pairs zOf weight expandAll ins newRow newO)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf)

variable {D₀ : Type} [DecidableEq D₀]

/-- **The invariant of the walk.** -/
structure RunInv (s : State D₀) (base r0i rEnd nx : ℕ) (vc rowIdx : s.D → ℕ)
    (VL : List (s.D × Thread.Part Unit ℕ)) (R : List s.D) (Hist : ℕ → List (Thread.Part Unit ℕ))
    (fs ts : ℕ → Thread.Edge) (aD : List s.D) : Prop where
  W : ThreadRun.WInv base r0i rEnd s.T s.row s.o vc nx s.isK s.sg rowIdx VL s.bm s.d R s.steps
    Hist fs ts
  lastIn : (s.d :: R).getLast (List.cons_ne_nil _ _) = s.d0 ∨
    (s.d :: R).getLast (List.cons_ne_nil _ _) = s.d2
  notEnd : ∀ u ∈ R.dropLast, u ≠ s.d0 ∧ u ≠ s.d2
  hs : s.steps = 0 → ∃ p ∈ pairs (s.d :: R), s.T.right p.2 ≠ zOf s.T p.1
  curNot : 1 ≤ s.steps → R ≠ [] → s.d ≠ s.d0 ∧ s.d ≠ s.d2
  pre0 : s.steps = 0 → s.T.left.SameCycle s.d s.d0 ∧ (s.d = s.d0 ↔ s.past = []) ∧
    (s.prePass = true ↔ s.past ≠ []) ∧ s.staged = [] ∧ s.w21 = none ∧ s.r0 = none ∧
    ¬ s.T.left.SameCycle s.d0 s.d2
  pastNodup : s.past.Nodup
  pastFut : ∀ u ∈ s.past, u ∈ R → u = s.d0
  dPast : R ≠ [] → s.d ∉ s.past
  thr : ∀ b0, s.bm = some b0 → s.T.left (s.T.left b0) = b0 ∧ s.T.left b0 ≠ b0 ∧
    s.isK b0 = true ∧ s.isK (s.T.left b0) = true ∧ ¬ s.T.left.SameCycle b0 s.d ∧
    b0 ≠ s.d0 ∧ b0 ≠ s.d2
  dK : s.isK s.d = true
  dot : ∀ z, s.row z = true → s.isK (s.T.left z) = false → z ∈ s.staged ∨ z ∈ aD
  aDnot : ∀ a ∈ aD, a ≠ s.d0 ∧ a ≠ s.d2
  stagedPast : ∀ u ∈ s.staged, u ∈ s.past
  d2Past : s.d2 ∉ s.past
  stagedD0 : s.d0 ∈ s.staged ↔ (1 ≤ s.steps ∧ s.prePass = false)
  w21 : 1 ≤ s.steps → ∃ w r, s.w21 = some w ∧ s.r0 = some r ∧ s.isK w = false ∧
    s.row w = true ∧ s.row (s.T.right w) = true ∧ s.isK (s.T.left w) = true ∧
    s.T.left.SameCycle (s.T.right w) r ∧ s.row r = true ∧ (s.d0 ∈ s.staged → s.T.left s.d0 = w)
  rows : s.row s.d0 = true ∧ s.row s.d2 = true

namespace RunInv

variable {s : State D₀} {base r0i rEnd nx : ℕ} {vc rowIdx : s.D → ℕ}
  {VL : List (s.D × Thread.Part Unit ℕ)} {R : List s.D} {Hist : ℕ → List (Thread.Part Unit ℕ)}
  {fs ts : ℕ → Thread.Edge} {aD : List s.D} {w : s.D}

/-- The walk has ended exactly when the future is empty. -/
theorem ended_iff (I : RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD) :
    s.Ended ↔ R = [] := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hR
    obtain ⟨a, b⟩ := I.curNot h1 hR
    rcases h2 with h2 | h2
    · exact a h2
    · exact b h2
  · rintro rfl
    refine ⟨?_, by simpa using I.lastIn⟩
    by_contra h0
    obtain ⟨p, hp, _⟩ := I.hs (by omega)
    simp at hp

/-- Before the end, the next dart after the entering dart is solid. -/
theorem e_eq (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) :
    s.e = s.T.left s.d := by
  apply nextSolid_eq
  have h1 := (I.W.parts.futK (s.d, w) (by simp)).1
  rw [← I.W.parts.kR]
  exact h1

theorem t_eq (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) :
    s.t = tOf s.T s.d := by
  unfold State.t; rw [I.e_eq]; rfl

theorem f_eq (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) :
    s.f = fOf s.T s.d := by
  unfold State.f; rw [I.t_eq]
  apply prevSolid_eq
  exact ThreadParts.PInv.f_K I.W.inv I.W.parts

theorem isPass_iff (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) :
    s.IsPass ↔ fOf s.T s.d = tOf s.T s.d := by
  unfold State.IsPass; rw [I.f_eq, I.t_eq]

/-- The next future entering dart is `α f`. -/
theorem w_eq (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD) :
    s.T.right (fOf s.T s.d) = w := by
  rw [← I.W.inv.right_w, I.W.inv.inv]

/-- The entering dart is not a future entering dart other than the last. -/
theorem d_eq_of_mem (I : RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD) (hd : s.d ∈ R) :
    s.d = s.d0 := by
  have hlast : R.getLast (List.ne_nil_of_mem hd) = s.d := by
    by_contra hne
    apply I.W.inv.head
    rw [← List.dropLast_append_getLast (List.ne_nil_of_mem hd)] at hd
    rcases List.mem_append.mp hd with h | h
    · exact h
    · simp at h; exact absurd h.symm hne
  have hl := I.lastIn
  rw [List.getLast_cons (List.ne_nil_of_mem hd), hlast] at hl
  rcases hl with hl | hl
  · exact hl
  · exfalso
    by_cases h0 : s.steps = 0
    · obtain ⟨hc, -, -, -, -, -, hx⟩ := I.pre0 h0
      exact hx (hl ▸ hc).symm
    · exact (I.curNot (by omega) (List.ne_nil_of_mem hd)).2 hl

theorem head_mem_dropLast {γ : Type} {w : γ} {R : List γ} (h : R ≠ []) : w ∈ (w :: R).dropLast := by
  rw [List.dropLast_cons_of_ne_nil h]; exact List.mem_cons_self

theorem dropLast_sub {γ : Type} {w : γ} {R : List γ} {u : γ} (h : u ∈ R.dropLast) :
    u ∈ (w :: R).dropLast := by
  have hR : R ≠ [] := by rintro rfl; simp at h
  rw [List.dropLast_cons_of_ne_nil hR]; exact List.mem_cons_of_mem _ h

/-- The entering dart is not `d₂` before the end. -/
theorem d_ne_d2 (I : RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD) (hR : R ≠ []) :
    s.d ≠ s.d2 := by
  by_cases h0 : s.steps = 0
  · obtain ⟨hc, -, -, -, -, -, hx⟩ := I.pre0 h0
    intro e; exact hx (e ▸ hc).symm
  · exact (I.curNot (by omega) hR).2

/-- A future entering dart other than the last is new. -/
theorem w_not_past (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hR : R ≠ []) : w ∉ s.past ∧ w ≠ s.d ∧ w ≠ s.d0 ∧ w ≠ s.d2 := by
  have hm := head_mem_dropLast (w := w) hR
  obtain ⟨h0, h2⟩ := I.notEnd w hm
  refine ⟨fun hp => h0 (I.pastFut w hp (by simp)), fun e => I.W.inv.head ?_, h0, h2⟩
  rw [← e]; exact hm

/-- **A pass keeps the invariant**, and the weight drops. -/
theorem pass_spec (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : s.IsPass) :
    RunInv s.pass base r0i rEnd nx vc rowIdx VL R Hist fs ts aD ∧
      weight s.T s.o (w :: R) < weight s.T s.o (s.d :: w :: R) := by
  have hft := I.isPass_iff.mp hp
  have hpl : s.T.left (tOf s.T s.d) = tOf s.T s.d := by
    have := ThreadMap.left_fOf s.T s.d; rwa [hft] at this
  obtain ⟨W', hlt⟩ := I.W.pass hpl
  have hw : w = s.T.left s.d := by
    rw [← I.w_eq, hft]; exact I.W.inv.inv _
  have hd' : s.pass.d = w := by show s.e = w; rw [I.e_eq, hw]
  have hdd2 := I.d_ne_d2 (List.cons_ne_nil w R)
  -- the new future is not empty before the first step
  have hs' : s.steps = 0 → ∃ p ∈ pairs (w :: R), s.T.right p.2 ≠ zOf s.T p.1 := by
    intro h0
    obtain ⟨p, hp', hne⟩ := I.hs h0
    simp only [ThreadWalk.pairs_cons_cons, List.mem_cons] at hp'
    rcases hp' with rfl | hp'
    · exact absurd (by rw [I.W.inv.right_w, hft]; rfl) hne
    · exact ⟨p, hp', hne⟩
  have hd_eq : ∀ u ∈ R, u = s.d → u = s.d0 := fun u hu e => by
    subst e; exact I.d_eq_of_mem (List.mem_cons_of_mem _ hu)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, I.rows⟩, hlt⟩
  · rw [hd']; exact W'
  · rw [hd']; have := I.lastIn; rwa [List.getLast_cons (List.cons_ne_nil w R)] at this
  · intro u hu; exact I.notEnd u (dropLast_sub hu)
  · intro h0; rw [hd']; exact hs' h0
  · intro h1 hR; rw [hd']
    obtain ⟨-, -, a, b⟩ := I.w_not_past hR
    exact ⟨a, b⟩
  · intro h0
    obtain ⟨hc, -, -, hst, hw21, hr0, hx⟩ := I.pre0 h0
    obtain ⟨p, hp', -⟩ := hs' h0
    have hR : R ≠ [] := by rintro rfl; simp at hp'
    obtain ⟨-, -, a, -⟩ := I.w_not_past hR
    refine ⟨?_, ?_, ?_, hst, hw21, hr0, hx⟩
    · rw [hd', hw]; exact (ThreadMap.sameCycle_of_apply rfl).symm.trans hc
    · rw [hd']; exact ⟨fun e => absurd e a, fun e => by simp [State.pass] at e⟩
    · have h0' : s.steps = 0 := h0
      simp [State.pass, h0']
  · show (s.d :: s.past).Nodup
    exact List.nodup_cons.mpr ⟨I.dPast (List.cons_ne_nil w R), I.pastNodup⟩
  · intro u hu huR
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hd_eq _ huR rfl
    · exact I.pastFut u hu (List.mem_cons_of_mem _ huR)
  · intro hR; rw [hd']
    obtain ⟨a, b, -, -⟩ := I.w_not_past hR
    intro hm
    rcases List.mem_cons.mp hm with e | hm
    · exact b e
    · exact a hm
  · intro b0 hb
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := I.thr b0 hb
    refine ⟨a1, a2, a3, a4, ?_, a6, a7⟩
    rw [hd', hw]
    exact fun h => a5 (h.trans (ThreadMap.sameCycle_of_apply rfl).symm)
  · show s.isK s.e = true
    rw [I.e_eq]
    have h1 := (I.W.parts.futK (s.d, w) (by simp)).1
    rw [← I.W.parts.kR]; exact h1
  · exact I.dot
  · exact I.aDnot
  · intro u hu; exact List.mem_cons_of_mem _ (I.stagedPast u hu)
  · intro hm
    rcases List.mem_cons.mp hm with e | hm
    · exact hdd2 e.symm
    · exact I.d2Past hm
  · show s.d0 ∈ s.staged ↔ (1 ≤ s.steps ∧ (s.prePass || decide (s.steps = 0)) = false)
    by_cases h0 : s.steps = 0
    · rw [(I.pre0 h0).2.2.2.1]; simp [h0]
    · rw [I.stagedD0]; simp [h0]
  · exact I.w21

/-- The darts of the last row of the thread after a step form a cycle of two. -/
theorem stage_cycle_b' {α : Type} [Fintype α] [DecidableEq α] (S : PermutationSystem α) (d : α)
    (bm : Option α) (k : ℕ) :
    ((stage S d bm).left ^ k) (nd 5 true) = nd 5 true ∨
      ((stage S d bm).left ^ k) (nd 5 true) = nd 4 true := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h
    · rw [h, ThreadMap.stage_left_b']; exact .inr rfl
    · rw [h, ThreadMap.stage_left_a']; exact .inl rfl

/-- **A step keeps the invariant**, and the weight drops. -/
theorem step_spec (I : RunInv s base r0i rEnd nx vc rowIdx VL (w :: R) Hist fs ts aD)
    (hp : ¬ s.IsPass) :
    ∃ (R' : List (s.D ⊕ (Fin 6 × Bool))) (VL' : List ((s.D ⊕ (Fin 6 × Bool)) × Thread.Part Unit ℕ)),
      RunInv s.step base r0i rEnd (nx + 3) (newVc s.T s.d s.bm vc nx)
        (newRowIdx s.d rowIdx (base + s.steps) (base + s.steps + 1)) VL' R'
        (fun k => if k ≤ s.steps then Hist k else VL'.map Prod.snd)
        (fun k => if k ≤ s.steps then fs k else edgeOf s.T rowIdx s.sg (fOf s.T s.d))
        (fun k => if k ≤ s.steps then ts k else edgeOf s.T rowIdx s.sg (tOf s.T s.d))
        (nd 2 true :: aD.map Sum.inl) ∧
      weight (stage s.T s.d s.bm) (newO s.T s.d s.o) (.inl w :: R') < weight s.T s.o (s.d :: w :: R) ∧
      expandAll Sum.inl (ins s.T s.d) (w :: R) = .inl w :: R' := by
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have h : StageHyp s.T s.d s.bm := I.W.inv.stage_hyp hft
  obtain ⟨R', VL', W', hlt, hE, -⟩ := I.W.stage hft
  have hd' : s.step.d = .inl w := by
    show Sum.inl (s.T.right s.f) = _; rw [I.f_eq, I.w_eq]
  have hdd2 := I.d_ne_d2 (List.cons_ne_nil w R)
  have hR'R : R' ≠ [] → R ≠ [] := by
    rintro hR' rfl
    apply hR'
    have : expandAll Sum.inl (ins s.T s.d) [w] = [Sum.inl w] := rfl
    rw [hE] at this
    exact (List.cons.inj this).2
  have hmemR' : ∀ u0 : s.D, Sum.inl u0 ∈ R' → u0 ∈ w :: R := by
    intro u0 hu
    have : (Sum.inl u0 : s.D ⊕ (Fin 6 × Bool)) ∈ expandAll Sum.inl (ins s.T s.d) (w :: R) := by
      rw [hE]; exact List.mem_cons_of_mem _ hu
    rcases ThreadWalk.mem_expandAll this with ⟨v, hv, e⟩ | ⟨v, _, hx⟩
    · rw [Sum.inl_injective e]; exact hv
    · rcases ThreadWalk.mem_ins hx with ⟨e, _⟩ | ⟨e, _⟩ <;> simp at e
  have hrow : ∀ z, s.row z = true → z ≠ tOf s.T s.d ∧ z ≠ xOf s.T s.d ∧ z ≠ fOf s.T s.d := by
    intro z hz
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [e, I.W.inv.row_t] at hz; exact Bool.noConfusion hz
    · rw [e, I.W.inv.row_x] at hz; exact Bool.noConfusion hz
    · rw [e, I.W.inv.row_f] at hz; exact Bool.noConfusion hz
  have hbm : s.bm = none ↔ s.steps = 0 := by
    constructor
    · intro hb; exact (I.W.first hb).1
    · intro h0
      cases hb : s.bm with
      | none => rfl
      | some b0 => exact absurd (I.W.thread b0 hb).2 (by omega)
  have hσdK : s.isK (s.T.left s.d) = true := by
    rw [← I.W.parts.kR]; exact (I.W.parts.futK (s.d, w) (by simp)).1
  refine ⟨R', VL', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, I.rows⟩, hlt, hE⟩
  · rw [hd']; exact W'
  · have e := ThreadRun.getLast?_expandAll Sum.inl (ins s.T s.d) w R
    rw [hE, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at e
    have e' := Option.some_injective _ e
    show ((Sum.inl (s.T.right s.f) : s.D ⊕ (Fin 6 × Bool)) :: R').getLast (List.cons_ne_nil _ _) =
      Sum.inl s.d0 ∨ ((Sum.inl (s.T.right s.f) : s.D ⊕ (Fin 6 × Bool)) :: R').getLast
        (List.cons_ne_nil _ _) = Sum.inl s.d2
    simp only [I.f_eq, I.w_eq]
    rw [e']
    have := I.lastIn
    rw [List.getLast_cons (List.cons_ne_nil w R)] at this
    rcases this with h1 | h1
    · left; rw [h1]
    · right; rw [h1]
  · intro u hu
    have hu' : u ∈ (expandAll Sum.inl (ins s.T s.d) (w :: R)).dropLast := by
      rw [hE]; exact dropLast_sub hu
    rcases ThreadFace.mem_dropLast_expandAll hu' with ⟨u0, hu0, rfl⟩ | ⟨v, hx⟩
    · obtain ⟨a, b⟩ := I.notEnd u0 (by
        have hR : R ≠ [] := by rintro rfl; simp at hu0
        rw [List.dropLast_cons_of_ne_nil hR] at hu0
        rcases List.mem_cons.mp hu0 with rfl | hu0
        · exact head_mem_dropLast hR
        · exact dropLast_sub hu0)
      exact ⟨fun e => a (Sum.inl_injective e), fun e => b (Sum.inl_injective e)⟩
    · rcases ThreadWalk.mem_ins hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact ⟨fun e => by simp [State.step] at e, fun e => by simp [State.step] at e⟩
  · intro h0; simp [State.step] at h0
  · intro _ hR'
    rw [hd']
    obtain ⟨-, -, a, b⟩ := I.w_not_past (hR'R hR')
    exact ⟨fun e => a (Sum.inl_injective e), fun e => b (Sum.inl_injective e)⟩
  · intro h0; simp [State.step] at h0
  · show ((s.d :: s.past).map Sum.inl).Nodup
    exact (List.nodup_cons.mpr ⟨I.dPast (List.cons_ne_nil w R), I.pastNodup⟩).map
      Sum.inl_injective
  · intro u hu huR
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    have h1 := hmemR' u0 huR
    show Sum.inl u0 = Sum.inl s.d0
    congr 1
    rcases List.mem_cons.mp hu0 with rfl | hu0
    · exact I.d_eq_of_mem h1
    · exact I.pastFut u0 hu0 h1
  · intro hR'
    rw [hd']
    obtain ⟨a, b, -, -⟩ := I.w_not_past (hR'R hR')
    intro hm
    obtain ⟨u0, hu0, e⟩ := List.mem_map.mp hm
    rw [Sum.inl_injective e] at hu0
    rcases List.mem_cons.mp hu0 with e | hu0
    · exact b e
    · exact a hu0
  · intro b0 hb
    cases hb
    refine ⟨?_, ?_, by simp [State.step, newK], ?_, ?_, by simp [State.step], by simp [State.step]⟩
    · show (stage s.T s.d s.bm).left ((stage s.T s.d s.bm).left (nd 5 true)) = nd 5 true
      rw [ThreadMap.stage_left_b', ThreadMap.stage_left_a']
    · show (stage s.T s.d s.bm).left (nd 5 true) ≠ nd 5 true
      rw [ThreadMap.stage_left_b']; simp
    · show newK s.isK ((stage s.T s.d s.bm).left (nd 5 true)) = true
      rw [ThreadMap.stage_left_b']; simp [newK]
    · rw [hd']
      intro hc
      obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
      rcases stage_cycle_b' s.T s.d s.bm k with e | e
      · have : ((stage s.T s.d s.bm).left ^ k) (nd 5 true) = Sum.inl w := hk
        rw [e] at this; simp at this
      · have : ((stage s.T s.d s.bm).left ^ k) (nd 5 true) = Sum.inl w := hk
        rw [e] at this; simp at this
  · rw [hd']
    show s.isK w = true
    rw [← I.W.parts.kR]; exact (I.W.parts.futK (s.d, w) (by simp)).2
  · -- the dotted darts at rows
    rintro (z | ⟨i, b⟩) hz hK
    · change s.row z = true at hz
      obtain ⟨hzt, hzx, -⟩ := hrow z hz
      by_cases hzd : z = s.d
      · subst hzd; left; exact List.mem_cons_self
      by_cases hzb : ∃ b0, s.bm = some b0 ∧ z = b0
      · obtain ⟨b0, hb, rfl⟩ := hzb
        exfalso
        change newK s.isK ((stage s.T s.d s.bm).left (.inl z)) = false at hK
        rw [ThreadMap.stage_left_b0 h hb] at hK
        simp [newK] at hK
      push Not at hzb
      change newK s.isK ((stage s.T s.d s.bm).left (.inl z)) = false at hK
      rw [ThreadMap.stage_left_old hzt hzx hzd hzb] at hK
      rcases I.dot z hz hK with h1 | h1
      · left; exact List.mem_cons_of_mem _ (List.mem_map_of_mem h1)
      · right; exact List.mem_cons_of_mem _ (List.mem_map_of_mem h1)
    · change newK s.isK ((stage s.T s.d s.bm).left (nd i b)) = false at hK
      change newRow s.row (nd i b) = true at hz
      obtain ⟨i, hi⟩ := i
      interval_cases i <;> cases b <;> simp [newRow] at hz
      · rw [show (⟨1, hi⟩ : Fin 6) = 1 from rfl, ThreadMap.stage_left_b] at hK
        simp [newK] at hK
      · right; exact List.mem_cons_self
      · rw [show (⟨3, hi⟩ : Fin 6) = 3 from rfl, ThreadMap.stage_left_W h] at hK
        change s.isK (s.T.left s.d) = false at hK
        rw [hσdK] at hK; exact Bool.noConfusion hK
      · rw [show (⟨3, hi⟩ : Fin 6) = 3 from rfl] at hK
        cases hb : s.bm with
        | none =>
          have : (stage s.T s.d none).left (nd 3 true) = nd 1 true := ThreadMap.stage_left_w_none
          rw [hb, this] at hK
          simp [newK] at hK
        | some b0 =>
          rw [ThreadMap.stage_left_w_some h hb] at hK
          change s.isK (s.T.left b0) = false at hK
          rw [(I.thr b0 hb).2.2.2.1] at hK; exact Bool.noConfusion hK
      · rw [show (⟨4, hi⟩ : Fin 6) = 4 from rfl, ThreadMap.stage_left_a'] at hK
        simp [newK] at hK
      · rw [show (⟨5, hi⟩ : Fin 6) = 5 from rfl, ThreadMap.stage_left_b'] at hK
        simp [newK] at hK
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨by simp [State.step], by simp [State.step]⟩
    · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, y⟩ := I.aDnot a0 ha0
      exact ⟨fun e => x (Sum.inl_injective e), fun e => y (Sum.inl_injective e)⟩
  · intro u hu
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    refine List.mem_map_of_mem ?_
    rcases List.mem_cons.mp hu0 with rfl | hu0
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (I.stagedPast u0 hu0)
  · intro hm
    obtain ⟨u0, hu0, e⟩ := List.mem_map.mp hm
    rw [Sum.inl_injective e] at hu0
    rcases List.mem_cons.mp hu0 with e | hu0
    · exact hdd2 e.symm
    · exact I.d2Past hu0
  · show Sum.inl s.d0 ∈ (s.d :: s.staged).map Sum.inl ↔ (1 ≤ s.steps + 1 ∧ s.prePass = false)
    rw [List.mem_map_of_injective Sum.inl_injective]
    by_cases h0 : s.steps = 0
    · obtain ⟨-, hdp, hpp, hst, -⟩ := I.pre0 h0
      rw [hst]
      simp only [List.mem_singleton, le_add_iff_nonneg_left, zero_le, true_and]
      constructor
      · intro e
        have := hdp.mp e.symm
        cases hpre : s.prePass
        · rfl
        · exact absurd this (hpp.mp hpre)
      · intro hpre
        refine (hdp.mpr ?_).symm
        by_contra hne
        have := hpp.mpr hne
        rw [hpre] at this; exact Bool.noConfusion this
    · have hdd0 := (I.curNot (by omega) (List.cons_ne_nil w R)).1
      rw [List.mem_cons, I.stagedD0]
      constructor
      · rintro (e | ⟨_, h2⟩)
        · exact absurd e.symm hdd0
        · exact ⟨by omega, h2⟩
      · rintro ⟨_, h2⟩; exact .inr ⟨by omega, h2⟩
  · intro _
    by_cases h0 : s.steps = 0
    · obtain ⟨-, hdp, hpp, hst, hw21, hr0, -⟩ := I.pre0 h0
      refine ⟨nd 3 false, nd 1 true, ?_, ?_, by simp [State.step, newK], by simp [State.step, newRow],
        ?_, ?_, ?_, by simp [State.step, newRow], ?_⟩
      · show some (s.w21.elim (nd 3 false) Sum.inl) = _; rw [hw21]; rfl
      · show some (s.r0.elim (nd 1 true) Sum.inl) = _; rw [hr0]; rfl
      · show newRow s.row ((stage s.T s.d s.bm).right (nd 3 false)) = true
        rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inr]; simp [newRow]
      · show newK s.isK ((stage s.T s.d s.bm).left (nd 3 false)) = true
        rw [ThreadMap.stage_left_W h]; exact hσdK
      · show ((stage s.T s.d s.bm).left).SameCycle ((stage s.T s.d s.bm).right (nd 3 false))
          (nd 1 true)
        rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inr]
        have e1 : (stage s.T s.d s.bm).left (nd 1 true) = nd 2 true := ThreadMap.stage_left_b
        have e2 : (stage s.T s.d s.bm).left (nd 2 true) = nd 3 true := ThreadMap.stage_left_a
        exact ((ThreadMap.sameCycle_of_apply e1).trans (ThreadMap.sameCycle_of_apply e2)).symm
      · intro hm
        change Sum.inl s.d0 ∈ (s.d :: s.staged).map Sum.inl at hm
        rw [hst, List.mem_map_of_injective Sum.inl_injective, List.mem_singleton] at hm
        show (stage s.T s.d s.bm).left (.inl s.d0) = nd 3 false
        rw [hm]; exact ThreadMap.stage_left_d h
    · obtain ⟨w0, r, hw0, hr, a1, a2, a3, a4, a5, a6, a7⟩ := I.w21 (by omega)
      have hdd0 := (I.curNot (by omega) (List.cons_ne_nil w R)).1
      obtain ⟨hwt, hwx, hwf⟩ := hrow w0 a2
      have hwd : w0 ≠ s.d := fun e => by rw [e, I.dK] at a1; exact Bool.noConfusion a1
      have hwb : ∀ b0, s.bm = some b0 → w0 ≠ b0 := fun b0 hb e => by
        rw [e, (I.thr b0 hb).2.2.1] at a1; exact Bool.noConfusion a1
      refine ⟨.inl w0, .inl r, ?_, ?_, a1, a2, ?_, ?_, ?_, a6, ?_⟩
      · show some (s.w21.elim (nd 3 false) Sum.inl) = _; rw [hw0]; rfl
      · show some (s.r0.elim (nd 1 true) Sum.inl) = _; rw [hr]; rfl
      · show newRow s.row ((stage s.T s.d s.bm).right (.inl w0)) = true
        rw [ThreadMap.st_right_stage]; exact a3
      · show newK s.isK ((stage s.T s.d s.bm).left (.inl w0)) = true
        rw [ThreadMap.stage_left_old hwt hwx hwd hwb]; exact a4
      · have hv := W'.parts.hvc
        show ((stage s.T s.d s.bm).left).SameCycle ((stage s.T s.d s.bm).right (.inl w0)) (.inl r)
        rw [ThreadMap.st_right_stage, ThreadMap.withNew_right_inl, hv]
        obtain ⟨t1, t2, t3⟩ := hrow _ a3
        obtain ⟨u1, u2, u3⟩ := hrow _ a6
        simp only [newVc, t1, t3, u1, u3, or_self, ite_false]
        exact (I.W.parts.hvc _ _).mp a5
      · intro hm
        change Sum.inl s.d0 ∈ (s.d :: s.staged).map Sum.inl at hm
        rw [List.mem_map_of_injective Sum.inl_injective, List.mem_cons] at hm
        rcases hm with e | hm
        · exact absurd e.symm hdd0
        · obtain ⟨d1, d2', -⟩ := hrow s.d0 I.rows.1
          have hdb : ∀ b0, s.bm = some b0 → s.d0 ≠ b0 := fun b0 hb e =>
            (I.thr b0 hb).2.2.2.2.2.1 e.symm
          show (stage s.T s.d s.bm).left (.inl s.d0) = .inl w0
          rw [ThreadMap.stage_left_old d1 d2' (Ne.symm hdd0) hdb, a7 hm]

end RunInv

end SymPlGH.Paper.Walk
