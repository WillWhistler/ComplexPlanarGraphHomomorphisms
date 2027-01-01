module

public import SymPlGH.Paper.Walk.Run

/-!
# The walk on the plane map: each step can be made, the step, the end

The walk lemma, first part, for the walk of a gadget with two chosen
corners (`walk G n`, the state after `n` moves).

* `walk_step_possible`: when a step is to be made, the dart after the
  entering dart is solid (no dotted line in the corner of `a` after the
  entering edge); the corner `(f, t)` of the column vertex is a corner of
  the rotation itself (no dotted line in it); and, if the step is not the
  first, the last row `r` of the thread has exactly two darts, both solid,
  is not the current row, and the corner after its last solid dart lies on
  the face of the corner at which the walk stands.
* `walk_end`: the same three properties at the end; and either the dart
  after the entering dart is solid, or it is the dotted dart of the inserted
  equality from `x₁` to `r₀`, followed by a solid dart; the second case
  happens exactly when the walk ends at `d₀` and no column vertex was passed
  before the first step.
* `walk_step_plane`: under these conditions each of the twelve insertions of
  the step (`ThreadMap.st1`, …, `ThreadMap.stage`) keeps the map plane, and
  after the step the corner after the last dart of the new row `r'` lies on
  the face of the corner at which the walk then stands.
* `walk_terminates`: the walk ends after at most `3 |E|` moves; the entering
  darts of the moves are distinct (every corner is used at most once); it
  ends at the corner of `d₂` exactly when `d₂` lies on the cycle of the
  zigzag through `d₀`, and at the corner of `d₀` otherwise.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd StageHyp)
open SymPlGH.Hardness.Sorted.ThreadWalk (pairs zOf weight expandAll ins newRow newO tauP tauPath)
open SymPlGH.Hardness.Sorted.ThreadFace (phi)

variable (G : Gadget)

theorem walk_inv (n : ℕ) : ∃ m, InvW ((tauP G.T ^ nRet G) G.d0 = G.d2) (walk G n) m :=
  let ⟨m, h, _⟩ := walk_runInv G n; ⟨m, h⟩

/-- **Each step can be made.** -/
theorem InvW.step_possible {L : Prop} {s : State G.D} {m : ℕ} (hI : InvW L s m) (hE : ¬ s.Ended)
    (hp : ¬ s.IsPass) :
    s.e = s.T.left s.d ∧ s.isK (s.T.left s.d) = true ∧
    s.T.left s.f = s.t ∧ s.f ≠ s.t ∧ s.isK s.f = true ∧ s.isK s.t = true ∧
    StageHyp s.T s.d s.bm ∧ s.t = tOf s.T s.d ∧ s.f = fOf s.T s.d ∧
    (s.bm = none ↔ s.steps = 0) ∧
    ∀ b0, s.bm = some b0 → ¬ s.T.left.SameCycle b0 s.d ∧ s.T.left (s.T.left b0) = b0 ∧
      s.T.left b0 ≠ b0 ∧ s.isK b0 = true ∧ s.isK (s.T.left b0) = true ∧
      (phi s.T).SameCycle (s.T.left s.d) (s.T.left b0) := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, -, -, -⟩ := hI
  obtain ⟨w, R, rfl⟩ : ∃ w R0, R = w :: R0 := by
    cases hR : R with
    | nil => exact absurd (I.ended_iff.mpr hR) hE
    | cons w R0 => exact ⟨w, R0, rfl⟩
  have hft : fOf s.T s.d ≠ tOf s.T s.d := fun e => hp (I.isPass_iff.mpr e)
  have hK := (I.W.parts.futK (s.d, w) (by simp)).1
  refine ⟨I.e_eq, by rw [← I.W.parts.kR]; exact hK, ?_, ?_, ?_, ?_, I.W.inv.stage_hyp hft, I.t_eq,
    I.f_eq, ?_, fun b0 hb => ?_⟩
  · rw [I.f_eq, I.t_eq]; exact ThreadMap.left_fOf _ _
  · rw [I.f_eq, I.t_eq]; exact hft
  · rw [I.f_eq]; exact ThreadParts.PInv.f_K I.W.inv I.W.parts
  · rw [I.t_eq]; exact ThreadParts.PInv.t_K I.W.parts
  · constructor
    · intro hb; exact (I.W.first hb).1
    · intro h0
      cases hb : s.bm with
      | none => rfl
      | some b0 => exact absurd (I.W.thread b0 hb).2 (by omega)
  · obtain ⟨a1, a2, a3, a4, a5, -, -⟩ := I.thr b0 hb
    exact ⟨a5, a1, a2, a3, a4, (I.W.inv.last b0 hb).2.2⟩

/-- **The conditions of a step, at the end.** -/
theorem InvW.end_conds {L : Prop} {s : State G.D} {m : ℕ} (hI : InvW L s m) (hE : s.Ended) :
    (∃ b0, s.bm = some b0 ∧ ¬ s.T.left.SameCycle b0 s.d ∧ s.T.left (s.T.left b0) = b0 ∧
      s.T.left b0 ≠ b0 ∧ s.isK b0 = true ∧ s.isK (s.T.left b0) = true ∧
      (phi s.T).SameCycle (s.T.left s.d) (s.T.left b0)) ∧
    (s.isK (s.T.left s.d) = true ∨
      ∃ w r, s.w21 = some w ∧ s.r0 = some r ∧ s.T.left s.d = w ∧ s.isK w = false ∧
        s.isK (s.T.left w) = true ∧ s.T.left.SameCycle (s.T.right w) r) ∧
    (s.isK (s.T.left s.d) = false ↔ s.d = s.d0 ∧ s.prePass = false) := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, -, -, h02⟩ := hI
  have hR := I.ended_iff.mp hE
  subst hR
  obtain ⟨h1, h2⟩ := hE
  obtain ⟨b0, hb⟩ : ∃ b0, s.bm = some b0 := by
    cases hb : s.bm with
    | none => exact absurd (I.W.first hb).1 (by omega)
    | some b0 => exact ⟨b0, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, -, -⟩ := I.thr b0 hb
  obtain ⟨w, r, hw, hr, w1, -, -, w4, w5, -, w7⟩ := I.w21 h1
  -- a dotted dart after the entering dart
  have hdot : s.isK (s.T.left s.d) = false → s.d = s.d0 ∧ s.d0 ∈ s.staged := by
    intro hK
    have hrow : s.row s.d = true := I.W.inv.rowL s.d (by simp)
    rcases I.dot s.d hrow hK with hs | ha
    · rcases h2 with e | e
      · exact ⟨e, e ▸ hs⟩
      · exact absurd (e ▸ I.stagedPast _ hs) I.d2Past
    · rcases h2 with e | e
      · exact absurd e (I.aDnot _ ha).1
      · exact absurd e (I.aDnot _ ha).2
  refine ⟨⟨b0, hb, a5, a1, a2, a3, a4, (I.W.inv.last b0 hb).2.2⟩, ?_, ?_⟩
  · by_cases hK : s.isK (s.T.left s.d) = true
    · exact .inl hK
    · right
      obtain ⟨e, hs⟩ := hdot (by simpa using hK)
      have := w7 hs
      exact ⟨w, r, hw, hr, by rw [e, this], w1, w4, w5⟩
  · constructor
    · intro hK
      obtain ⟨e, hs⟩ := hdot hK
      exact ⟨e, (I.stagedD0.mp hs).2⟩
    · rintro ⟨e, hpre⟩
      have hs := I.stagedD0.mpr ⟨h1, hpre⟩
      rw [e, w7 hs]; exact w1

/-- **Each step can be made**, along the walk. -/
theorem walk_step_possible {n : ℕ} {s : State G.D} (hs : walk G n = s) (hE : ¬ s.Ended)
    (hp : ¬ s.IsPass) :
    s.e = s.T.left s.d ∧ s.isK (s.T.left s.d) = true ∧
    s.T.left s.f = s.t ∧ s.f ≠ s.t ∧ s.isK s.f = true ∧ s.isK s.t = true ∧
    StageHyp s.T s.d s.bm ∧ s.t = tOf s.T s.d ∧ s.f = fOf s.T s.d ∧
    (s.bm = none ↔ s.steps = 0) ∧
    ∀ b0, s.bm = some b0 → ¬ s.T.left.SameCycle b0 s.d ∧ s.T.left (s.T.left b0) = b0 ∧
      s.T.left b0 ≠ b0 ∧ s.isK b0 = true ∧ s.isK (s.T.left b0) = true ∧
      (phi s.T).SameCycle (s.T.left s.d) (s.T.left b0) := by
  subst hs
  obtain ⟨m, hI⟩ := walk_inv G n
  exact InvW.step_possible G hI hE hp

/-- **The conditions of a step at the end**, along the walk. -/
theorem walk_end {n : ℕ} {s : State G.D} (hs : walk G n = s) (hE : s.Ended) :
    (∃ b0, s.bm = some b0 ∧ ¬ s.T.left.SameCycle b0 s.d ∧ s.T.left (s.T.left b0) = b0 ∧
      s.T.left b0 ≠ b0 ∧ s.isK b0 = true ∧ s.isK (s.T.left b0) = true ∧
      (phi s.T).SameCycle (s.T.left s.d) (s.T.left b0)) ∧
    (s.isK (s.T.left s.d) = true ∨
      ∃ w r, s.w21 = some w ∧ s.r0 = some r ∧ s.T.left s.d = w ∧ s.isK w = false ∧
        s.isK (s.T.left w) = true ∧ s.T.left.SameCycle (s.T.right w) r) ∧
    (s.isK (s.T.left s.d) = false ↔ s.d = s.d0 ∧ s.prePass = false) := by
  subst hs
  obtain ⟨m, hI⟩ := walk_inv G n
  exact InvW.end_conds G hI hE

/-- **The step**: every insertion keeps the map plane, and after the
step the corner after the last dart of the new row lies on the face of the
corner at which the walk stands. -/
theorem walk_step_plane {n : ℕ} {s : State G.D} (hs : walk G n = s) (hE : ¬ s.Ended)
    (hp : ¬ s.IsPass) :
    (ThreadMap.st1 s.T s.d).planarEulerMeasure = 0 ∧ (ThreadMap.st2 s.T s.d).planarEulerMeasure = 0 ∧
    (ThreadMap.st3 s.T s.d).planarEulerMeasure = 0 ∧
    (ThreadMap.st4 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (ThreadMap.st5 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (ThreadMap.st6 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (ThreadMap.st7 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (ThreadMap.st8 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (ThreadMap.st9 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (ThreadMap.st10 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (ThreadMap.st11 s.T s.d s.bm).planarEulerMeasure = 0 ∧
    (stage s.T s.d s.bm).planarEulerMeasure = 0 ∧
    walk G (n + 1) = s.step ∧
    (phi s.step.T).SameCycle (s.step.T.left s.step.d) (s.step.T.left (nd 5 true)) := by
  obtain ⟨m, hI⟩ := walk_inv G n
  subst hs
  obtain ⟨-, -, -, -, -, -, h, -, hf, -⟩ := InvW.step_possible G hI hE hp
  refine ⟨ThreadMap.st1_plane h.plane0, ThreadMap.st2_plane h.plane0,
    ThreadMap.st3_plane h.plane0 h.inv h.fix h.ft, ThreadMap.st4_plane h, ThreadMap.st5_plane h,
    ThreadMap.st6_plane h, ThreadMap.st7_plane h, ThreadMap.st8_plane h, ThreadMap.st9_plane h,
    ThreadMap.st10_plane h, ThreadMap.st11_plane h, ThreadMap.stage_plane h, ?_, ?_⟩
  · rw [walk_succ]; simp [State.move, hE, hp]
  · show (phi (stage (walk G n).T (walk G n).d (walk G n).bm)).SameCycle
      ((stage (walk G n).T (walk G n).d (walk G n).bm).left (.inl ((walk G n).T.right (walk G n).f)))
      ((stage (walk G n).T (walk G n).d (walk G n).bm).left (nd 5 true))
    rw [hf]; exact ThreadMap.stage_face_next

/-- The cycle of the zigzag through `d₀` passes `d₂` exactly when the first
of `d₀`, `d₂` after `d₀` is `d₂`. -/
theorem zigzag_passes_iff : (tauP G.T).SameCycle G.d0 G.d2 ↔ (tauP G.T ^ nRet G) G.d0 = G.d2 := by
  constructor
  · intro hc
    rcases nRet_spec G with h | h
    · exfalso
      obtain ⟨i, hi⟩ := hc.exists_nat_pow_eq
      rw [ThreadFace.pow_mod_of_periodic h i] at hi
      have hlt := Nat.mod_lt i (one_le_nRet G)
      rcases Nat.eq_zero_or_pos (i % nRet G) with h0 | h0
      · rw [h0] at hi
        exact G.hx (by simp only [pow_zero, Equiv.Perm.one_apply] at hi; rw [hi])
      · exact (nRet_min G h0 hlt).2 hi
    · exact h
  · intro h; exact ⟨nRet G, by rw [zpow_natCast]; exact h⟩

/-- **The walk ends**, after at most `3 |E|` moves, with distinct
entering darts, at the corner of `d₂` exactly when the zigzag through `d₀`
passes `d₂`, and at the corner of `d₀` otherwise. -/
theorem walk_terminates : ∃ N ≤ 3 * numEdges G, (walk G N).Ended ∧ (∀ k < N, ¬ (walk G k).Ended) ∧
    (walk G N).past.Nodup ∧ (walk G N).past.length = N ∧
    ((walk G N).d = (walk G N).d2 ↔ (tauP G.T).SameCycle G.d0 G.d2) ∧
    ((walk G N).d = (walk G N).d0 ↔ ¬ (tauP G.T).SameCycle G.d0 G.d2) := by
  obtain ⟨N, hN, hE, hmin⟩ := walk_ends G
  obtain ⟨m, base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, I, -, hL, h02⟩ := walk_inv G N
  have hR := I.ended_iff.mp hE
  subst hR
  have hlen : ∀ k ≤ N, (walk G k).past.length = k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hEk := hmin k (by omega)
      rw [walk_succ]
      by_cases hp : (walk G k).IsPass
      · rw [show (walk G k).move = (walk G k).pass by simp [State.move, hEk, hp]]
        show ((walk G k).d :: (walk G k).past).length = _
        rw [List.length_cons, ih (by omega)]
      · rw [show (walk G k).move = (walk G k).step by simp [State.move, hEk, hp]]
        show (((walk G k).d :: (walk G k).past).map Sum.inl).length = _
        rw [List.length_map, List.length_cons, ih (by omega)]
  refine ⟨N, hN, hE, hmin, I.pastNodup, hlen N le_rfl, ?_, ?_⟩
  · rw [zigzag_passes_iff]; simpa using hL
  · rw [zigzag_passes_iff, ← hL]
    simp only [List.getLast_singleton]
    constructor
    · intro e e2; exact h02 (e.symm.trans e2)
    · intro hne; rcases hE.2 with e | e
      · exact e
      · exact absurd e hne

end SymPlGH.Paper.Walk
