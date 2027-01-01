module

public import SymPlGH.Paper.Section14PlusWrapShiftProgram
public import SymPlGH.Paper.Section14PlusDiscTextGeometry

/-!
# Where the discs move when a cup is placed: the trace of the insertion (Lemma 14.36)

A cup placed in the front of a disc (`Disc.insertCup`) descends along one path of the family and changes the disc at
one place, in one of five ways: the new bend joined at the start or at the end of a disc, a bend wrapping the new bend,
a string of legs split round the new bend, or the new bend in an empty construction (C1). The position of every other
disc moves only if it lies below that place (`Disc.insPos`), and the new bend stands just below it (`Disc.insNew`). So
both are read off the **trace** of the insertion, the path and the way (`Disc.insTrace`): `Disc.insPos_eq_trace`,
`Disc.insNew_eq_trace`. The keys of the entries after the cups of the blocks of a string (`insCupsE`) are then computed
from the traces of the successive insertions (`cupTraces`) alone (`geomKeys_insCupsE`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

/-- The steps from a wrap to the disc it wraps. -/
abbrev wrapStepsT : List Step := [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

/-- **How a position below the place of an insertion moves**: `0` the new bend joined at the start, `1` at the end,
`2` a bend wrapping the new bend, `3` a string of legs split, `4` an empty construction (C1). -/
def actPos : ℕ → List Step → List Step
  | 0, q => [Step.tens_r, Step.tens_l] ++ q
  | 1, q => Step.tens_l :: q
  | 3, Step.tens_r :: q => Step.tens_r :: Step.tens_r :: Step.tens_r :: q
  | _, q => q

/-- **The position of the new bend below the place of an insertion.** -/
def actNew : ℕ → List Step
  | 0 => [Step.tens_l]
  | 1 => [Step.tens_r, Step.tens_l]
  | 2 => wrapStepsT
  | 3 => [Step.tens_r, Step.tens_l]
  | _ => [Step.tens_l]

/-- **A position after an insertion with the trace `t`**: moved if it lies below the place of the insertion. -/
def traceApply (t : List Step × ℕ) (q : List Step) : List Step :=
  if t.1 <+: q then t.1 ++ actPos t.2 (q.drop t.1.length) else q

/-- **The position of the new bend** of an insertion with the trace `t`. -/
def traceNew (t : List Step × ℕ) : List Step := t.1 ++ actNew t.2

theorem traceApply_nil (c : ℕ) (q : List Step) : traceApply ([], c) q = actPos c q := by
  simp [traceApply]

theorem traceApply_pre (pre t : List Step) (c : ℕ) (q : List Step) :
    traceApply (pre ++ t, c) (pre ++ q) = pre ++ traceApply (t, c) q := by
  unfold traceApply
  simp only [List.prefix_append_right_inj, List.length_append]
  split_ifs
  · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show pre.length + t.length - pre.length = t.length by omega, List.append_assoc]
  · rfl

theorem traceApply_not_pre {pre t q : List Step} (c : ℕ) (h : ∀ q', q ≠ pre ++ q') :
    traceApply (pre ++ t, c) q = q := by
  unfold traceApply
  rw [if_neg]
  rintro ⟨u, hu⟩
  exact h (t ++ u) (by rw [← hu, List.append_assoc])

variable (K : Kinds W A)

mutual
/-- **The trace of the insertion of a cup** at the position `n` of the front of a disc: the path to the place it
changes, and how. -/
def Disc.insTrace : Disc W A → ℕ → List Step × ℕ
  | .local p lam b, n =>
      if n = 0 then ([], 0)
      else if (Disc.front K (.local p lam b)).length ≤ n then ([], 1)
      else match lam with
        | none => Body.insTrace b n
        | some _ => (Step.compR :: (Body.insTrace b n).1, (Body.insTrace b n).2)
  | .wrap p Y chi d, n =>
      if n = 0 then ([], 0)
      else if (Disc.front K (.wrap p Y chi d)).length ≤ n then ([], 1)
      else (wrapStepsT ++ (Disc.insTrace d (n - Y.length)).1, (Disc.insTrace d (n - Y.length)).2)
  | .bend Y, n =>
      if n = 0 then ([], 0)
      else if (Disc.front K (.bend (A := A) Y)).length ≤ n then ([], 1)
      else ([], 2)
  | .pairing d L Y R pp, n =>
      if n = 0 then ([], 0)
      else if (Disc.front K (.pairing d L Y R pp)).length ≤ n then ([], 1)
      else if n ≤ L.length then (Step.compL :: (Disc.insTrace d n).1, (Disc.insTrace d n).2)
      else (Step.compL :: (Disc.insTrace d (n + 2 * Y.length)).1, (Disc.insTrace d (n + 2 * Y.length)).2)
  | .bendFront p d Y, n =>
      if n = 0 then ([], 0)
      else if (Disc.front K (.bendFront p d Y)).length ≤ n then ([], 1)
      else (Step.compR :: Step.tens_l :: (Disc.insTrace d n).1, (Disc.insTrace d n).2)

/-- The trace of the insertion of a cup in the front of a construction (C1). -/
def Body.insTrace : Body W A → ℕ → List Step × ℕ
  | .nil, _ => ([], 4)
  | .disc d r, n =>
      if n ≤ (Disc.front K d).length then (Step.tens_l :: (Disc.insTrace d n).1, (Disc.insTrace d n).2)
      else (Step.tens_r :: (Body.insTrace r (n - (Disc.front K d).length)).1,
        (Body.insTrace r (n - (Disc.front K d).length)).2)
  | .leg w r, n =>
      if n < w.length ∨ (n = w.length ∧ r.headLeg) then ([], 3)
      else (Step.tens_r :: (Body.insTrace r (n - w.length)).1, (Body.insTrace r (n - w.length)).2)
end

variable {K}

theorem insTrace_start (d : Disc W A) {n : ℕ} (h0 : n = 0) : Disc.insTrace K d n = ([], 0) := by
  cases d with
  | «local» p lam b => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | wrap p Y chi d => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | bend Y => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | pairing d L Y R pp => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | bendFront p d Y => show (if n = 0 then _ else _) = _; rw [if_pos h0]

theorem insTrace_end (d : Disc W A) {n : ℕ} (h0 : ¬ n = 0) (h1 : (Disc.front K d).length ≤ n) :
    Disc.insTrace K d n = ([], 1) := by
  cases d with
  | «local» p lam b => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | wrap p Y chi d => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | bend Y => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | pairing d L Y R pp => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | bendFront p d Y => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]

theorem insPos_not_cons {s : Step} {q : List Step} (h : ∀ q', q ≠ s :: q') (f : List Step → List Step) :
    (match q with
      | s' :: q' => if s' = s then f q' else q
      | [] => q) = q := by
  cases q with
  | nil => rfl
  | cons s' q' =>
      simp only
      rw [if_neg]
      rintro rfl
      exact h q' rfl

mutual
/-- **The position of a disc after the insertion is read off the trace.** -/
theorem Disc.insPos_eq_trace : ∀ (d : Disc W A) (n : ℕ) (X : List W) (q : List Step),
    Disc.insPos K d n X q = traceApply (Disc.insTrace K d n) q
  | d, n, X, q => by
      by_cases h0 : n = 0
      · rw [insPos_start d n X q h0, insTrace_start d h0, traceApply_nil]; rfl
      by_cases h1 : (Disc.front K d).length ≤ n
      · rw [insPos_end d n X q h0 h1, insTrace_end d h0 h1, traceApply_nil]; rfl
      match d, h1 with
      | .local p none b, h1 =>
          rw [insPos_local_none p b n X q h0 h1]
          have : Disc.insTrace K (.local p none b) n = Body.insTrace K b n := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [this]
          exact Body.insPos_eq_trace b n X q
      | .local p (some l) b, h1 =>
          have ht : Disc.insTrace K (.local p (some l) b) n =
              (Step.compR :: (Body.insTrace K b n).1, (Body.insTrace K b n).2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [ht]
          rcases q with _ | ⟨s, q'⟩
          · show (if n = 0 then _ else if _ then _ else _) = _
            rw [if_neg h0, if_neg h1]; simp [traceApply]
          · by_cases hs : s = Step.compR
            · subst hs
              rw [insPos_local_some p l b n X q' h0 h1, Body.insPos_eq_trace b n X q']
              exact (traceApply_pre [Step.compR] _ _ q').symm
            · show (if n = 0 then _ else if _ then _ else _) = _
              rw [if_neg h0, if_neg h1]
              rw [show (Step.compR :: (Body.insTrace K b n).1) = [Step.compR] ++ (Body.insTrace K b n).1 from rfl,
                traceApply_not_pre _ (by intro q'' h; simp at h; exact hs h.1)]
              cases s <;> first | rfl | exact absurd rfl hs
      | .wrap p Y chi d, h1 =>
          have ht : Disc.insTrace K (.wrap p Y chi d) n =
              (wrapStepsT ++ (Disc.insTrace K d (n - Y.length)).1, (Disc.insTrace K d (n - Y.length)).2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [ht]
          by_cases hq : ∃ q', q = wrapStepsT ++ q'
          · obtain ⟨q', rfl⟩ := hq
            rw [traceApply_pre, ← Disc.insPos_eq_trace d (n - Y.length) X q']
            show (if n = 0 then _ else if _ then _ else _) = _
            rw [if_neg h0, if_neg h1]
            rfl
          · push_neg at hq
            rw [traceApply_not_pre _ hq]
            show (if n = 0 then _ else if _ then _ else _) = _
            rw [if_neg h0, if_neg h1]
            split
            · exact absurd rfl (hq _)
            · rfl
      | .bend Y, h1 =>
          have ht : Disc.insTrace K (.bend (A := A) Y) n = ([], 2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [ht, traceApply_nil]
          show (if n = 0 then _ else if _ then _ else _) = _
          rw [if_neg h0, if_neg h1]
          rfl
      | .pairing d L Y R pp, h1 =>
          by_cases h2 : n ≤ L.length
          · have ht : Disc.insTrace K (.pairing d L Y R pp) n =
                (Step.compL :: (Disc.insTrace K d n).1, (Disc.insTrace K d n).2) := by
              show (if n = 0 then _ else if _ then _ else if _ then _ else _) = _
              rw [if_neg h0, if_neg h1, if_pos h2]
            rw [ht]
            rcases q with _ | ⟨s, q'⟩
            · show (if n = 0 then _ else if _ then _ else _) = _
              rw [if_neg h0, if_neg h1]; simp [traceApply]
            · by_cases hs : s = Step.compL
              · subst hs
                rw [show (Step.compL :: (Disc.insTrace K d n).1) = [Step.compL] ++ (Disc.insTrace K d n).1 from rfl,
                  show Step.compL :: q' = [Step.compL] ++ q' from rfl, traceApply_pre,
                  ← Disc.insPos_eq_trace d n X q']
                show (if n = 0 then _ else if _ then _ else _) = _
                rw [if_neg h0, if_neg h1]
                simp only [if_pos h2]
                rfl
              · rw [show (Step.compL :: (Disc.insTrace K d n).1) = [Step.compL] ++ (Disc.insTrace K d n).1 from rfl,
                  traceApply_not_pre _ (by intro q'' h; simp at h; exact hs h.1)]
                show (if n = 0 then _ else if _ then _ else _) = _
                rw [if_neg h0, if_neg h1]
                cases s <;> first | rfl | exact absurd rfl hs
          · have ht : Disc.insTrace K (.pairing d L Y R pp) n =
                (Step.compL :: (Disc.insTrace K d (n + 2 * Y.length)).1,
                  (Disc.insTrace K d (n + 2 * Y.length)).2) := by
              show (if n = 0 then _ else if _ then _ else if _ then _ else _) = _
              rw [if_neg h0, if_neg h1, if_neg h2]
            rw [ht]
            rcases q with _ | ⟨s, q'⟩
            · show (if n = 0 then _ else if _ then _ else _) = _
              rw [if_neg h0, if_neg h1]; simp [traceApply]
            · by_cases hs : s = Step.compL
              · subst hs
                rw [show (Step.compL :: (Disc.insTrace K d (n + 2 * Y.length)).1) =
                    [Step.compL] ++ (Disc.insTrace K d (n + 2 * Y.length)).1 from rfl,
                  show Step.compL :: q' = [Step.compL] ++ q' from rfl, traceApply_pre,
                  ← Disc.insPos_eq_trace d (n + 2 * Y.length) X q']
                show (if n = 0 then _ else if _ then _ else _) = _
                rw [if_neg h0, if_neg h1]
                simp only [if_neg h2]
                rfl
              · rw [show (Step.compL :: (Disc.insTrace K d (n + 2 * Y.length)).1) =
                    [Step.compL] ++ (Disc.insTrace K d (n + 2 * Y.length)).1 from rfl,
                  traceApply_not_pre _ (by intro q'' h; simp at h; exact hs h.1)]
                show (if n = 0 then _ else if _ then _ else _) = _
                rw [if_neg h0, if_neg h1]
                cases s <;> first | rfl | exact absurd rfl hs
      | .bendFront p d Y, h1 =>
          have ht : Disc.insTrace K (.bendFront p d Y) n =
              ([Step.compR, Step.tens_l] ++ (Disc.insTrace K d n).1, (Disc.insTrace K d n).2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]; rfl
          rw [ht]
          by_cases hq : ∃ q', q = [Step.compR, Step.tens_l] ++ q'
          · obtain ⟨q', rfl⟩ := hq
            rw [traceApply_pre, ← Disc.insPos_eq_trace d n X q']
            show (if n = 0 then _ else if _ then _ else _) = _
            rw [if_neg h0, if_neg h1]
            rfl
          · push_neg at hq
            rw [traceApply_not_pre _ hq]
            show (if n = 0 then _ else if _ then _ else _) = _
            rw [if_neg h0, if_neg h1]
            split
            · exact absurd rfl (hq _)
            · rfl

/-- The construction (C1) version of `Disc.insPos_eq_trace`. -/
theorem Body.insPos_eq_trace : ∀ (b : Body W A) (n : ℕ) (X : List W) (q : List Step),
    Body.insPos K b n X q = traceApply (Body.insTrace K b n) q
  | .nil, n, X, q => by
      show q = traceApply ([], 4) q
      rw [traceApply_nil]; rfl
  | .disc d r, n, X, q => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · have ht : Body.insTrace K (.disc d r) n = ([Step.tens_l] ++ (Disc.insTrace K d n).1, (Disc.insTrace K d n).2) := by
          show (if _ then _ else _) = _; rw [if_pos h0]; rfl
        rw [ht]
        by_cases hq : ∃ q', q = [Step.tens_l] ++ q'
        · obtain ⟨q', rfl⟩ := hq
          rw [traceApply_pre, ← Disc.insPos_eq_trace d n X q']
          show (if _ then _ else _) = _
          rw [if_pos h0]; rfl
        · push_neg at hq
          rw [traceApply_not_pre _ hq]
          show (if _ then _ else _) = _
          rw [if_pos h0]
          split
          · exact absurd rfl (hq _)
          · rfl
      · have ht : Body.insTrace K (.disc d r) n = ([Step.tens_r] ++ (Body.insTrace K r (n - (Disc.front K d).length)).1,
            (Body.insTrace K r (n - (Disc.front K d).length)).2) := by
          show (if _ then _ else _) = _; rw [if_neg h0]; rfl
        rw [ht]
        by_cases hq : ∃ q', q = [Step.tens_r] ++ q'
        · obtain ⟨q', rfl⟩ := hq
          rw [traceApply_pre, ← Body.insPos_eq_trace r _ X q']
          show (if _ then _ else _) = _
          rw [if_neg h0]; rfl
        · push_neg at hq
          rw [traceApply_not_pre _ hq]
          show (if _ then _ else _) = _
          rw [if_neg h0]
          split
          · exact absurd rfl (hq _)
          · rfl
  | .leg w r, n, X, q => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · have ht : Body.insTrace K (.leg w r) n = ([], 3) := by
          show (if _ then _ else _) = _; rw [if_pos h0]
        rw [ht, traceApply_nil]
        show (if _ then _ else _) = _
        rw [if_pos h0]
        rcases q with _ | ⟨s, q'⟩
        · rfl
        · cases s <;> rfl
      · have ht : Body.insTrace K (.leg w r) n = ([Step.tens_r] ++ (Body.insTrace K r (n - w.length)).1,
            (Body.insTrace K r (n - w.length)).2) := by
          show (if _ then _ else _) = _; rw [if_neg h0]; rfl
        rw [ht]
        by_cases hq : ∃ q', q = [Step.tens_r] ++ q'
        · obtain ⟨q', rfl⟩ := hq
          rw [traceApply_pre, ← Body.insPos_eq_trace r _ X q']
          show (if _ then _ else _) = _
          rw [if_neg h0]; rfl
        · push_neg at hq
          rw [traceApply_not_pre _ hq]
          show (if _ then _ else _) = _
          rw [if_neg h0]
          split
          · exact absurd rfl (hq _)
          · rfl
end

mutual
/-- **The position of the new bend is read off the trace.** -/
theorem Disc.insNew_eq_trace : ∀ (d : Disc W A) (n : ℕ) (X : List W),
    Disc.insNew K d n X = traceNew (Disc.insTrace K d n)
  | d, n, X => by
      by_cases h0 : n = 0
      · rw [insNew_start d n X h0, insTrace_start d h0]; rfl
      by_cases h1 : (Disc.front K d).length ≤ n
      · rw [insNew_end d n X h0 h1, insTrace_end d h0 h1]; rfl
      match d, h1 with
      | .local p none b, h1 =>
          rw [insNew_local, if_neg h0, if_neg h1]
          have : Disc.insTrace K (.local p none b) n = Body.insTrace K b n := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [this]
          exact Body.insNew_eq_trace b n X
      | .local p (some l) b, h1 =>
          rw [insNew_local, if_neg h0, if_neg h1]
          have : Disc.insTrace K (.local p (some l) b) n =
              (Step.compR :: (Body.insTrace K b n).1, (Body.insTrace K b n).2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [this]
          show Step.compR :: Body.insNew K b n X = Step.compR :: traceNew (Body.insTrace K b n)
          rw [Body.insNew_eq_trace b n X]
      | .wrap p Y chi d, h1 =>
          have : Disc.insTrace K (.wrap p Y chi d) n =
              (wrapStepsT ++ (Disc.insTrace K d (n - Y.length)).1, (Disc.insTrace K d (n - Y.length)).2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [this]
          show (if n = 0 then _ else if _ then _ else _) = _
          rw [if_neg h0, if_neg h1, Disc.insNew_eq_trace d (n - Y.length) X]
          simp [traceNew, List.append_assoc]
      | .bend Y, h1 =>
          have : Disc.insTrace K (.bend (A := A) Y) n = ([], 2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [this]
          show (if n = 0 then _ else if _ then _ else _) = _
          rw [if_neg h0, if_neg h1]; rfl
      | .pairing d L Y R pp, h1 =>
          by_cases h2 : n ≤ L.length
          · have : Disc.insTrace K (.pairing d L Y R pp) n =
                (Step.compL :: (Disc.insTrace K d n).1, (Disc.insTrace K d n).2) := by
              show (if n = 0 then _ else if _ then _ else if _ then _ else _) = _
              rw [if_neg h0, if_neg h1, if_pos h2]
            rw [this]
            show (if n = 0 then _ else if _ then _ else if _ then _ else _) = _
            rw [if_neg h0, if_neg h1, if_pos h2, Disc.insNew_eq_trace d n X]
            rfl
          · have : Disc.insTrace K (.pairing d L Y R pp) n =
                (Step.compL :: (Disc.insTrace K d (n + 2 * Y.length)).1,
                  (Disc.insTrace K d (n + 2 * Y.length)).2) := by
              show (if n = 0 then _ else if _ then _ else if _ then _ else _) = _
              rw [if_neg h0, if_neg h1, if_neg h2]
            rw [this]
            show (if n = 0 then _ else if _ then _ else if _ then _ else _) = _
            rw [if_neg h0, if_neg h1, if_neg h2, Disc.insNew_eq_trace d _ X]
            rfl
      | .bendFront p d Y, h1 =>
          have : Disc.insTrace K (.bendFront p d Y) n =
              (Step.compR :: Step.tens_l :: (Disc.insTrace K d n).1, (Disc.insTrace K d n).2) := by
            show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_neg h1]
          rw [this]
          show (if n = 0 then _ else if _ then _ else _) = _
          rw [if_neg h0, if_neg h1, Disc.insNew_eq_trace d n X]
          rfl

/-- The construction (C1) version of `Disc.insNew_eq_trace`. -/
theorem Body.insNew_eq_trace : ∀ (b : Body W A) (n : ℕ) (X : List W),
    Body.insNew K b n X = traceNew (Body.insTrace K b n)
  | .nil, n, X => rfl
  | .disc d r, n, X => by
      show (if _ then _ else _) = traceNew (if _ then _ else _)
      split_ifs
      · rw [Disc.insNew_eq_trace d n X]; rfl
      · rw [Body.insNew_eq_trace r _ X]; rfl
  | .leg w r, n, X => by
      show (if _ then _ else _) = traceNew (if _ then _ else _)
      split_ifs
      · rfl
      · rw [Body.insNew_eq_trace r _ X]; rfl
end

/-! ## The keys after the cups of the blocks of a string -/

variable (K) in
/-- **The traces of the insertions of the cups of the blocks** of a string (`Disc.insertCups`). -/
def cupTraces : Disc W A → ℕ → List (List W) → List (List Step × ℕ)
  | _, _, [] => []
  | d, n, X :: Xs => Disc.insTrace K d n :: cupTraces (d.insertCup K n X) (n + X.length) Xs

/-- **The keys after the insertions with the traces `ts`**, the block number `j` with the key `kf j`. -/
def insCupsK {κ : Type} : List (List Step × ℕ) → (ℕ → κ) → List (List Step × κ) → List (List Step × κ)
  | [], _, ks => ks
  | t :: ts, kf, ks => insCupsK ts (fun j => kf (j + 1)) ((traceNew t, kf 0) :: ks.map fun y => (traceApply t y.1, y.2))

/-- **The keys of the entries after the cups of the blocks** are computed from the traces of the insertions. -/
theorem geomKeys_insCupsE : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) (kf : ℕ → OccKey)
    (es : List (List Step × List W × OccKey)),
    (insCupsE K d n Xs kf es).map (fun e => (e.1, e.2.2)) =
      insCupsK (cupTraces K d n Xs) kf (es.map fun e => (e.1, e.2.2))
  | _, _, [], _, _ => rfl
  | d, n, X :: Xs, kf, es => by
      rw [insCupsE, cupTraces, insCupsK, geomKeys_insCupsE]
      congr 1
      simp only [insE, List.map_cons, List.map_map, Function.comp_def, Disc.insNew_eq_trace,
        Disc.insPos_eq_trace]

end SymPlGH.Paper.Section14Composite
