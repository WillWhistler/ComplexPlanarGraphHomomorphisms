module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScan

/-!
# Growth of the scan

Bounds on the states of the scan of `CompilerScan` after `j` steps: the lines are a prefix of the
initial lines, at most `j` done legs with edges of the walk, at most `1 + 2j` items with codes at
most `m + 2`, at most `j (3m + 6)` groups at positions at most the number of lines plus `m`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {W : Type}

/-- The position of a group. -/
def Group.pos : Group N W → ℕ
  | .guarded p _ => p
  | .plain p _ => p

/-- The first component of the code of an item. -/
def Item.rank : Item → ℕ
  | .leg _ => 0
  | .centre u => u + 1

/-- **One-sided growth** of a scan state: the lines shrink to a prefix, the done legs stay, at
most `dG` groups are added at positions at most the old focus, at most `dI` items are added and
the new items are legs. -/
structure ScanExt (st st' : ScanState N W) (dG dI : ℕ) : Prop where
  lines : st'.lines <+: st.lines
  done : st'.done = st.done
  groups : ∃ new, st'.groups = st.groups ++ new ∧ new.length ≤ dG ∧
    ∀ g ∈ new, g.pos ≤ st.lines.length + st.done.length
  itemsLen : st'.items.length ≤ st.items.length + dI
  items : ∀ it ∈ st'.items, it ∈ st.items ∨ it.rank = 0

/-- Every scan state extends itself with zero growth. -/
theorem ScanExt.refl (st : ScanState N W) : ScanExt st st 0 0 :=
  ⟨List.prefix_refl _, rfl, ⟨[], by simp, by simp, by simp⟩, by omega, fun it h => Or.inl h⟩

/-- Scan extensions compose, adding their growth bounds. -/
theorem ScanExt.trans {st st' st'' : ScanState N W} {a b c d : ℕ} (h : ScanExt st st' a b)
    (h' : ScanExt st' st'' c d) : ScanExt st st'' (a + c) (b + d) := by
  obtain ⟨l1, d1, ⟨n1, g1, n1l, n1p⟩, i1, i1v⟩ := h
  obtain ⟨l2, d2, ⟨n2, g2, n2l, n2p⟩, i2, i2v⟩ := h'
  have hl := l1.length_le
  refine ⟨l2.trans l1, d2.trans d1, ⟨n1 ++ n2, by rw [g2, g1, List.append_assoc], by simp; omega, ?_⟩,
    by omega, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact n1p g hg
    · have := n2p g hg; rw [d1] at this; omega
  · intro it hit
    rcases i2v it hit with h | h
    · exact i1v it h
    · exact Or.inr h

/-- Scan extensions persist under larger growth bounds. -/
theorem ScanExt.mono {st st' : ScanState N W} {a b c d : ℕ} (h : ScanExt st st' a b) (hac : a ≤ c)
    (hbd : b ≤ d) : ScanExt st st' c d := by
  obtain ⟨l1, d1, ⟨n1, g1, n1l, n1p⟩, i1, i1v⟩ := h
  exact ⟨l1, d1, ⟨n1, g1, by omega, n1p⟩, by omega, i1v⟩

/-- Bringing a line into focus extends the scan state by its done legs. -/
theorem bringLine_ext (st : ScanState N W) : ScanExt st st.bringLine st.done.length 0 := by
  unfold ScanState.bringLine
  split
  · exact ScanExt.refl st |>.mono (by omega) (by omega)
  · rename_i ℓ hℓ
    have hne : st.lines ≠ [] := by intro h; simp [h] at hℓ
    have hpos : 0 < st.lines.length := List.length_pos_iff.mpr hne
    refine ⟨List.dropLast_prefix _, rfl, ⟨_, rfl, by simp, ?_⟩, by simp, fun it h => Or.inl h⟩
    intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    have := (List.mem_zipIdx' hp).1
    simp only [Group.pos]
    omega

/-- Emitting groups before the focus extends the scan state. -/
theorem emit_ext (st : ScanState N W) (gs : List (Group N W)) (h : ∀ g ∈ gs, g.pos ≤ st.focus) :
    ScanExt st (st.emit gs) gs.length 0 :=
  ⟨List.prefix_refl _, rfl, ⟨gs, rfl, le_refl _, h⟩, by simp [ScanState.emit], fun it h => Or.inl h⟩

variable (hN : 0 < N) (steps : List WalkStep)

/-- Appending a guarded group after an extension extends the scan state. -/
theorem guarded_after_ext {st st' : ScanState N W} {a b : ℕ} (h : ScanExt st st' a b) (k : CompiledRole N W) :
    ScanExt st { st' with groups := st'.groups ++ [Group.guarded st'.focus k] } (a + 1) b := by
  obtain ⟨l1, d1, ⟨n1, g1, n1l, n1p⟩, i1, i1v⟩ := h
  have hl := l1.length_le
  refine ⟨l1, d1, ⟨n1 ++ [Group.guarded st'.focus k], by simp [g1], by simp; omega, ?_⟩, i1, i1v⟩
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact n1p g hg
  · simp only [List.mem_singleton] at hg
    subst hg
    simp only [Group.pos, ScanState.focus, d1]
    omega

/-- The first part of a centre event: the even weight when due. -/
def centreFirst (steps : List WalkStep) (u i : ℕ) (closing : Bool) (st : ScanState N W) : ScanState N W :=
  if EvenDue steps u i closing then
    let st' := st.bringLine
    { st' with groups := st'.groups ++ [Group.guarded st'.focus (.evenField (residue hN (degreeAt steps u)))] }
  else st

/-- Unfolding of a centre event of the scan. -/
theorem centreEvent_eq (steps : List WalkStep) (u i : ℕ) (closing : Bool) (st : ScanState N W) :
    centreEvent hN steps u i closing st =
      let st1 := centreFirst hN steps u i closing st
      if closing then { st1.emit [Group.guarded st1.focus .counit] with items := st1.items.tail }
      else if 2 ≤ legCount steps u - i then
        let o := outN steps (legPos steps u i)
        { st1.emit [Group.guarded st1.focus .copy, Group.guarded st1.focus (.cup o)] with
          items := Item.leg o :: Item.leg (!o) :: st1.items }
      else
        let o := outN steps (legPos steps u i)
        let st' := st1.bringLine
        { st' with
          items := Item.leg o :: st'.items.tail
          groups := st'.groups ++ [Group.guarded st'.focus (.oddField (residue hN (degreeAt steps u)) o)] } := rfl

/-- The first part of a centre event extends the scan state. -/
theorem centreFirst_ext (u i : ℕ) (closing : Bool) (st : ScanState N W) :
    ScanExt st (centreFirst hN steps u i closing st) (st.done.length + 1) 0 := by
  unfold centreFirst
  split_ifs
  · exact guarded_after_ext (bringLine_ext st) _
  · exact (ScanExt.refl st).mono (by omega) (by omega)

/-- A centre event extends the scan state. -/
theorem centreEvent_ext (u i : ℕ) (closing : Bool) (st : ScanState N W) :
    ScanExt st (centreEvent hN steps u i closing st) (2 * st.done.length + 3) 2 := by
  have h1 := centreFirst_ext hN steps u i closing st
  rw [centreEvent_eq]
  generalize centreFirst hN steps u i closing st = st1 at h1 ⊢
  have hd : st1.done = st.done := h1.done
  simp only
  split_ifs with hc h2
  · have := guarded_after_ext h1 CompiledRole.counit
    obtain ⟨l1, d1, g1, i1, i1v⟩ := this
    refine ⟨l1, d1, ?_, ?_, ?_⟩
    · obtain ⟨n, hn, hl, hp⟩ := g1
      exact ⟨n, by simpa [ScanState.emit] using hn, by omega, hp⟩
    · simp only [List.length_tail] at i1 ⊢; omega
    · intro it hit
      exact i1v it (List.mem_of_mem_tail hit)
  · have e := emit_ext st1 [Group.guarded st1.focus .copy, Group.guarded st1.focus (.cup
      (outN steps (legPos steps u i)))] (by simp [Group.pos])
    have := h1.trans e
    obtain ⟨l1, d1, ⟨n, hn, hl, hp⟩, i1, i1v⟩ := this
    refine ⟨l1, d1, ⟨n, hn, by simp at hl; omega, hp⟩, ?_, ?_⟩
    · simp only [List.length_cons]; simp [ScanState.emit] at i1; omega
    · intro it hit
      simp only [List.mem_cons] at hit
      rcases hit with rfl | rfl | hit
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact i1v it (by simpa [ScanState.emit] using hit)
  · have hb := bringLine_ext st1
    rw [hd] at hb
    have h2' := guarded_after_ext (h1.trans hb) (CompiledRole.oddField (residue hN (degreeAt steps u))
      (outN steps (legPos steps u i)))
    obtain ⟨l1, d1, ⟨n, hn, hl, hp⟩, i1, i1v⟩ := h2'
    refine ⟨l1, d1, ⟨n, hn, by omega, hp⟩, ?_, ?_⟩
    · simp only [List.length_cons, List.length_tail] at i1 ⊢; omega
    · intro it hit
      simp only [List.mem_cons] at hit
      rcases hit with rfl | hit
      · exact Or.inr rfl
      · exact i1v it (List.mem_of_mem_tail hit)

/-! ## The bounds along the scan -/

/-- **The bounds after `j` steps of the scan** started from the lines `target`. -/
structure ScanBnd (target : List (LineLetter N)) (j : ℕ) (st : ScanState N W) : Prop where
  lines : st.lines <+: target
  doneLen : st.done.length ≤ j
  doneVal : ∀ e ∈ st.done, ∃ k < steps.length, e.1 = edgeAt steps k
  itemsLen : st.items.length ≤ 1 + 3 * j
  itemsVal : ∀ it ∈ st.items, it.rank ≤ steps.length + 1
  groupsLen : st.groups.length ≤ j * (3 * steps.length + 8)
  groupsVal : ∀ g ∈ st.groups, g.pos ≤ target.length + steps.length

/-- The core bound of the scan. -/
theorem scanBnd_core {target : List (LineLetter N)} {j a b : ℕ} {st s : ScanState N W}
    (h : ScanBnd steps target j st) (hj : j < steps.length) (e : ScanExt st s a b) (ha : a ≤ 3 * j + 5)
    (fin : ScanState N W) (hl : fin.lines = s.lines) (hg : fin.groups = s.groups)
    (hdone : fin.done = s.done ∨ ∃ x, fin.done = s.done ++ [x] ∧ ∃ k < steps.length, x.1 = edgeAt steps k)
    (hil : fin.items.length ≤ st.items.length + 3)
    (hiv : ∀ it ∈ fin.items, it ∈ s.items ∨ it.rank ≤ steps.length + 1) :
    ScanBnd steps target (j + 1) fin := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h
  obtain ⟨l1, d1, ⟨n, hn, hnl, hnp⟩, i1, i1v⟩ := e
  have hlt := b1.length_le
  refine ⟨hl ▸ l1.trans b1, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · rcases hdone with hd | ⟨x, hd, -⟩ <;> simp [hd, d1] <;> omega
  · intro x hx
    rcases hdone with hd | ⟨y, hd, k, hk, hy⟩
    · rw [hd, d1] at hx; exact b3 x hx
    · rw [hd, d1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact b3 x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨k, hk, hy⟩
  · intro it hit
    rcases hiv it hit with h | h
    · rcases i1v it h with h | h
      · exact b5 it h
      · omega
    · exact h
  · rw [hg, hn, List.length_append]
    have : j * (3 * steps.length + 8) + (3 * j + 5) ≤ (j + 1) * (3 * steps.length + 8) := by nlinarith
    omega
  · intro g hg'
    rw [hg, hn] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact b7 g hg'
    · have := hnp g hg'; omega

/-- The child counter after `k` steps is at most `k + 1`. -/
theorem childAt_le (k : ℕ) : childAt steps k ≤ k + 1 := by
  unfold childAt
  have := List.length_filter_le (fun j => decide (tagAt steps j = 0)) (List.range k)
  simp only [List.length_range] at this
  omega

/-- A scan step preserves the scan bounds. -/
theorem scanStep_bnd {target : List (LineLetter N)} {j k : ℕ} {st : ScanState N W}
    (h : ScanBnd steps target j st) (hj : j < steps.length) (hk : k < steps.length) :
    ScanBnd steps target (j + 1) (scanStep hN steps st k) := by
  have hd := h.doneLen
  unfold scanStep
  simp only
  by_cases h1 : tagAt steps k = 1
  · simp only [h1, ↓reduceIte]
    by_cases h0 : degreeAt steps (vertexAt steps k) % 2 = 0
    · simp only [h0, ↓reduceIte]
      have e := centreEvent_ext hN steps (vertexAt steps k) 0 true st
      exact scanBnd_core steps h hj e (by omega) _ rfl rfl (Or.inl rfl) (by have := e.itemsLen; omega)
        (fun it hit => Or.inl hit)
    · simp only [h0, ↓reduceIte]
      exact scanBnd_core steps h hj (ScanExt.refl st) (by omega) _ rfl rfl (Or.inl rfl) (by omega)
        (fun it hit => Or.inl hit)
  · simp only [h1, ↓reduceIte]
    have e1 : ScanExt st (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) (2 * st.done.length + 3) 2 := by
      split_ifs
      · exact centreEvent_ext hN steps _ _ _ st
      · exact (ScanExt.refl st).mono (by omega) (by omega)
    generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = st1 at e1 ⊢
    have hd1 : st1.done = st.done := e1.done
    have eEdge : ScanExt st (st1.emit [Group.guarded st1.focus (.edge (outN steps k))]) (2 * st.done.length + 4) 2 :=
      (e1.trans (emit_ext st1 [Group.guarded st1.focus (.edge (outN steps k))] (by simp [Group.pos]))).mono
        (by simp) (by simp)
    by_cases h2 : tagAt steps k = 2
    · simp only [h2, ↓reduceIte]
      cases ho : outN steps k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact scanBnd_core steps h hj e1 (by omega) _ rfl rfl
          (Or.inr ⟨_, rfl, k, hk, rfl⟩) (by have := e1.itemsLen; simp at this ⊢; omega)
          (fun it hit => Or.inl (List.mem_of_mem_tail hit))
      · simp only [↓reduceIte]
        rw [ho] at eEdge
        exact scanBnd_core steps h hj eEdge (by omega) _ rfl rfl
          (Or.inr ⟨_, rfl, k, hk, rfl⟩) (by have := eEdge.itemsLen; simp at this ⊢; omega)
          (fun it hit => Or.inl (List.mem_of_mem_tail hit))
    simp only [h2, ↓reduceIte]
    by_cases hc : legCount steps (childAt steps k) = 0
    · simp only [hc, ↓reduceIte]
      set st2 := st1.emit [Group.guarded st1.focus (.edge (outN steps k))]
      have hd2 : st2.done = st.done := by simp [st2, ScanState.emit, hd1]
      have eb := bringLine_ext st2
      rw [hd2] at eb
      have e3 := guarded_after_ext ((eEdge.trans eb).mono (c := 3 * st.done.length + 4) (d := 2)
        (by omega) (by omega)) (CompiledRole.oddLeaf
        (residue hN (degreeAt steps (childAt steps k))) (outN steps k))
      exact scanBnd_core steps h hj e3 (by omega) _ rfl rfl (Or.inl rfl)
        (by have := e3.itemsLen; simp at this ⊢; omega)
        (fun it hit => Or.inl (List.mem_of_mem_tail hit))
    · simp only [hc, ↓reduceIte]
      set st2 := st1.emit [Group.guarded st1.focus (.edge (outN steps k))]
      have hd2 : st2.done = st.done := by simp [st2, ScanState.emit, hd1]
      have e3 : ScanExt st (st2.emit [Group.guarded st2.focus (.split (outN steps k))]) (2 * st.done.length + 5) 2 :=
        (eEdge.trans (emit_ext st2 [Group.guarded st2.focus (.split (outN steps k))] (by simp [Group.pos]))).mono
          (by simp) (by simp)
      have hc := childAt_le steps k
      refine scanBnd_core steps h hj e3 (by omega) _ rfl rfl (Or.inl rfl) ?_ ?_
      · have := eEdge.itemsLen
        simp [ScanState.emit, st2] at this ⊢
        omega
      · intro it hit
        simp only [List.mem_cons] at hit
        rcases hit with rfl | rfl | hit
        · exact Or.inr (by simp [Item.rank])
        · exact Or.inr (by simp [Item.rank]; omega)
        · exact Or.inl (by simpa [ScanState.emit, st2] using List.mem_of_mem_tail hit)

/-- The scan bounds are preserved by running further steps of the scan. -/
theorem scan_bnd {target : List (LineLetter N)} :
    ∀ (ks : List ℕ) (st : ScanState N W) (j : ℕ), ScanBnd steps target j st → j + ks.length ≤ steps.length →
      (∀ k ∈ ks, k < steps.length) → ScanBnd steps target (j + ks.length) (ks.foldl (scanStep hN steps) st)
  | [], _, _, h, _, _ => h
  | k :: ks, st, j, h, hl, hk => by
    simp only [List.length_cons] at hl
    have h1 := scanStep_bnd hN steps h (by omega) (hk k (List.mem_cons_self))
    have := scan_bnd ks _ (j + 1) h1 (by omega) (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
    simp only [List.foldl_cons, List.length_cons]
    rwa [show j + (ks.length + 1) = j + 1 + ks.length by omega]

/-- The initial scan state satisfies the scan bounds. -/
theorem scanBnd_init (target : List (LineLetter N)) :
    ScanBnd steps target 0 ({ lines := target, done := [], items := [Item.centre 0], groups := [] } : ScanState N W) :=
  ⟨List.prefix_refl _, by simp, by simp, by simp, by simp [Item.rank], by simp, by simp⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord
