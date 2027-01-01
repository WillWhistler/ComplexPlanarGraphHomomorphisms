module

public import SymPlGH.Paper.Walk.Chains

/-!
# The walk on the plane map: the three moves and the six insertions of a step

The three moves that keep a plane map plane (Section 51), on a two-permutation map
(`left` the rotation `σ`, `right`
the pairing `α`, faces the cycles of `σ α`, the corner after a dart `z` recorded by `σ z`).
The darts of an edge that is not yet drawn stand alone (`NewEdge`); a move draws it.

* `pendantMove T d e`: a pendant vertex at the corner after `d`, the dart `e` directly after
  `d` and the new vertex with the one dart `α e`;
* `chordMove T d d' e`: a chord between the corners after `d` and after `d'`, two different
  darts on one face, with `e` directly after `d` and `α e` directly after `d'`;
* `splitMove T f t j`: the split of the vertex with the rotation `(f, …, t, t⁺, …, f⁻)` into
  `(f, …, t, j)` and `(t⁺, …, f⁻, α j)`, joined by the new edge `{j, α j}`.

`Drawn T M`: the darts of `M` form a connected map, and the other darts are not yet drawn.
Each move keeps this (`drawn_pendantMove`, `drawn_chordMove`, `drawn_splitMove`).

`stage_moves`: under the hypotheses of a step, each of the six insertions of the step, in
order, is one of the three moves at the moment at which it is made: the split of the column
vertex; the edge from `r` to `c`, a chord, or at the first step a pendant vertex; the edge
from `r` to `c*` and the inserted equality from `r` to `a`, chords; the row `r'` with its edge
to `c*`, a pendant vertex; and its edge to `c`, a chord. After each of the six the map is
connected and plane. `walk_step_moves` is the same along the walk.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap

/-! ### The three moves -/

section Moves

variable {D : Type} [Fintype D] [DecidableEq D]

/-- An edge that is not yet drawn: its two darts `e` and `α e` are different and each stands
alone at its vertex. -/
structure NewEdge (T : PermutationSystem D) (e : D) : Prop where
  left : T.left e = e
  left' : T.left (T.right e) = T.right e
  right' : T.right (T.right e) = e
  ne : T.right e ≠ e

/-- **A pendant vertex at the corner after `d`**: the dart `e` directly after `d`; the new
vertex has the one dart `α e`. -/
def pendantMove (T : PermutationSystem D) (d e : D) : PermutationSystem D := join T d e

/-- **A chord between the corners after `d` and after `d'`**: the dart `e` directly after
`d` and the dart `α e` directly after `d'`. -/
def chordMove (T : PermutationSystem D) (d d' e : D) : PermutationSystem D :=
  join (join T d e) d' (T.right e)

/-- **The split of a vertex with the rotation `(f, …, t, t⁺, …, f⁻)`** into `(f, …, t, j)` and
`(t⁺, …, f⁻, α j)`, joined by the new edge `{j, α j}`; the second vertex is `(α j)` alone when
`f⁻ = t`. -/
def splitMove (T : PermutationSystem D) (f t j : D) : PermutationSystem D :=
  join (join (join T t j) j (T.right j))
    (if T.left.symm f = t then T.right j else T.left.symm f) j

/-- The conditions of a pendant vertex at the corner after a drawn dart `d`. -/
structure IsPendant (T : PermutationSystem D) (M : Set D) (d e : D) : Prop where
  new : NewEdge T e
  notMem : e ∉ M
  notMem' : T.right e ∉ M
  mem : d ∈ M

/-- The conditions of a chord between the corners after two different drawn darts `d`, `d'`
that lie on one face. -/
structure IsChord (T : PermutationSystem D) (M : Set D) (d d' e : D) : Prop where
  new : NewEdge T e
  notMem : e ∉ M
  notMem' : T.right e ∉ M
  mem : d ∈ M
  mem' : d' ∈ M
  ne : d ≠ d'
  face : (T.left * T.right).SameCycle (T.left d) (T.left d')

/-- The conditions of the split of a drawn vertex with the darts `f` and `t`. -/
structure IsSplit (T : PermutationSystem D) (M : Set D) (f t j : D) : Prop where
  new : NewEdge T j
  notMem : j ∉ M
  notMem' : T.right j ∉ M
  mem : f ∈ M
  mem' : t ∈ M
  vertex : T.left.SameCycle f t

/-- **The drawn part of a map**: the darts outside `M` are not yet drawn (each stands alone
at its vertex, and its partner is outside `M` too), and any two darts of `M` are connected. -/
structure Drawn (T : PermutationSystem D) (M : Set D) : Prop where
  out : ∀ z, z ∉ M → T.left z = z ∧ T.right z ∉ M
  conn : ∀ x ∈ M, ∀ y ∈ M, T.Connected x y

theorem Drawn.mem_right {T : PermutationSystem D} {M : Set D} (hD : Drawn T M)
    (hinv : Function.Involutive T.right) {z : D} (hz : z ∈ M) : T.right z ∈ M := by
  by_contra h
  have := (hD.out _ h).2
  rw [hinv z] at this
  exact this hz

theorem Drawn.mem_left {T : PermutationSystem D} {M : Set D} (hD : Drawn T M) {z : D}
    (hz : z ∈ M) : T.left z ∈ M := by
  by_contra h
  have e : T.left z = z := T.left.injective (hD.out _ h).1
  rw [e] at h
  exact h hz

theorem Drawn.mem_of_left {T : PermutationSystem D} {M : Set D} (hD : Drawn T M) {z : D}
    (hz : T.left z ∈ M) : z ∈ M := by
  by_contra h
  rw [(hD.out _ h).1] at hz
  exact h hz

/-- Paths of the old map from a drawn dart stay drawn and are paths of the new map, if every
rotation step of a drawn dart is a path of the new map. -/
theorem Drawn.connected_transfer {T T' : PermutationSystem D} {M : Set D} (hD : Drawn T M)
    (hinv : Function.Involutive T.right) (hright : T'.right = T.right)
    (hstep : ∀ z ∈ M, T'.Connected z (T.left z)) :
    ∀ a b, T.Connected a b → (a ∈ M ↔ b ∈ M) ∧ (a ∈ M → T'.Connected a b) := by
  intro a b h
  induction h with
  | rel x y hxy =>
    rcases hxy with hxy | hxy
    · change T.left x = y at hxy
      subst hxy
      exact ⟨⟨hD.mem_left, hD.mem_of_left⟩, fun hx => hstep x hx⟩
    · change T.right x = y at hxy
      subst hxy
      refine ⟨⟨hD.mem_right hinv, fun hy => ?_⟩, fun _ => ?_⟩
      · by_contra hx
        exact (hD.out _ hx).2 hy
      · exact ThreadConn.conn_of_right (S := T') (by rw [hright])
  | refl x => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.mpr hy)).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hx => (ih₁.2 hx).trans _ _ _ (ih₂.2 (ih₁.1.mp hx))⟩

/-- A move that keeps the pairing, turns every rotation step of a drawn dart into a path,
joins every newly drawn dart to a drawn one and leaves the rest undrawn keeps a drawn part. -/
theorem Drawn.of_steps {T T' : PermutationSystem D} {M M' : Set D} (hD : Drawn T M)
    (hinv : Function.Involutive T.right) (hright : T'.right = T.right)
    (hout : ∀ z, z ∉ M' → T'.left z = z ∧ T'.right z ∉ M')
    (hstep : ∀ z ∈ M, T'.Connected z (T.left z))
    (hnew : ∀ u ∈ M', ∃ z ∈ M, T'.Connected u z) : Drawn T' M' := by
  refine ⟨hout, fun x hx y hy => ?_⟩
  obtain ⟨a, ha, hxa⟩ := hnew x hx
  obtain ⟨b, hb, hyb⟩ := hnew y hy
  have hab := ((hD.connected_transfer hinv hright hstep a b (hD.conn a ha b hb)).2 ha)
  exact hxa.trans _ _ _ (hab.trans _ _ _ hyb.symm)

variable {T : PermutationSystem D} {M M' : Set D}

theorem NewEdge.ne_of_mem {e z : D} (hz : z ∈ M) (he : e ∉ M) : z ≠ e := fun h => he (h ▸ hz)

/-- The pairing of a drawn part after a move: outside the new drawn set, the partner stays
outside it. -/
theorem out_right {e : D} (hD : Drawn T M) (hinv : Function.Involutive T.right)
    (hM' : ∀ z, z ∈ M' ↔ z = e ∨ z = T.right e ∨ z ∈ M) {z : D} (hz : z ∉ M') :
    T.right z ∉ M' := by
  rw [hM'] at hz ⊢
  push Not at hz
  obtain ⟨h1, h2, h3⟩ := hz
  rintro (h | h | h)
  · exact h2 (by rw [← h, hinv z])
  · exact h1 (T.right.injective h)
  · exact (hD.out z h3).2 h

/-- **A pendant vertex keeps the drawn part connected.** -/
theorem drawn_pendantMove {d e : D} (hD : Drawn T M) (hinv : Function.Involutive T.right)
    (hP : IsPendant T M d e) (hM' : ∀ z, z ∈ M' ↔ z = e ∨ z = T.right e ∨ z ∈ M) :
    Drawn (pendantMove T d e) M' := by
  have hde : d ≠ e := NewEdge.ne_of_mem hP.mem hP.notMem
  have hde' : d ≠ T.right e := NewEdge.ne_of_mem hP.mem hP.notMem'
  have hR : (pendantMove T d e).right = T.right := rfl
  have hd : (pendantMove T d e).left d = e := by
    rw [pendantMove, join_left_apply_p, hP.new.left]
  have he : (pendantMove T d e).left e = T.left d := by rw [pendantMove, join_left_apply_q]
  have hsub : ∀ z, z ∈ M → z ∈ M' := fun z hz => (hM' z).mpr (.inr (.inr hz))
  refine hD.of_steps hinv hR (fun z hz => ⟨?_, by rw [hR]; exact out_right hD hinv hM' hz⟩)
    (fun z hz => ?_) (fun u hu => ?_)
  · rw [hM'] at hz
    push Not at hz
    obtain ⟨h1, -, h3⟩ := hz
    rw [pendantMove, join_left_apply_ne _ (fun (h : z = d) => h3 (h ▸ hP.mem)) h1]
    exact (hD.out z h3).1
  · by_cases hzd : z = d
    · subst hzd
      exact (ThreadConn.conn_of_left hd).trans _ _ _ (ThreadConn.conn_of_left he)
    · exact ThreadConn.conn_of_left (by
        rw [pendantMove, join_left_apply_ne _ hzd (NewEdge.ne_of_mem hz hP.notMem)])
  · rcases (hM' u).mp hu with rfl | rfl | h
    · exact ⟨d, hP.mem, (ThreadConn.conn_of_left hd).symm⟩
    · exact ⟨d, hP.mem, (ThreadConn.conn_of_right (by rw [hR, hP.new.right'])).trans _ _ _
        (ThreadConn.conn_of_left hd).symm⟩
    · exact ⟨u, h, .refl _⟩

/-- **A chord keeps the drawn part connected.** -/
theorem drawn_chordMove {d d' e : D} (hD : Drawn T M) (hinv : Function.Involutive T.right)
    (hC : IsChord T M d d' e) (hM' : ∀ z, z ∈ M' ↔ z = e ∨ z = T.right e ∨ z ∈ M) :
    Drawn (chordMove T d d' e) M' := by
  set e' := T.right e
  have hde : d ≠ e := NewEdge.ne_of_mem hC.mem hC.notMem
  have hde' : d ≠ e' := NewEdge.ne_of_mem hC.mem hC.notMem'
  have hd'e : d' ≠ e := NewEdge.ne_of_mem hC.mem' hC.notMem
  have hd'e' : d' ≠ e' := NewEdge.ne_of_mem hC.mem' hC.notMem'
  have hee' : e ≠ e' := hC.new.ne.symm
  have hR : (chordMove T d d' e).right = T.right := rfl
  have h1e' : (join T d e).left e' = e' := by
    rw [join_left_apply_ne _ hde'.symm hee'.symm]; exact hC.new.left'
  have hd : (chordMove T d d' e).left d = e := by
    rw [chordMove, join_left_apply_ne _ hC.ne hde', join_left_apply_p, hC.new.left]
  have he : (chordMove T d d' e).left e = T.left d := by
    rw [chordMove, join_left_apply_ne _ hd'e.symm hee', join_left_apply_q]
  have hd' : (chordMove T d d' e).left d' = e' := by
    rw [chordMove, join_left_apply_p, h1e']
  have he' : (chordMove T d d' e).left e' = T.left d' := by
    rw [chordMove, join_left_apply_q, join_left_apply_ne _ (Ne.symm hC.ne).symm.symm hd'e]
  refine hD.of_steps hinv hR (fun z hz => ⟨?_, by rw [hR]; exact out_right hD hinv hM' hz⟩)
    (fun z hz => ?_) (fun u hu => ?_)
  · rw [hM'] at hz
    push Not at hz
    obtain ⟨h1, h2, h3⟩ := hz
    rw [chordMove, join_left_apply_ne _ (fun (h : z = d') => h3 (h ▸ hC.mem')) h2,
      join_left_apply_ne _ (fun (h : z = d) => h3 (h ▸ hC.mem)) h1]
    exact (hD.out z h3).1
  · have hze := NewEdge.ne_of_mem hz hC.notMem
    have hze' := NewEdge.ne_of_mem hz hC.notMem'
    by_cases hzd : z = d
    · subst hzd
      exact (ThreadConn.conn_of_left hd).trans _ _ _ (ThreadConn.conn_of_left he)
    by_cases hzd' : z = d'
    · subst hzd'
      exact (ThreadConn.conn_of_left hd').trans _ _ _ (ThreadConn.conn_of_left he')
    · exact ThreadConn.conn_of_left (by
        rw [chordMove, join_left_apply_ne _ hzd' hze', join_left_apply_ne _ hzd hze])
  · rcases (hM' u).mp hu with rfl | rfl | h
    · exact ⟨d, hC.mem, (ThreadConn.conn_of_left hd).symm⟩
    · exact ⟨d', hC.mem', (ThreadConn.conn_of_left hd').symm⟩
    · exact ⟨u, h, .refl _⟩

/-- **A split keeps the drawn part connected.** -/
theorem drawn_splitMove {f t j : D} (hD : Drawn T M) (hinv : Function.Involutive T.right)
    (hS : IsSplit T M f t j) (hM' : ∀ z, z ∈ M' ↔ z = j ∨ z = T.right j ∨ z ∈ M) :
    Drawn (splitMove T f t j) M' := by
  set j' := T.right j
  set x₀ := T.left.symm f
  have hx₀ : T.left x₀ = f := by simp [x₀]
  have hx₀M : x₀ ∈ M := hD.mem_of_left (by rw [hx₀]; exact hS.mem)
  have htj := NewEdge.ne_of_mem hS.mem' hS.notMem
  have htj' := NewEdge.ne_of_mem hS.mem' hS.notMem'
  have hxj := NewEdge.ne_of_mem hx₀M hS.notMem
  have hxj' := NewEdge.ne_of_mem hx₀M hS.notMem'
  have hjj' : j ≠ j' := hS.new.ne.symm
  have hR : (splitMove T f t j).right = T.right := rfl
  -- the rotation after the first two joins
  set T₂ := join (join T t j) j j' with hT₂
  have h2t : T₂.left t = j := by
    rw [hT₂, join_left_apply_ne _ htj htj', join_left_apply_p, hS.new.left]
  have h2j : T₂.left j = j' := by
    rw [hT₂, join_left_apply_p, join_left_apply_ne _ htj'.symm hjj'.symm, hS.new.left']
  have h2j' : T₂.left j' = T.left t := by
    rw [hT₂, join_left_apply_q, join_left_apply_q]
  have h2z : ∀ z, z ≠ t → z ≠ j → z ≠ j' → T₂.left z = T.left z := fun z h1 h2 h3 => by
    rw [hT₂, join_left_apply_ne _ h2 h3, join_left_apply_ne _ h1 h2]
  have hdef : splitMove T f t j = join T₂ (if x₀ = t then j' else x₀) j := rfl
  have hstep : ∀ z ∈ M, (splitMove T f t j).Connected z (T.left z) := by
    intro z hz
    have hzj := NewEdge.ne_of_mem hz hS.notMem
    have hzj' := NewEdge.ne_of_mem hz hS.notMem'
    by_cases hc : x₀ = t
    · have e1 : (splitMove T f t j).left j = T.left t := by
        rw [hdef, ite_eq_left hc, join_left_apply_q, h2j']
      have e2 : (splitMove T f t j).left t = j := by
        rw [hdef, ite_eq_left hc, join_left_apply_ne _ htj' htj, h2t]
      by_cases hzt : z = t
      · subst hzt
        exact (ThreadConn.conn_of_left e2).trans _ _ _ (ThreadConn.conn_of_left e1)
      · exact ThreadConn.conn_of_left (by
          rw [hdef, ite_eq_left hc, join_left_apply_ne _ hzj' hzj, h2z z hzt hzj hzj'])
    · have e1 : (splitMove T f t j).left x₀ = j' := by
        rw [hdef, ite_eq_right hc, join_left_apply_p, h2j]
      have e2 : (splitMove T f t j).left j = f := by
        rw [hdef, ite_eq_right hc, join_left_apply_q, h2z x₀ hc hxj hxj', hx₀]
      have e3 : (splitMove T f t j).left t = j := by
        rw [hdef, ite_eq_right hc, join_left_apply_ne _ (Ne.symm hc) htj, h2t]
      have e4 : (splitMove T f t j).left j' = T.left t := by
        rw [hdef, ite_eq_right hc, join_left_apply_ne _ hxj'.symm hjj'.symm, h2j']
      have rj : (splitMove T f t j).Connected j j' := ThreadConn.conn_of_right rfl
      by_cases hzt : z = t
      · subst hzt
        exact (ThreadConn.conn_of_left e3).trans _ _ _ (rj.trans _ _ _ (ThreadConn.conn_of_left e4))
      by_cases hzx : z = x₀
      · subst hzx
        rw [hx₀]
        exact (ThreadConn.conn_of_left e1).trans _ _ _ (rj.symm.trans _ _ _
          (ThreadConn.conn_of_left e2))
      · exact ThreadConn.conn_of_left (by
          rw [hdef, ite_eq_right hc, join_left_apply_ne _ hzx hzj, h2z z hzt hzj hzj'])
  have htJ : (splitMove T f t j).Connected t j := by
    by_cases hc : x₀ = t
    · exact ThreadConn.conn_of_left (by
        rw [hdef, ite_eq_left hc, join_left_apply_ne _ htj' htj, h2t])
    · exact ThreadConn.conn_of_left (by
        rw [hdef, ite_eq_right hc, join_left_apply_ne _ (Ne.symm hc) htj, h2t])
  refine hD.of_steps hinv hR (fun z hz => ⟨?_, by rw [hR]; exact out_right hD hinv hM' hz⟩)
    hstep (fun u hu => ?_)
  · rw [hM'] at hz
    push Not at hz
    obtain ⟨h1, h2, h3⟩ := hz
    have hzt : z ≠ t := fun h => h3 (h ▸ hS.mem')
    have hzx : z ≠ x₀ := fun h => h3 (h ▸ hx₀M)
    have hzi : z ≠ (if x₀ = t then j' else x₀) := by split_ifs <;> assumption
    rw [hdef, join_left_apply_ne _ hzi h1, h2z z hzt h1 h2]
    exact (hD.out z h3).1
  · rcases (hM' u).mp hu with rfl | rfl | h
    · exact ⟨t, hS.mem', htJ.symm⟩
    · exact ⟨t, hS.mem', (ThreadConn.conn_of_right (by rw [hR]; exact hS.new.right')).trans _ _ _
        htJ.symm⟩
    · exact ⟨u, h, .refl _⟩

end Moves

/-! ### The six insertions of a step -/

section Stage

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The darts drawn after the first `k` insertions of a step: the old darts and the darts of
the first `k` new edges. -/
def drawnUpTo (k : ℕ) : Set (α ⊕ (Fin 6 × Bool)) := {z | Sum.elim (fun _ => True) (fun p => p.1.val < k) z}

@[simp] theorem inl_mem_drawnUpTo (k : ℕ) (z : α) : (Sum.inl z : α ⊕ (Fin 6 × Bool)) ∈ drawnUpTo k :=
  trivial

@[simp] theorem nd_mem_drawnUpTo (k : ℕ) (i : Fin 6) (s : Bool) :
    (nd i s : α ⊕ (Fin 6 × Bool)) ∈ drawnUpTo k ↔ i.val < k := Iff.rfl

theorem mem_drawnUpTo_succ {k : ℕ} (hk : k < 6) (z : α ⊕ (Fin 6 × Bool)) :
    z ∈ drawnUpTo (k + 1) ↔ z = nd ⟨k, hk⟩ true ∨ z = nd ⟨k, hk⟩ false ∨ z ∈ drawnUpTo k := by
  rcases z with z | ⟨i, s⟩
  · simp
  · simp only [nd_mem_drawnUpTo, nd, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact .inr (.inr h)
      · cases s
        · exact .inr (.inl ⟨Fin.ext h, rfl⟩)
        · exact .inl ⟨Fin.ext h, rfl⟩
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | h)
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_of_lt h

theorem withNew_left_symm_inl (S : PermutationSystem α) (z : α) :
    (withNew S).left.symm (.inl z) = .inl (S.left.symm z) := by
  rw [Equiv.symm_apply_eq]
  simp

variable {S : PermutationSystem α} {d : α} {bm : Option α}

theorem newEdge_nd {T : PermutationSystem (α ⊕ (Fin 6 × Bool))} (hR : T.right = (withNew S).right)
    {i : Fin 6} {s : Bool} (h1 : T.left (nd i s) = nd i s) (h2 : T.left (nd i (!s)) = nd i (!s)) :
    NewEdge T (nd i s) := by
  have r : T.right (nd i s) = nd i (!s) := by rw [hR, withNew_right_inr]
  refine ⟨h1, by rw [r]; exact h2, by rw [r, hR, withNew_right_inr, Bool.not_not], ?_⟩
  rw [r]
  simp [nd]

/-- The old map with the six new edges not yet drawn: its drawn part is the old map. -/
theorem drawn_withNew (hc : ThreadConn.Conn S) : Drawn (withNew S) (drawnUpTo 0) := by
  refine ⟨fun z hz => ?_, fun x hx y hy => ?_⟩
  · rcases z with z | ⟨i, s⟩
    · exact absurd (inl_mem_drawnUpTo 0 z) hz
    · refine ⟨rfl, ?_⟩
      rw [withNew_right_inr, nd_mem_drawnUpTo]
      exact Nat.not_lt_zero _
  · rcases x with a | ⟨i, s⟩
    swap
    · exact absurd hx (Nat.not_lt_zero _)
    rcases y with b | ⟨i, s⟩
    swap
    · exact absurd hy (Nat.not_lt_zero _)
    have key : ∀ a b, S.Connected a b → (withNew S).Connected (.inl a) (.inl b) := by
      intro a b h
      induction h with
      | rel x y hxy =>
        rcases hxy with hxy | hxy
        · exact ThreadConn.conn_of_left (by
            change S.left x = y at hxy
            rw [withNew_left_inl, hxy])
        · exact ThreadConn.conn_of_right (by
            change S.right x = y at hxy
            rw [withNew_right_inl, hxy])
      | refl => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    exact key a b (hc a b)

theorem st3_eq_splitMove :
    st3 S d = splitMove (withNew S) (.inl (fOf S d)) (.inl (tOf S d)) (nd 0 true) := by
  unfold splitMove st3 st2 st1
  rw [withNew_right_inr, withNew_left_symm_inl]
  simp only [xs, xOf, Sum.inl.injEq, Bool.not_true]
  rfl

theorem st5_eq_pendantMove (hb : bm = none) :
    st5 S d bm = pendantMove (st3 S d) (nd 0 false) (nd 1 false) := by
  subst hb; rfl

theorem st5_eq_chordMove {b0 : α} (hb : bm = some b0) :
    st5 S d bm = chordMove (st3 S d) (.inl b0) (nd 0 false) (nd 1 true) := by
  subst hb
  rw [chordMove, st_right3, withNew_right_inr]
  rfl

theorem st7_eq_chordMove :
    st7 S d bm = chordMove (st5 S d bm) (nd 1 true) (.inl (tOf S d)) (nd 2 true) := by
  rw [chordMove, st_right5, withNew_right_inr]
  rfl

theorem st9_eq_chordMove :
    st9 S d bm = chordMove (st7 S d bm) (nd 2 true) (.inl d) (nd 3 true) := by
  rw [chordMove, st_right7, withNew_right_inr]
  rfl

theorem st10_eq_pendantMove : st10 S d bm = pendantMove (st9 S d bm) (nd 0 true) (nd 4 false) :=
  rfl

theorem stage_eq_chordMove :
    stage S d bm = chordMove (st10 S d bm) (nd 4 true) (xs' S d) (nd 5 true) := by
  rw [chordMove, st_right10, withNew_right_inr]
  rfl

theorem xs'_mem_drawnUpTo (k : ℕ) (hk : 1 < k) : xs' S d ∈ drawnUpTo k := by
  unfold xs'
  split_ifs
  · exact (nd_mem_drawnUpTo k 1 false).mpr hk
  · exact inl_mem_drawnUpTo k _

theorem mem_drawnUpTo_succ' {k : ℕ} (hk : k < 6) (s : Bool) (z : α ⊕ (Fin 6 × Bool)) :
    z ∈ drawnUpTo (k + 1) ↔ z = nd ⟨k, hk⟩ s ∨ z = nd ⟨k, hk⟩ (!s) ∨ z ∈ drawnUpTo k := by
  rw [mem_drawnUpTo_succ hk]
  cases s
  · simp only [Bool.not_false]; tauto
  · simp only [Bool.not_true]

/-- **The six insertions of a step are the three moves.** Under the hypotheses of a step at
the landing dart `d`, with `t = α (σ d)` at the column vertex `c` and `f = σ⁻¹ t`:

1. the split of `c` (the new column vertex `c*` receives `f` and `t`, the inserted equality
   `{j, j'}` joins `c*` and `c`) is the split of a vertex;
2. the edge from the last row `r` of the thread to `c` (`b` after `b₋`, `B` after `j'`) is a
   chord between two corners of one face, and at the first step, where `r` is new, a pendant
   vertex at the corner after `j'`;
3. the edge from `r` to `c*` (`u` after `b`, `U` after `t`) and
4. the inserted equality from `r` to `a` (`o` after `u`, `o'` after `d`) are chords between
   two corners of one face;
5. the row `r'` with its edge to `c*` (`U'` after `j`) is a pendant vertex;
6. its edge to `c` (`b'` after `u'`, `B'` after the dart before `j'`) is a chord between two
   corners of one face.

After each of the six the drawn part of the map (the old darts and the darts of the edges
inserted so far) is connected, and the map is plane. -/
def StageMoves (S : PermutationSystem α) (d : α) (bm : Option α) : Prop :=
    (st3 S d = splitMove (withNew S) (.inl (fOf S d)) (.inl (tOf S d)) (nd 0 true) ∧
      IsSplit (withNew S) (drawnUpTo 0) (.inl (fOf S d)) (.inl (tOf S d)) (nd 0 true) ∧
      Drawn (st3 S d) (drawnUpTo 1) ∧ (st3 S d).planarEulerMeasure = 0) ∧
    ((bm = none → st5 S d bm = pendantMove (st3 S d) (nd 0 false) (nd 1 false) ∧
        IsPendant (st3 S d) (drawnUpTo 1) (nd 0 false) (nd 1 false)) ∧
      (∀ b0, bm = some b0 → st5 S d bm = chordMove (st3 S d) (.inl b0) (nd 0 false) (nd 1 true) ∧
        IsChord (st3 S d) (drawnUpTo 1) (.inl b0) (nd 0 false) (nd 1 true)) ∧
      Drawn (st5 S d bm) (drawnUpTo 2) ∧ (st5 S d bm).planarEulerMeasure = 0) ∧
    (st7 S d bm = chordMove (st5 S d bm) (nd 1 true) (.inl (tOf S d)) (nd 2 true) ∧
      IsChord (st5 S d bm) (drawnUpTo 2) (nd 1 true) (.inl (tOf S d)) (nd 2 true) ∧
      Drawn (st7 S d bm) (drawnUpTo 3) ∧ (st7 S d bm).planarEulerMeasure = 0) ∧
    (st9 S d bm = chordMove (st7 S d bm) (nd 2 true) (.inl d) (nd 3 true) ∧
      IsChord (st7 S d bm) (drawnUpTo 3) (nd 2 true) (.inl d) (nd 3 true) ∧
      Drawn (st9 S d bm) (drawnUpTo 4) ∧ (st9 S d bm).planarEulerMeasure = 0) ∧
    (st10 S d bm = pendantMove (st9 S d bm) (nd 0 true) (nd 4 false) ∧
      IsPendant (st9 S d bm) (drawnUpTo 4) (nd 0 true) (nd 4 false) ∧
      Drawn (st10 S d bm) (drawnUpTo 5) ∧ (st10 S d bm).planarEulerMeasure = 0) ∧
    (stage S d bm = chordMove (st10 S d bm) (nd 4 true) (xs' S d) (nd 5 true) ∧
      IsChord (st10 S d bm) (drawnUpTo 5) (nd 4 true) (xs' S d) (nd 5 true) ∧
      Drawn (stage S d bm) (drawnUpTo 6) ∧ (stage S d bm).planarEulerMeasure = 0)

/-- The six insertions of a step are the three moves, and the map is connected and plane
after each (`StageMoves`). -/
theorem stage_moves (h : StageHyp S d bm) (hc : ThreadConn.Conn S) : StageMoves S d bm := by
  have hinv0 := withNew_involutive S h.inv
  have inv3 : Function.Involutive (st3 S d).right := by rw [st_right3]; exact hinv0
  have inv5 : Function.Involutive (st5 S d bm).right := by rw [st_right5]; exact hinv0
  have inv7 : Function.Involutive (st7 S d bm).right := by rw [st_right7]; exact hinv0
  have inv9 : Function.Involutive (st9 S d bm).right := by rw [st_right9]; exact hinv0
  have inv10 : Function.Involutive (st10 S d bm).right := by rw [st_right10]; exact hinv0
  have rnd : ∀ (T : PermutationSystem (α ⊕ (Fin 6 × Bool))), T.right = (withNew S).right →
      ∀ (i : Fin 6) (s : Bool), T.right (nd i s) = nd i (!s) := fun T hR i s => by
    rw [hR, withNew_right_inr]
  -- line 1
  have S1 : IsSplit (withNew S) (drawnUpTo 0) (.inl (fOf S d)) (.inl (tOf S d)) (nd 0 true) :=
    ⟨newEdge_nd rfl rfl rfl, by simp, by rw [withNew_right_inr]; simp, by simp, by simp,
      sameCycle_of_apply (by rw [withNew_left_inl, left_fOf])⟩
  have D1 : Drawn (st3 S d) (drawnUpTo 1) := by
    rw [st3_eq_splitMove]
    refine drawn_splitMove (drawn_withNew hc) hinv0 S1 fun z => ?_
    rw [withNew_right_inr]
    exact mem_drawnUpTo_succ' (k := 0) (by decide) true z
  -- line 2
  have N2 : ∀ s, NewEdge (st3 S d) (nd 1 s) := fun s =>
    newEdge_nd (st_right3 S d) (st3_left_new 1 s (by decide)) (st3_left_new 1 (!s) (by decide))
  have P2 : bm = none → IsPendant (st3 S d) (drawnUpTo 1) (nd 0 false) (nd 1 false) := fun _ =>
    ⟨N2 false, by simp, by rw [rnd _ (st_right3 S d)]; simp, by simp⟩
  have C2 : ∀ b0, bm = some b0 →
      IsChord (st3 S d) (drawnUpTo 1) (.inl b0) (nd 0 false) (nd 1 true) := by
    intro b0 hb
    obtain ⟨-, -, hH⟩ := h.last b0 hb
    refine ⟨N2 true, by simp, by rw [rnd _ (st_right3 S d)]; simp, by simp, by simp, by simp, ?_⟩
    have hH3 := face_st3 (face_st2 (face_st1 (d := d) hH))
    have e0 : (st3 S d).left (.inl b0) = .inl (S.left b0) :=
      st3_left_inl (h.b_ne_t hb) (h.b_ne_x hb)
    have e1 : ((st3 S d).left * (st3 S d).right) (.inl (S.left d)) = nd 0 true := by
      rw [Equiv.Perm.mul_apply, st_right3, withNew_right_inl]
      exact st3_left_t
    have e2 : ((st3 S d).left * (st3 S d).right) (nd 0 true) = (st3 S d).left (nd 0 false) := by
      rw [Equiv.Perm.mul_apply, st_right3, withNew_right_inr]; rfl
    rw [e0]
    exact hH3.symm.trans ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2))
  have D2 : Drawn (st5 S d bm) (drawnUpTo 2) := by
    cases hb : bm with
    | none =>
      rw [st5_eq_pendantMove rfl]
      refine drawn_pendantMove D1 inv3 (P2 hb) fun z => ?_
      rw [rnd _ (st_right3 S d)]
      exact mem_drawnUpTo_succ' (k := 1) (by decide) false z
    | some b0 =>
      rw [st5_eq_chordMove rfl]
      refine drawn_chordMove D1 inv3 (C2 b0 hb) fun z => ?_
      rw [rnd _ (st_right3 S d)]
      exact mem_drawnUpTo_succ' (k := 1) (by decide) true z
  -- line 3
  have C3 : IsChord (st5 S d bm) (drawnUpTo 2) (nd 1 true) (.inl (tOf S d)) (nd 2 true) := by
    refine ⟨newEdge_nd (st_right5 S d bm) (st5_left_new 2 true (by decide) (by decide))
      (st5_left_new 2 false (by decide) (by decide)), by simp,
      by rw [rnd _ (st_right5 S d bm)]; simp, by simp, by simp, by simp, ?_⟩
    have et : (st5 S d bm).left (.inl (tOf S d)) = nd 0 true := by
      rw [st5, join_left_apply_ne _ (by simp) (by simp)]; exact st4_left_t h
    have e1 : ((st5 S d bm).left * (st5 S d bm).right) (nd 0 true) = nd 1 false := by
      rw [Equiv.Perm.mul_apply, st_right5, withNew_right_inr]
      show (st5 S d bm).left (nd 0 false) = _
      rw [st5, join_left_apply_p]
      exact st4_left_B
    have e2 : ((st5 S d bm).left * (st5 S d bm).right) (nd 1 false) = (st5 S d bm).left (nd 1 true) := by
      rw [Equiv.Perm.mul_apply, st_right5, withNew_right_inr]; rfl
    rw [et]
    exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).symm
  have D3 : Drawn (st7 S d bm) (drawnUpTo 3) := by
    rw [st7_eq_chordMove]
    refine drawn_chordMove D2 inv5 C3 fun z => ?_
    rw [rnd _ (st_right5 S d bm)]
    exact mem_drawnUpTo_succ' (k := 2) (by decide) true z
  -- line 4
  have C4 : IsChord (st7 S d bm) (drawnUpTo 3) (nd 2 true) (.inl d) (nd 3 true) := by
    refine ⟨newEdge_nd (st_right7 S d bm) (st7_left_new 3 true (by decide) (by decide) (by decide))
      (st7_left_new 3 false (by decide) (by decide) (by decide)), by simp,
      by rw [rnd _ (st_right7 S d bm)]; simp, by simp, by simp, by simp, ?_⟩
    have ed : (st7 S d bm).left (.inl d) = .inl (S.left d) := by
      have := st8_left_d h
      rwa [st8, join_left_apply_ne _ (by simp) (by simp)] at this
    have e1 : ((st7 S d bm).left * (st7 S d bm).right) (.inl (S.left d)) = nd 2 false := by
      rw [Equiv.Perm.mul_apply, st_right7, withNew_right_inl]
      show (st7 S d bm).left (.inl (tOf S d)) = _
      rw [st7, join_left_apply_p]
      exact st6_left_A
    have e2 : ((st7 S d bm).left * (st7 S d bm).right) (nd 2 false) = (st7 S d bm).left (nd 2 true) := by
      rw [Equiv.Perm.mul_apply, st_right7, withNew_right_inr]; rfl
    rw [ed]
    exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).symm
  have D4 : Drawn (st9 S d bm) (drawnUpTo 4) := by
    rw [st9_eq_chordMove]
    refine drawn_chordMove D3 inv7 C4 fun z => ?_
    rw [rnd _ (st_right7 S d bm)]
    exact mem_drawnUpTo_succ' (k := 3) (by decide) true z
  -- line 5
  have P5 : IsPendant (st9 S d bm) (drawnUpTo 4) (nd 0 true) (nd 4 false) :=
    ⟨newEdge_nd (st_right9 S d bm)
      (st9_left_new 4 false (by decide) (by decide) (by decide) (by decide))
      (st9_left_new 4 true (by decide) (by decide) (by decide) (by decide)), by simp,
      by rw [rnd _ (st_right9 S d bm)]; simp, by simp⟩
  have D5 : Drawn (st10 S d bm) (drawnUpTo 5) := by
    rw [st10_eq_pendantMove]
    refine drawn_pendantMove D4 inv9 P5 fun z => ?_
    rw [rnd _ (st_right9 S d bm)]
    exact mem_drawnUpTo_succ' (k := 4) (by decide) false z
  -- line 6
  have C6 : IsChord (st10 S d bm) (drawnUpTo 5) (nd 4 true) (xs' S d) (nd 5 true) := by
    refine ⟨newEdge_nd (st_right10 S d bm)
      (st10_left_new 5 true (by decide) (by decide) (by decide) (by decide) (by decide))
      (st10_left_new 5 false (by decide) (by decide) (by decide) (by decide) (by decide)), by simp,
      by rw [rnd _ (st_right10 S d bm)]; simp, by simp, xs'_mem_drawnUpTo 5 (by decide),
      by unfold xs'; split_ifs <;> simp, ?_⟩
    have eu : (st10 S d bm).left (nd 4 true) = nd 4 true := by
      rw [st10, join_left_apply_ne _ (by simp) (by simp)]
      exact st9_left_new 4 true (by decide) (by decide) (by decide) (by decide)
    have ex : (st10 S d bm).left (xs' S d) = nd 0 false := by
      have := st11_left_xs' h
      rwa [st11, join_left_apply_ne _ (by unfold xs'; split_ifs <;> simp)
        (by unfold xs'; split_ifs <;> simp)] at this
    have e1 : ((st10 S d bm).left * (st10 S d bm).right) (nd 0 false) = nd 4 false := by
      rw [Equiv.Perm.mul_apply, st_right10, withNew_right_inr]
      show (st10 S d bm).left (nd 0 true) = _
      rw [st10, join_left_apply_p]
      exact st9_left_new 4 false (by decide) (by decide) (by decide) (by decide)
    have e2 : ((st10 S d bm).left * (st10 S d bm).right) (nd 4 false) = nd 4 true := by
      rw [Equiv.Perm.mul_apply, st_right10, withNew_right_inr]
      exact eu
    rw [eu, ex]
    exact ((sameCycle_of_apply e1).trans (sameCycle_of_apply e2)).symm
  have D6 : Drawn (stage S d bm) (drawnUpTo 6) := by
    rw [stage_eq_chordMove]
    refine drawn_chordMove D5 inv10 C6 fun z => ?_
    rw [rnd _ (st_right10 S d bm)]
    exact mem_drawnUpTo_succ' (k := 5) (by decide) true z
  unfold StageMoves
  refine ⟨⟨st3_eq_splitMove, S1, D1, st3_plane h.plane0 h.inv h.fix h.ft⟩,
    ⟨fun hb => ⟨st5_eq_pendantMove hb, P2 hb⟩, fun b0 hb => ⟨st5_eq_chordMove hb, C2 b0 hb⟩, D2,
      st5_plane h⟩,
    ⟨st7_eq_chordMove, C3, D3, st7_plane h⟩, ⟨st9_eq_chordMove, C4, D4, st9_plane h⟩,
    ⟨st10_eq_pendantMove, P5, D5, st10_plane h⟩, ⟨stage_eq_chordMove, C6, D6, stage_plane h⟩⟩

end Stage

end SymPlGH.Paper.Walk
