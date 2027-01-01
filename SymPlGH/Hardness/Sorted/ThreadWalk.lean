module

public import SymPlGH.Hardness.Sorted.ThreadStage

/-!
# Thread: the corner walk

Theorem 29.2, on a two-permutation map (`σ = left`,
`α = right`). The walk follows the list of its future landing darts
`d :: R`: consecutive darts `w, w'` are joined by the transition across the
column corner `(α w', α (σ w))` (`Trans`: `σ (α w') = α (σ w)`). A pass at a
column with one dart drops `d`; a stage (`ThreadMap.stage`) drops `d` and
inserts the new row darts `a'` and `b` into the transitions through the
corners next to the corner of the stage (Lemma 29.3).

The weight of a transition is `1` when the two darts of its corner have one
origin (a matched pair of an empty part, or a column with one dart) and `3`
otherwise; a stage lowers the total weight (Lemma 29.4).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadWalk

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap

/-! ### Lists of consecutive pairs -/

section Pairs

variable {γ δ : Type}

/-- The consecutive pairs of a list. -/
def pairs : List γ → List (γ × γ)
  | w :: w' :: r => (w, w') :: pairs (w' :: r)
  | _ => []

/-- The empty list has no consecutive pairs. -/
@[simp] theorem pairs_nil : pairs ([] : List γ) = [] := rfl
/-- A one-element list has no consecutive pairs. -/
@[simp] theorem pairs_single (w : γ) : pairs [w] = [] := rfl
/-- The consecutive pairs of `w :: w' :: r` are `(w, w')` followed by those of `w' :: r`. -/
@[simp] theorem pairs_cons_cons (w w' : γ) (r : List γ) :
    pairs (w :: w' :: r) = (w, w') :: pairs (w' :: r) := rfl

/-- The consecutive pairs of `l ++ b :: r` split at `b`. -/
theorem pairs_append (l : List γ) (b : γ) (r : List γ) :
    pairs (l ++ b :: r) = pairs (l ++ [b]) ++ pairs (b :: r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons a' l => simp only [List.cons_append, pairs_cons_cons] at ih ⊢; rw [ih]

/-- Insert a list after every dart but the last. -/
def expandAll (emb : γ → δ) (ins : γ → List δ) : List γ → List δ
  | [] => []
  | [w] => [emb w]
  | w :: w' :: r => emb w :: (ins w ++ expandAll emb ins (w' :: r))

/-- Expanding `w :: w' :: r` inserts the expansion of `w` before the expansion of the rest. -/
theorem expandAll_cons_cons (emb : γ → δ) (ins : γ → List δ) (w w' : γ) (r : List γ) :
    expandAll emb ins (w :: w' :: r) = emb w :: (ins w ++ expandAll emb ins (w' :: r)) := rfl

/-- The expansion of a nonempty list starts with the image of its head. -/
theorem expandAll_cons (emb : γ → δ) (ins : γ → List δ) (w : γ) (r : List γ) :
    ∃ r', expandAll emb ins (w :: r) = emb w :: r' := by
  cases r with
  | nil => exact ⟨[], rfl⟩
  | cons w' r => exact ⟨_, rfl⟩

/-- The consecutive pairs of an expanded list are the expanded pairs of consecutive entries. -/
theorem pairs_expandAll (emb : γ → δ) (ins : γ → List δ) (l : List γ) :
    pairs (expandAll emb ins l) =
      (pairs l).flatMap fun p => pairs (emb p.1 :: ins p.1 ++ [emb p.2]) := by
  induction l with
  | nil => rfl
  | cons w r ih =>
    cases r with
    | nil => rfl
    | cons w' r =>
      obtain ⟨r', hr'⟩ := expandAll_cons emb ins w' r
      rw [expandAll_cons_cons, pairs_cons_cons, List.flatMap_cons, ← ih, hr']
      have := pairs_append (emb w :: ins w) (emb w') r'
      simpa using this

/-- Every entry of an expanded list is an image of an entry or an inserted dart. -/
theorem mem_expandAll {emb : γ → δ} {ins : γ → List δ} {l : List γ} {x : δ}
    (hx : x ∈ expandAll emb ins l) : (∃ w ∈ l, x = emb w) ∨ ∃ w ∈ l, x ∈ ins w := by
  induction l with
  | nil => simp [expandAll] at hx
  | cons w r ih =>
    cases r with
    | nil => simp [expandAll] at hx; exact .inl ⟨w, by simp, hx⟩
    | cons w' r =>
      rw [expandAll_cons_cons] at hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact .inl ⟨w, by simp, hx⟩
      · exact .inr ⟨w, by simp, hx⟩
      · rcases ih hx with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
        · exact .inl ⟨u, List.mem_cons_of_mem _ hu, e⟩
        · exact .inr ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-- The first entry of a consecutive pair lies in the list without its last entry. -/
theorem fst_mem_of_pairs {l : List γ} {p : γ × γ} (hp : p ∈ pairs l) : p.1 ∈ l.dropLast := by
  induction l with
  | nil => simp at hp
  | cons w r ih =>
    cases r with
    | nil => simp at hp
    | cons w' r =>
      simp only [pairs_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · have := ih hp
        rw [List.dropLast_cons_cons]
        exact List.mem_cons_of_mem _ this

/-- The first entries of the consecutive pairs are the list without its last entry. -/
theorem map_fst_pairs (l : List γ) : (pairs l).map Prod.fst = l.dropLast := by
  induction l with
  | nil => rfl
  | cons w r ih =>
    cases r with
    | nil => rfl
    | cons w' r => simp only [pairs_cons_cons, List.map_cons, ih, List.dropLast_cons_cons]

/-- A consecutive pair of `l` is a consecutive pair of `w :: l`. -/
theorem mem_pairs_cons {w : γ} {l : List γ} {p : γ × γ} (hp : p ∈ pairs l) : p ∈ pairs (w :: l) := by
  cases l with
  | nil => simp at hp
  | cons w' r => exact List.mem_cons_of_mem _ hp

/-- Expanding a list without repetitions by an injective map and disjoint insertions has no
    repetitions. -/
theorem nodup_expandAll {emb : γ → δ} {ins : γ → List δ} {l : List γ} (hl : l.Nodup)
    (hemb : Function.Injective emb) (hins : ∀ u, (ins u).Nodup)
    (hne : ∀ u v x, x ∈ ins u → x ≠ emb v)
    (hdisj : ∀ u v x, x ∈ ins u → x ∈ ins v → u = v) : (expandAll emb ins l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons w r ih =>
    cases r with
    | nil => simp [expandAll]
    | cons w' r =>
      have hw : w ∉ w' :: r := (List.nodup_cons.mp hl).1
      have ih' := ih (List.nodup_cons.mp hl).2
      rw [expandAll_cons_cons, List.nodup_cons, List.nodup_append]
      refine ⟨?_, hins w, ih', ?_⟩
      · rw [List.mem_append]
        rintro (hx | hx)
        · exact hne w w _ hx rfl
        · rcases mem_expandAll hx with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
          · exact hw (hemb e ▸ hv)
          · exact hne v w _ e rfl
      · intro x hx y hy hxy
        subst hxy
        rcases mem_expandAll hy with ⟨v, _, e⟩ | ⟨v, hv, e⟩
        · exact hne w v x hx e
        · exact hw (hdisj w v x hx e ▸ hv)

/-- An injective map hits each value at most once along a list without repetitions. -/
theorem sum_indicator_le_one {g : γ → δ} (hg : Function.Injective g) (c : δ) [DecidableEq δ]
    {l : List γ} (hl : l.Nodup) : (l.map fun u => if g u = c then 1 else 0).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases ha : g a = c
    · have : (l.map fun u => if g u = c then 1 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        have : g u ≠ c := fun e => (List.nodup_cons.mp hl).1 (hg (e.trans ha.symm) ▸ hu)
        simp [this]
      rw [this]; simp [ha]
    · simp only [ha, ite_false, zero_add]; exact ih (List.nodup_cons.mp hl).2

/-- A sum over a flat map is the sum over the outer list of the inner sums. -/
theorem sum_map_flatMap {ε : Type} (l : List ε) (g : ε → List γ) (f : γ → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

end Pairs

/-! ### The walk data -/

section Walk

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]

/-- The column dart `α (σ w)` reached from the row dart `w`. -/
def zOf (T : PermutationSystem D) (w : D) : D := T.right (T.left w)

/-- The transition `w → w'` across the column corner `(α w', α (σ w))`. -/
def Trans (T : PermutationSystem D) (w w' : D) : Prop := T.left (T.right w') = zOf T w

/-- The weight of a transition: `1` when the two darts of its corner have
one origin, `3` otherwise. -/
def wt (T : PermutationSystem D) (o : D → β) (p : D × D) : ℕ :=
  if o (T.right p.2) = o (zOf T p.1) then 1 else 3

/-- The total weight of the future of the walk. -/
def weight (T : PermutationSystem D) (o : D → β) (L : List D) : ℕ := ((pairs L).map (wt T o)).sum

/-- Every pair weight is at least one. -/
theorem one_le_wt (T : PermutationSystem D) (o : D → β) (p : D × D) : 1 ≤ wt T o p := by
  unfold wt; split_ifs <;> omega

/-- The weight of `d :: w :: R` is the pair weight of `(d, w)` plus the weight of `w :: R`. -/
theorem weight_cons_cons (T : PermutationSystem D) (o : D → β) (d w : D) (R : List D) :
    weight T o (d :: w :: R) = wt T o (d, w) + weight T o (w :: R) := by
  simp [weight]

/-- **The invariant of the walk** at the landing dart `d` with the future
landing darts `R` (Lemma 29.4): the map is plane; `row` marks the
row vertices; consecutive future darts are joined by transitions through
columns; the future darts are distinct (the last one may be `d`, the
separated case); the last dart `b₋` of the thread row is not a future dart,
and its corner lies on the face of the corner of `d` (the hypothesis of a stage); a
transition whose corner is a matched pair (one origin, two darts) has no
future transition through the corners next to it. -/
structure Inv (T : PermutationSystem D) (row : D → Bool) (o : D → β) (bm : Option D) (d : D)
    (R : List D) : Prop where
  plane : T.planarEulerMeasure = 0
  inv : Function.Involutive T.right
  fix : ∀ x, T.right x ≠ x
  hrow : ∀ z, row (T.left z) = row z
  chain : ∀ p ∈ pairs (d :: R), Trans T p.1 p.2
  rowL : ∀ w ∈ d :: R, row w = true
  colL : ∀ p ∈ pairs (d :: R), row (zOf T p.1) = false
  nodup : R.Nodup
  head : d ∉ R.dropLast
  last : ∀ b0, bm = some b0 → b0 ∉ d :: R ∧ row b0 = true ∧
    (T.left * T.right).SameCycle (T.left d) (T.left b0)
  nb : ∀ p ∈ pairs (d :: R), o (T.right p.2) = o (zOf T p.1) → T.right p.2 ≠ zOf T p.1 →
    ∀ q ∈ pairs (d :: R), zOf T q.1 ≠ T.right p.2 ∧ zOf T q.1 ≠ T.left (zOf T p.1)

/-- The row flag is constant on vertices. -/
theorem row_of_sameCycle {T : PermutationSystem D} {row : D → Bool} (hrow : ∀ z, row (T.left z) = row z)
    {x y : D} (h : T.left.SameCycle x y) : row x = row y := by
  obtain ⟨n, rfl⟩ := h
  have hpow : ∀ m : ℕ, ∀ z, row ((T.left ^ m) z) = row z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hrow, ih]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp [hpow]
  · rw [zpow_neg, zpow_natCast]
    have := hpow m ((T.left ^ m)⁻¹ x)
    simpa using this

/-- The next landing dart is `α f` with `σ f = t`. -/
theorem trans_eq {T : PermutationSystem D} (hinv : Function.Involutive T.right) {w w' : D}
    (h : Trans T w w') : w' = T.right (fOf T w) := by
  have : T.right w' = fOf T w := by
    have h' : T.left (T.right w') = zOf T w := h
    simp only [fOf, tOf]; rw [Equiv.eq_symm_apply]; exact h'
  rw [← this, hinv]

/-- **A pass** at a column with one dart. -/
theorem pass_step {T : PermutationSystem D} {row : D → Bool} {o : D → β} {bm : Option D} {d w : D}
    {R : List D} (I : Inv T row o bm d (w :: R)) (hp : T.left (tOf T d) = tOf T d) :
    Inv T row o bm w R ∧ weight T o (w :: R) < weight T o (d :: w :: R) := by
  have hw : w = T.left d := by
    have h1 : w = T.right (fOf T d) := trans_eq I.inv (I.chain (d, w) (by simp))
    have h2 : fOf T d = tOf T d := by
      simp only [fOf]; rw [Equiv.symm_apply_eq]; exact hp.symm
    rw [h1, h2]; exact I.inv _
  have hsub : ∀ p ∈ pairs (w :: R), p ∈ pairs (d :: w :: R) := fun p hp => mem_pairs_cons hp
  refine ⟨⟨I.plane, I.inv, I.fix, I.hrow, fun p hp => I.chain p (hsub p hp),
    fun u hu => I.rowL u (List.mem_cons_of_mem _ hu), fun p hp => I.colL p (hsub p hp),
    (List.nodup_cons.mp I.nodup).2, ?_, ?_, ?_⟩, ?_⟩
  · intro hm
    exact (List.nodup_cons.mp I.nodup).1 (List.mem_of_mem_dropLast hm)
  · intro b0 hb
    obtain ⟨hn, hr, hH⟩ := I.last b0 hb
    refine ⟨fun hm => hn (List.mem_cons_of_mem _ hm), hr, ?_⟩
    rw [hw]
    exact pass_face T I.inv hp hH
  · intro p hp h1 h2 q hq
    exact I.nb p (hsub p hp) h1 h2 q (hsub q hq)
  · rw [weight_cons_cons]
    have := one_le_wt T o (d, w)
    omega

end Walk

/-! ### A stage of the walk -/

section StageStep

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]

/-- Joining two darts on the same side keeps the row flag constant on vertices. -/
theorem row_join {γ : Type} [Fintype γ] [DecidableEq γ] {S : PermutationSystem γ} {r : γ → Bool}
    (h : ∀ z, r (S.left z) = r z) {p q : γ} (hpq : r p = r q) : ∀ z, r ((join S p q).left z) = r z := by
  intro z
  rw [join_left_apply]
  split_ifs with h1 h2
  · subst h1; rw [h, hpq]
  · subst h2; rw [h, hpq]
  · exact h z

/-- The darts inserted after a future dart `u` (Lemma 29.3): `a'` when the
corner of `u` ends at `f`, `b` when it ends at `σ t`. -/
def ins (T : PermutationSystem D) (d u : D) : List (D ⊕ (Fin 6 × Bool)) :=
  (if zOf T u = fOf T d then [nd 4 true] else []) ++
    (if zOf T u = T.left (tOf T d) then [nd 1 true] else [])

/-- The rows after a stage: the old rows and `b, a, ϖ, ϖ₂, a', b'`. -/
def newRow (row : D → Bool) : D ⊕ (Fin 6 × Bool) → Bool :=
  Sum.elim row fun p => (decide (p.1 ≠ 0) && p.2) || decide (p.1 = 3)

/-- The origins after a stage: `A, B` have the origin of `t`, `A', B'` that
of `f`. -/
def newO (T : PermutationSystem D) (d : D) (o : D → β) : D ⊕ (Fin 6 × Bool) → β :=
  Sum.elim o fun p => if p.1 = 1 ∨ p.1 = 2 then o (tOf T d) else o (fOf T d)

variable {T : PermutationSystem D} {row : D → Bool} {o : D → β} {bm : Option D} {d w : D}
  {R : List D}

/-- Under the walk invariant, the partner of `w` is `f`. -/
theorem Inv.right_w (I : Inv T row o bm d (w :: R)) : T.right w = fOf T d := by
  have h1 : w = T.right (fOf T d) := trans_eq I.inv (I.chain (d, w) (by simp))
  rw [h1, I.inv]

/-- Under the walk invariant, `t` is not at a row. -/
theorem Inv.row_t (I : Inv T row o bm d (w :: R)) : row (tOf T d) = false :=
  I.colL (d, w) (by simp)

/-- Under the walk invariant, `f` is not at a row. -/
theorem Inv.row_f (I : Inv T row o bm d (w :: R)) : row (fOf T d) = false := by
  rw [← I.hrow, left_fOf]; exact I.row_t

/-- Under the walk invariant, `x` is not at a row. -/
theorem Inv.row_x (I : Inv T row o bm d (w :: R)) : row (xOf T d) = false := by
  rw [← I.hrow, left_xOf]; exact I.row_f

/-- When `f ≠ t`, also `f ≠ x`. -/
theorem f_ne_x (hft : fOf T d ≠ tOf T d) : fOf T d ≠ xOf T d := by
  intro e
  apply hft
  have := left_fOf T d
  rw [e, left_xOf] at this
  exact this

/-- Under the walk invariant with `f ≠ t`, the stage hypotheses hold. -/
theorem Inv.stage_hyp (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d) : StageHyp T d bm := by
  refine ⟨I.plane, I.inv, I.fix, hft, fun h => ?_, fun b0 hb => ?_⟩
  · have := row_of_sameCycle I.hrow h
    rw [I.rowL d (by simp), I.row_t] at this
    exact Bool.noConfusion this
  · obtain ⟨hn, hr, hH⟩ := I.last b0 hb
    refine ⟨fun h => ?_, fun e => hn (e ▸ by simp), hH⟩
    have := row_of_sameCycle I.hrow h
    rw [hr, I.row_t] at this
    exact Bool.noConfusion this

/-- Under the walk invariant, the stage keeps the row flag constant on vertices. -/
theorem Inv.stage_hrow (I : Inv T row o bm d (w :: R)) :
    ∀ z, newRow row ((stage T d bm).left z) = newRow row z := by
  have h0 : ∀ z, newRow row ((withNew T).left z) = newRow row z := by
    rintro (z | z)
    · simp [newRow, I.hrow]
    · simp [newRow]
  have rt : newRow row (.inl (tOf T d)) = false := I.row_t
  have rxs : newRow row (xs T d) = false := by
    unfold xs; split_ifs
    · simp [newRow]
    · exact I.row_x
  have rxs' : newRow row (xs' T d) = false := by
    unfold xs'; split_ifs
    · simp [newRow]
    · exact I.row_x
  have rd : newRow row (.inl d) = true := I.rowL d (by simp)
  have h1 := row_join h0 (p := .inl (tOf T d)) (q := nd 0 true) (by rw [rt]; simp [newRow])
  have h2 := row_join h1 (p := nd 0 true) (q := nd 0 false) (by simp [newRow])
  have h3 := row_join h2 (p := xs T d) (q := nd 0 true) (by rw [rxs]; simp [newRow])
  have h4 : ∀ z, newRow row ((st4 T d bm).left z) = newRow row z := by
    cases hb : bm with
    | none => exact h3
    | some b0 =>
      have rb : newRow row (.inl b0) = true := (I.last b0 hb).2.1
      exact row_join h3 (p := .inl b0) (q := nd 1 true) (by rw [rb]; simp [newRow])
  have h5 := row_join h4 (p := nd 0 false) (q := nd 1 false) (by simp [newRow])
  have h6 := row_join h5 (p := nd 1 true) (q := nd 2 true) (by simp [newRow])
  have h7 := row_join h6 (p := .inl (tOf T d)) (q := nd 2 false) (by rw [rt]; simp [newRow])
  have h8 := row_join h7 (p := nd 2 true) (q := nd 3 true) (by simp [newRow])
  have h9 := row_join h8 (p := .inl d) (q := nd 3 false) (by rw [rd]; simp [newRow])
  have h10 := row_join h9 (p := nd 0 true) (q := nd 4 false) (by simp [newRow])
  have h11 := row_join h10 (p := nd 4 true) (q := nd 5 true) (by simp [newRow])
  exact row_join h11 (p := xs' T d) (q := nd 5 false) (by rw [rxs']; simp [newRow])

/-- A dart whose successor a stage keeps. -/
structure Kept (T : PermutationSystem D) (d : D) (bm : Option D) (u : D) : Prop where
  t : u ≠ tOf T d
  x : u ≠ xOf T d
  d : u ≠ d
  b : ∀ b0, bm = some b0 → u ≠ b0

/-- Under the walk invariant, the first dart of each consecutive pair is kept by the stage. -/
theorem Inv.kept_fst (I : Inv T row o bm d (w :: R)) {p : D × D} (hp : p ∈ pairs (w :: R)) :
    Kept T d bm p.1 := by
  have hm : p.1 ∈ (w :: R).dropLast := fst_mem_of_pairs hp
  have hr : row p.1 = true := I.rowL p.1 (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hm))
  refine ⟨fun e => ?_, fun e => ?_, fun e => I.head (e ▸ hm), fun b0 hb e => ?_⟩
  · rw [e, I.row_t] at hr; exact Bool.noConfusion hr
  · rw [e, I.row_x] at hr; exact Bool.noConfusion hr
  · exact (I.last b0 hb).1 (e ▸ List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hm))

/-- The column dart `α w'` of a future transition `w → w'`. -/
theorem Inv.kept_snd (I : Inv T row o bm d (w :: R)) {p : D × D} (hp : p ∈ pairs (w :: R))
    (h1 : zOf T p.1 ≠ fOf T d) (h2 : zOf T p.1 ≠ T.left (tOf T d)) : Kept T d bm (T.right p.2) := by
  have hp' := mem_pairs_cons (w := d) hp
  have htr : T.left (T.right p.2) = zOf T p.1 := I.chain p hp'
  have hr : row (T.right p.2) = false := by rw [← I.hrow, htr]; exact I.colL p hp'
  refine ⟨fun e => h2 (by rw [← htr, e]), fun e => h1 (by rw [← htr, e, left_xOf]), fun e => ?_,
    fun b0 hb e => ?_⟩
  · rw [e, I.rowL d (by simp)] at hr; exact Bool.noConfusion hr
  · rw [e, (I.last b0 hb).2.1] at hr; exact Bool.noConfusion hr

/-- The stage keeps the face successor of a kept dart. -/
theorem zOf_stage_inl {u : D} (hu : Kept T d bm u) :
    zOf (stage T d bm) (.inl u) = .inl (zOf T u) := by
  unfold zOf
  rw [stage_left_old hu.t hu.x hu.d hu.b, st_right_stage, withNew_right_inl]

/-- In the stage map, the face successor of `(4, true)` is `(5, false)`. -/
theorem zOf_stage_a' : zOf (stage T d bm) (nd 4 true) = nd 5 false := by
  unfold zOf; rw [stage_left_a', st_right_stage, withNew_right_inr]; rfl

/-- In the stage map, the face successor of `(1, true)` is `(2, false)`. -/
theorem zOf_stage_b : zOf (stage T d bm) (nd 1 true) = nd 2 false := by
  unfold zOf; rw [stage_left_b, st_right_stage, withNew_right_inr]; rfl

/-- In the stage map, `u` transfers to `v` exactly when the stage rotation sends the extended edge
    partner of `v` to the face successor of `u`. -/
theorem trans_stage_iff {u v : D ⊕ (Fin 6 × Bool)} :
    Trans (stage T d bm) u v ↔ (stage T d bm).left ((withNew T).right v) = zOf (stage T d bm) u := by
  unfold Trans; rw [st_right_stage]

/-- The only dart rotating to `f` is `x`. -/
theorem x_eq_of_left {u : D} (h : T.left u = fOf T d) : u = xOf T d := by
  apply T.left.injective; rw [h, left_xOf]

/-- A dart with the same rotation image as `t` is `t`. -/
theorem t_eq_of_left {u : D} (h : T.left u = T.left (tOf T d)) : u = tOf T d := T.left.injective h

/-- **One future transition after a stage** (Lemma 29.3): the transition
`u → u'` becomes the path through the darts inserted after `u`; each step is
a transition through a column, and the weight grows by the number of the
inserted darts. -/
theorem Inv.expand (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d) {p : D × D}
    (hp : p ∈ pairs (w :: R)) :
    (∀ q ∈ pairs (Sum.inl p.1 :: ins T d p.1 ++ [Sum.inl p.2]),
      Trans (stage T d bm) q.1 q.2 ∧ newRow row (zOf (stage T d bm) q.1) = false) ∧
    ((pairs (Sum.inl p.1 :: ins T d p.1 ++ [Sum.inl p.2])).map
      (wt (stage T d bm) (newO T d o))).sum = wt T o p + (ins T d p.1).length := by
  have h := I.stage_hyp hft
  have hk := I.kept_fst hp
  have hp' := mem_pairs_cons (w := d) hp
  have htr : T.left (T.right p.2) = zOf T p.1 := I.chain p hp'
  have hcol : row (zOf T p.1) = false := I.colL p hp'
  have zu := zOf_stage_inl hk
  obtain ⟨u, u'⟩ := p
  simp only at zu htr hcol hk ⊢
  by_cases zf : zOf T u = fOf T d <;> by_cases zs : zOf T u = T.left (tOf T d)
  · -- both: the column had only `f, t`
    have hx : xOf T d = tOf T d := by
      apply T.left.injective; rw [left_xOf, ← zf, zs]
    have hg : T.right u' = tOf T d := t_eq_of_left (htr.trans zs)
    have hins : ins T d u = [nd 4 true, nd 1 true] := by
      unfold ins; split_ifs; rfl
    rw [hins]
    simp only [List.cons_append, List.nil_append, pairs_cons_cons,
      pairs_single, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    refine ⟨?_, ?_⟩
    · rintro q (rfl | rfl | rfl)
      · refine ⟨?_, by rw [zu]; exact hcol⟩
        rw [trans_stage_iff, zu, withNew_right_inr]
        exact (stage_left_A').trans (by rw [zf])
      · refine ⟨?_, by rw [zOf_stage_a']; rfl⟩
        rw [trans_stage_iff, zOf_stage_a', withNew_right_inr]
        exact stage_left_B_deg hx
      · refine ⟨?_, by rw [zOf_stage_b]; rfl⟩
        rw [trans_stage_iff, zOf_stage_b, withNew_right_inl, hg]
        exact stage_left_t h
    · simp only [wt, zu, zOf_stage_a', zOf_stage_b, st_right_stage, withNew_right_inr,
        withNew_right_inl, newO, Sum.elim_inl, Sum.elim_inr, hg, zf]
      simp
      split_ifs <;> omega
  · -- `a'` only
    have hx : xOf T d ≠ tOf T d := fun e => zs (by rw [zf, ← left_xOf, e])
    have hg : T.right u' = xOf T d := x_eq_of_left (htr.trans zf)
    have hins : ins T d u = [nd 4 true] := by
      unfold ins; split_ifs; rfl
    rw [hins]
    simp only [List.cons_append, List.nil_append, pairs_cons_cons,
      pairs_single, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    refine ⟨?_, ?_⟩
    · rintro q (rfl | rfl)
      · refine ⟨?_, by rw [zu]; exact hcol⟩
        rw [trans_stage_iff, zu, withNew_right_inr]
        exact (stage_left_A').trans (by rw [zf])
      · refine ⟨?_, by rw [zOf_stage_a']; rfl⟩
        rw [trans_stage_iff, zOf_stage_a', withNew_right_inl, hg]
        exact stage_left_x hx
    · simp only [wt, zu, zOf_stage_a', st_right_stage, withNew_right_inr,
        withNew_right_inl, newO, Sum.elim_inl, Sum.elim_inr, hg, zf]
      simp
      split_ifs <;> omega
  · -- `b` only
    have hx : xOf T d ≠ tOf T d := fun e => zf (by rw [zs, ← e, left_xOf])
    have hg : T.right u' = tOf T d := t_eq_of_left (htr.trans zs)
    have hins : ins T d u = [nd 1 true] := by
      unfold ins; split_ifs; rfl
    rw [hins]
    simp only [List.cons_append, List.nil_append, pairs_cons_cons,
      pairs_single, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    refine ⟨?_, ?_⟩
    · rintro q (rfl | rfl)
      · refine ⟨?_, by rw [zu]; exact hcol⟩
        rw [trans_stage_iff, zu, withNew_right_inr]
        exact (stage_left_B hx).trans (by rw [zs])
      · refine ⟨?_, by rw [zOf_stage_b]; rfl⟩
        rw [trans_stage_iff, zOf_stage_b, withNew_right_inl, hg]
        exact stage_left_t h
    · simp only [wt, zu, zOf_stage_b, st_right_stage, withNew_right_inr,
        withNew_right_inl, newO, Sum.elim_inl, Sum.elim_inr, hg, zs]
      simp
  · -- nothing inserted
    have hg : Kept T d bm (T.right u') := I.kept_snd hp zf zs
    have hins : ins T d u = [] := by
      unfold ins; split_ifs; rfl
    rw [hins]
    simp only [List.cons_append, List.nil_append, pairs_cons_cons,
      pairs_single, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_nil]
    refine ⟨?_, ?_⟩
    · rintro q rfl
      refine ⟨?_, by rw [zu]; exact hcol⟩
      rw [trans_stage_iff, zu, withNew_right_inl, stage_left_old hg.t hg.x hg.d hg.b, htr]
    · simp only [wt, zu, st_right_stage, withNew_right_inl, newO, Sum.elim_inl]

/-- The inserted darts are `(4, true)` after the dart before `f`, and `(1, true)` after the dart
    before the successor of `t`. -/
theorem mem_ins {u : D} {x : D ⊕ (Fin 6 × Bool)} (hx : x ∈ ins T d u) :
    (x = nd 4 true ∧ zOf T u = fOf T d) ∨ (x = nd 1 true ∧ zOf T u = T.left (tOf T d)) := by
  unfold ins at hx
  split_ifs at hx with h1 h2 h2 <;> simp at hx <;> simp_all

/-- The face successor is injective. -/
theorem zOf_injective : Function.Injective (zOf T) := fun _ _ h =>
  T.left.injective (T.right.injective h)

/-- Under the walk invariant, no consecutive pair starts at the dart before `t`. -/
theorem Inv.zOf_ne_t (I : Inv T row o bm d (w :: R)) {P : D × D} (hP : P ∈ pairs (w :: R)) :
    zOf T P.1 ≠ tOf T d := fun e => (I.kept_fst hP).d (zOf_injective e)

/-- Under the walk invariant with `f ≠ t`, the dart `f` is kept by the stage. -/
theorem Inv.kept_f (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d) : Kept T d bm (fOf T d) := by
  refine ⟨hft, f_ne_x hft, fun e => ?_, fun b0 hb e => ?_⟩
  · have := I.row_f; rw [e, I.rowL d (by simp)] at this; exact Bool.noConfusion this
  · have := I.row_f; rw [e, (I.last b0 hb).2.1] at this; exact Bool.noConfusion this

/-- The column darts reached from the darts of the new future. -/
theorem Inv.zOf_new (I : Inv T row o bm d (w :: R)) {Q : D × D} (hQ : Q ∈ pairs (w :: R))
    {q : (D ⊕ (Fin 6 × Bool)) × (D ⊕ (Fin 6 × Bool))}
    (hq : q ∈ pairs (Sum.inl Q.1 :: ins T d Q.1 ++ [Sum.inl Q.2])) :
    zOf (stage T d bm) q.1 = .inl (zOf T Q.1) ∨
      (zOf (stage T d bm) q.1 = nd 5 false ∧ zOf T Q.1 = fOf T d) ∨
      (zOf (stage T d bm) q.1 = nd 2 false ∧ zOf T Q.1 = T.left (tOf T d)) := by
  have hm := fst_mem_of_pairs hq
  rw [List.cons_append, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_append_of_ne_nil
    (by simp), List.dropLast_singleton, List.append_nil] at hm
  rcases List.mem_cons.mp hm with e | e
  · left; rw [e]; exact zOf_stage_inl (I.kept_fst hQ)
  · rcases mem_ins e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; left; rw [e1]; exact ⟨zOf_stage_a', e2⟩
    · right; right; rw [e1]; exact ⟨zOf_stage_b, e2⟩

/-- The corners of the new transitions: the old corner (nothing inserted),
a matched pair `(A', f)` or `(t, A)`, or a corner with the origins of the
old corner next to the corner of the stage. -/
theorem Inv.expand_class (I : Inv T row o bm d (w :: R)) {P : D × D}
    (hP : P ∈ pairs (w :: R)) {p : (D ⊕ (Fin 6 × Bool)) × (D ⊕ (Fin 6 × Bool))}
    (hp : p ∈ pairs (Sum.inl P.1 :: ins T d P.1 ++ [Sum.inl P.2])) :
    (p = (.inl P.1, .inl P.2) ∧ zOf T P.1 ≠ fOf T d ∧ zOf T P.1 ≠ T.left (tOf T d)) ∨
    (p.2 = nd 4 true ∧ zOf (stage T d bm) p.1 = .inl (fOf T d)) ∨
    (p.1 = nd 1 true ∧ (stage T d bm).right p.2 = .inl (tOf T d)) ∨
    (newO T d o ((stage T d bm).right p.2) = o (T.right P.2) ∧
      newO T d o (zOf (stage T d bm) p.1) = o (zOf T P.1) ∧
      (T.right P.2 = tOf T d ∨ zOf T P.1 = fOf T d)) := by
  have hk := I.kept_fst hP
  have hp' := mem_pairs_cons (w := d) hP
  have htr : T.left (T.right P.2) = zOf T P.1 := I.chain P hp'
  have zu := zOf_stage_inl hk
  obtain ⟨u, u'⟩ := P
  simp only at zu htr hk hp ⊢
  by_cases zf : zOf T u = fOf T d <;> by_cases zs : zOf T u = T.left (tOf T d)
  · have hg : T.right u' = tOf T d := t_eq_of_left (htr.trans zs)
    have hins : ins T d u = [nd 4 true, nd 1 true] := by
      unfold ins; split_ifs; rfl
    rw [hins] at hp
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · right; left; exact ⟨rfl, by rw [zu, zf]⟩
    · right; right; right
      refine ⟨?_, ?_, .inl hg⟩
      · rw [st_right_stage, withNew_right_inr, hg]; simp [newO]
      · rw [zOf_stage_a', zf]; simp [newO]
    · right; right; left
      exact ⟨rfl, by rw [st_right_stage, withNew_right_inl, hg]⟩
  · have hins : ins T d u = [nd 4 true] := by
      unfold ins; split_ifs; rfl
    rw [hins] at hp
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · right; left; exact ⟨rfl, by rw [zu, zf]⟩
    · right; right; right
      refine ⟨?_, ?_, .inr zf⟩
      · rw [st_right_stage, withNew_right_inl]; rfl
      · rw [zOf_stage_a', zf]; simp [newO]
  · have hg : T.right u' = tOf T d := t_eq_of_left (htr.trans zs)
    have hins : ins T d u = [nd 1 true] := by
      unfold ins; split_ifs; rfl
    rw [hins] at hp
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · right; right; right
      refine ⟨?_, ?_, .inl hg⟩
      · rw [st_right_stage, withNew_right_inr, hg]; simp [newO]
      · rw [zu]; rfl
    · right; right; left
      exact ⟨rfl, by rw [st_right_stage, withNew_right_inl, hg]⟩
  · have hins : ins T d u = [] := by
      unfold ins; split_ifs; rfl
    rw [hins] at hp
    simp only [List.cons_append, List.nil_append, pairs_cons_cons, pairs_single, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    left; exact ⟨hp, zf, zs⟩

/-- Under the walk invariant with `f ≠ t`, no consecutive pair closes at the changed darts. -/
theorem Inv.ne_zOf (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d) {P : D × D}
    (hP : P ∈ pairs (w :: R)) (hc : T.right P.2 = tOf T d ∨ zOf T P.1 = fOf T d) :
    T.right P.2 ≠ zOf T P.1 := by
  have htr : T.left (T.right P.2) = zOf T P.1 := I.chain P (mem_pairs_cons hP)
  intro e
  rcases hc with hc | hc
  · apply hft
    simp only [fOf]; rw [Equiv.symm_apply_eq, ← hc, htr, e]
  · have h1 : T.left (fOf T d) = fOf T d := by
      calc T.left (fOf T d) = T.left (T.right P.2) := by rw [e, hc]
        _ = zOf T P.1 := htr
        _ = fOf T d := hc
    exact hft (h1.symm.trans (left_fOf T d))

/-- **The matched-pair condition after a stage** (Lemma 29.4). -/
theorem Inv.stage_nb (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d)
    {p q : (D ⊕ (Fin 6 × Bool)) × (D ⊕ (Fin 6 × Bool))}
    (hp : p ∈ pairs (expandAll Sum.inl (ins T d) (w :: R)))
    (heq : newO T d o ((stage T d bm).right p.2) = newO T d o (zOf (stage T d bm) p.1))
    (hne : (stage T d bm).right p.2 ≠ zOf (stage T d bm) p.1)
    (hq : q ∈ pairs (expandAll Sum.inl (ins T d) (w :: R))) :
    zOf (stage T d bm) q.1 ≠ (stage T d bm).right p.2 ∧
      zOf (stage T d bm) q.1 ≠ (stage T d bm).left (zOf (stage T d bm) p.1) := by
  have h := I.stage_hyp hft
  rw [pairs_expandAll, List.mem_flatMap] at hp hq
  obtain ⟨P, hP, hp⟩ := hp
  obtain ⟨Q, hQ, hq⟩ := hq
  have hz := I.zOf_new hQ hq
  have hzQ := I.zOf_ne_t hQ
  have oldN := I.nb P (mem_pairs_cons hP)
  have oldQ := mem_pairs_cons (w := d) hQ
  rcases I.expand_class hP hp with ⟨rfl, zf, zs⟩ | ⟨h2, hz2⟩ | ⟨h1, hz1⟩ | ⟨o1, o2, hc⟩
  · -- the old corner
    have hk := I.kept_fst hP
    have zu := zOf_stage_inl hk
    simp only at zu hne heq ⊢
    rw [st_right_stage, withNew_right_inl] at hne heq ⊢
    rw [zu] at hne heq ⊢
    have hne' : T.right P.2 ≠ zOf T P.1 := fun e => hne (by rw [e])
    have oN := oldN heq hne'
    have hcolz : row (zOf T P.1) = false := I.colL P (mem_pairs_cons hP)
    by_cases hzx : zOf T P.1 = xOf T d
    · have hxt : xOf T d ≠ tOf T d := fun e => I.zOf_ne_t hP (hzx.trans e)
      rw [hzx, stage_left_x hxt]
      rcases hz with e | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e]
      · exact ⟨fun e2 => (oN Q oldQ).1 (Sum.inl_injective e2), by simp⟩
      · refine ⟨by simp, fun _ => (oN Q oldQ).2 ?_⟩
        rw [e', hzx, left_xOf]
      · exact ⟨by simp, by simp⟩
    · have hkz : Kept T d bm (zOf T P.1) := ⟨I.zOf_ne_t hP, hzx,
        fun e => by rw [e, I.rowL d (by simp)] at hcolz; exact Bool.noConfusion hcolz,
        fun b0 hb e => by rw [e, (I.last b0 hb).2.1] at hcolz; exact Bool.noConfusion hcolz⟩
      rw [stage_left_old hkz.t hkz.x hkz.d hkz.b]
      rcases hz with e | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact ⟨fun e2 => (oN Q oldQ).1 (Sum.inl_injective e2),
          fun e2 => (oN Q oldQ).2 (Sum.inl_injective e2)⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
  · -- `(A', f)`
    rw [h2, hz2, st_right_stage, withNew_right_inr]
    have hkf := I.kept_f hft
    rw [stage_left_old hkf.t hkf.x hkf.d hkf.b, left_fOf]
    rcases hz with e | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact ⟨by simp, fun e2 => hzQ (Sum.inl_injective e2)⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
  · -- `(t, A)`
    rw [hz1, h1, zOf_stage_b, stage_left_A h]
    rcases hz with e | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact ⟨fun e2 => hzQ (Sum.inl_injective e2), by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
  · -- a corner next to the corner of the stage: no matched pair
    exfalso
    rw [o1, o2] at heq
    have oN := oldN heq (I.ne_zOf hft hP hc)
    have hd := (oN (d, w) (by simp))
    rcases hc with hc | hc
    · exact hd.1 (by rw [hc]; rfl)
    · exact hd.2 (by rw [hc, left_fOf]; rfl)

/-- The number of inserted darts after `u` counts its matches with `f` and the successor of `t`. -/
theorem ins_length (u : D) : (ins T d u).length =
    (if zOf T u = fOf T d then 1 else 0) + (if zOf T u = T.left (tOf T d) then 1 else 0) := by
  unfold ins; split_ifs <;> rfl

/-- **A stage of the walk** (Lemma 29.4): the invariant holds after the stage at
the new landing dart `α f`, and the weight drops. -/
theorem Inv.stage_step (I : Inv T row o bm d (w :: R)) (hft : fOf T d ≠ tOf T d) :
    ∃ R', expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R' ∧
      Inv (stage T d bm) (newRow row) (newO T d o) (some (nd 5 true)) (.inl w) R' ∧
      weight (stage T d bm) (newO T d o) (.inl w :: R') < weight T o (d :: w :: R) := by
  have h := I.stage_hyp hft
  obtain ⟨R', hR'⟩ := expandAll_cons Sum.inl (ins T d) w R
  have hnod : (expandAll Sum.inl (ins T d) (w :: R)).Nodup := by
    refine nodup_expandAll I.nodup Sum.inl_injective (fun u => ?_) (fun u v x hx => ?_)
      (fun u v x hx hy => ?_)
    · unfold ins; split_ifs <;> simp
    · rcases mem_ins hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · rcases mem_ins hx with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases mem_ins hy with ⟨e, e2⟩ | ⟨e, e2⟩ <;>
        first | exact zOf_injective (e1.trans e2.symm) | exact absurd e (by simp)
  rw [hR'] at hnod
  have hmem : ∀ x ∈ Sum.inl w :: R', (∃ u ∈ w :: R, x = .inl u) ∨ x = nd 4 true ∨ x = nd 1 true := by
    intro x hx
    rw [← hR'] at hx
    rcases mem_expandAll hx with h1 | ⟨u, _, hu⟩
    · exact .inl h1
    · rcases mem_ins hu with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  have hpairs : ∀ q ∈ pairs (Sum.inl w :: R'), ∃ P ∈ pairs (w :: R),
      q ∈ pairs (Sum.inl P.1 :: ins T d P.1 ++ [Sum.inl P.2]) := by
    intro q hq
    rw [← hR', pairs_expandAll, List.mem_flatMap] at hq
    exact hq
  have hw : T.right (fOf T d) = w := by rw [← I.right_w, I.inv]
  refine ⟨R', hR', ⟨stage_plane h, ?_, ?_, I.stage_hrow, ?_, ?_, ?_, (List.nodup_cons.mp hnod).2,
    fun hm => (List.nodup_cons.mp hnod).1 (List.mem_of_mem_dropLast hm), ?_, ?_⟩, ?_⟩
  · rw [st_right_stage]; exact withNew_involutive T I.inv
  · rw [st_right_stage]; exact withNew_fix T I.fix
  · intro q hq
    obtain ⟨P, hP, hq⟩ := hpairs q hq
    exact ((I.expand hft hP).1 q hq).1
  · intro x hx
    rcases hmem x hx with ⟨u, hu, rfl⟩ | rfl | rfl
    · exact I.rowL u (List.mem_cons_of_mem _ hu)
    · simp [newRow]
    · simp [newRow]
  · intro q hq
    obtain ⟨P, hP, hq⟩ := hpairs q hq
    exact ((I.expand hft hP).1 q hq).2
  · intro b0 hb
    cases hb
    refine ⟨fun hx => ?_, by simp [newRow], ?_⟩
    · rcases hmem _ hx with ⟨u, _, e⟩ | e | e <;> simp at e
    · have := stage_face_next (S := T) (d := d) (bm := bm)
      rw [hw] at this
      exact this
  · intro p hp heq hne q hq
    rw [← hR'] at hp hq
    exact I.stage_nb hft hp heq hne hq
  · -- the weight
    have hsum : weight (stage T d bm) (newO T d o) (Sum.inl w :: R') =
        weight T o (w :: R) + ((pairs (w :: R)).map fun P => (ins T d P.1).length).sum := by
      unfold weight
      rw [← hR', pairs_expandAll, sum_map_flatMap]
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro P hP
      exact (I.expand hft hP).2
    have hins : ((pairs (w :: R)).map fun P => (ins T d P.1).length).sum =
        (((w :: R).dropLast).map fun u => if zOf T u = fOf T d then 1 else 0).sum +
        (((w :: R).dropLast).map fun u => if zOf T u = T.left (tOf T d) then 1 else 0).sum := by
      rw [← map_fst_pairs, List.map_map, List.map_map, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro P _
      exact ins_length P.1
    have hnodL : (w :: R).dropLast.Nodup := I.nodup.sublist (List.dropLast_sublist _)
    have b1 := sum_indicator_le_one (zOf_injective (T := T)) (fOf T d) hnodL
    have b2 := sum_indicator_le_one (zOf_injective (T := T)) (T.left (tOf T d)) hnodL
    rw [hsum, weight_cons_cons]
    unfold wt
    split_ifs with heq
    · -- a matched pair: nothing is inserted
      have hne : T.right w ≠ zOf T d := by
        rw [I.right_w]; exact hft
      have oN := I.nb (d, w) (by simp) heq hne
      have : ((pairs (w :: R)).map fun P => (ins T d P.1).length).sum = 0 := by
        apply List.sum_eq_zero
        intro n hn
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hn
        have h1 := oN P (mem_pairs_cons hP)
        rw [I.right_w] at h1
        rw [ins_length]
        simp only [h1.1, ite_false, zero_add, ite_eq_right_iff, one_ne_zero, imp_false]
        exact h1.2
      omega
    · omega

end StageStep

/-! ### The walk ends -/

section Run

variable {β : Type} [DecidableEq β]

/-- **The walk ends** (Lemma 29.4): from a state with the invariant
and a future transition through a column with two darts (before the first
stage), passes and stages reach the end of the future, after at least one
stage, with the invariant: a plane map whose last landing dart and last
thread dart `b'` have their corners on one face. -/
theorem exists_final (n : ℕ) : ∀ {D : Type} [Fintype D] [DecidableEq D] (T : PermutationSystem D)
    (row : D → Bool) (o : D → β) (bm : Option D) (d : D) (R : List D),
    Inv T row o bm d R → weight T o (d :: R) = n →
    (bm = none → ∃ p ∈ pairs (d :: R), T.right p.2 ≠ zOf T p.1) →
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (T' : PermutationSystem D')
      (row' : D' → Bool) (o' : D' → β) (b0 d' : D'), Inv T' row' o' (some b0) d' [] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D _ _ T row o bm d R I hn hs
    cases R with
    | nil =>
      cases bm with
      | none => obtain ⟨p, hp, _⟩ := hs rfl; simp at hp
      | some b0 => exact ⟨D, inferInstance, inferInstance, T, row, o, b0, d, I⟩
    | cons w R =>
      by_cases hft : fOf T d = tOf T d
      · have hp : T.left (tOf T d) = tOf T d := by
          have := left_fOf T d; rwa [hft] at this
        obtain ⟨I', hlt⟩ := pass_step I hp
        refine ih _ (hn ▸ hlt) T row o bm w R I' rfl fun hb => ?_
        obtain ⟨p, hp', hne⟩ := hs hb
        simp only [pairs_cons_cons, List.mem_cons] at hp'
        rcases hp' with rfl | hp'
        · exact absurd (by rw [I.right_w, hft]; rfl) hne
        · exact ⟨p, hp', hne⟩
      · obtain ⟨R', _, I', hlt⟩ := I.stage_step hft
        exact ih _ (hn ▸ hlt) _ _ _ _ _ _ I' rfl fun hb => by cases hb

end Run

/-! ### The final tie -/

section FinalTie

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]

/-- The map with the final block tie `{ϖ_h, ϖ₂_h}`: `ϖ_h` just after `b'`,
`ϖ₂_h` just after the last landing dart `d`. -/
def finalTie (T : PermutationSystem D) (b0 d : D) : PermutationSystem (D ⊕ (Fin 1 × Bool)) :=
  join (join (T.sum (isoEdges (Fin 1))) (.inl b0) (.inr (0, true))) (.inl d) (.inr (0, false))

/-- **The final tie keeps the map plane** (Lemma 29.4): its two corners lie
on one face by the hypothesis of a stage at the end. -/
theorem finalTie_plane {T : PermutationSystem D} {row : D → Bool} {o : D → β} {b0 d : D}
    (I : Inv T row o (some b0) d []) : (finalTie T b0 d).planarEulerMeasure = 0 := by
  obtain ⟨hn, _, hH⟩ := I.last b0 rfl
  have hbd : b0 ≠ d := fun e => hn (e ▸ by simp)
  set T0 := T.sum (isoEdges (Fin 1)) with hT0
  have l0 : ∀ z, T0.left (.inl z) = .inl (T.left z) := fun _ => rfl
  have l1 : ∀ z, T0.left (.inr z) = .inr z := fun _ => rfl
  have r0 : ∀ z, T0.right (.inl z) = .inl (T.right z) := fun _ => rfl
  have r1 : ∀ s : Bool, T0.right (.inr (0, s)) = .inr (0, !s) := by
    intro s
    change Sum.inr ((isoEdges (Fin 1)).right (0, s)) = _
    rw [isoEdges_right_apply]
  have p0 : T0.planarEulerMeasure = 0 := sum_isoEdges_plane T (Fin 1) I.plane I.inv I.fix
  have inv0 : Function.Involutive T0.right := by
    rintro (z | ⟨i, s⟩)
    · rw [r0, r0, I.inv]
    · rw [Fin.fin_one_eq_zero i, r1, r1, Bool.not_not]
  have p1 : (join T0 (.inl b0) (.inr (0, true))).planarEulerMeasure = 0 :=
    join_plane_isolated _ p0 (e₂ := .inr (0, false)) (l1 _) (l1 _) (by rw [r1]; rfl) (by rw [r1]; rfl)
      (by rw [l0]; simp) (by rw [l0]; simp)
  set T1 := join T0 (.inl b0) (.inr (0, true)) with hT1
  have fW : T1.left (.inr (0, false)) = .inr (0, false) := by
    rw [hT1, join_left_apply_ne _ (by simp) (by simp)]; rfl
  apply join_plane_of_sameFace _ p1
  · intro c
    exact absurd (sameCycle_eq_of_fixed c.symm fW) (by simp)
  · rw [fW, hT1, join_left_apply_ne _ (by simpa using hbd.symm) (by simp), l0]
    -- `σ d ~ σ b₋` survives the merge, and `ϖ₂ → σ b₋`
    have hm : (T1.left * T1.right).SameCycle (.inl (T.left d)) (.inl (T.left b0)) := by
      rw [hT1, join_face]
      refine sameCycle_merge _ ?_ ?_
      · rw [l0, l1]
        exact not_face_isolated (e₂ := .inr (0, false)) (l1 _) (l1 _) (by rw [r1]; rfl)
          (by rw [r1]; rfl) (by simp) (by simp)
      · obtain ⟨k, hk⟩ := hH.exists_nat_pow_eq
        refine ⟨k, ?_⟩
        rw [zpow_natCast, ← hk]
        clear hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
    have e1 : (T1.left * T1.right) (.inr (0, false)) = .inl (T.left b0) := by
      rw [Equiv.Perm.mul_apply, hT1, join_right, r1]
      simp only [Bool.not_false]
      rw [join_left_apply_q, l0]
    exact hm.trans (sameCycle_of_apply e1).symm

end FinalTie

/-! ### The start of the walk -/

section Start

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The corner permutation `τ = α σ⁻¹ α σ` of the corner walk (Section 51): the next landing dart. -/
def tauP (T : PermutationSystem D) : Equiv.Perm D :=
  T.left.trans (T.right.trans (T.left.symm.trans T.right))

/-- The transfer of `w` is the partner of `f w`. -/
theorem tauP_apply (T : PermutationSystem D) (w : D) : tauP T w = T.right (fOf T w) := rfl

/-- Every dart transfers to its transfer. -/
theorem trans_tauP {T : PermutationSystem D} (hinv : Function.Involutive T.right) (w : D) :
    Trans T w (tauP T w) := by
  unfold Trans zOf
  rw [tauP_apply, hinv, fOf, Equiv.apply_symm_apply]; rfl

/-- The future of the walk at its start: `τ d₀, …, τⁿ d₀`. -/
def tauPath (T : PermutationSystem D) (d0 : D) (n : ℕ) : List D :=
  (List.range n).map fun i => (tauP T ^ (i + 1)) d0

/-- Every consecutive pair of the transfer path is a pair of successive transfers. -/
theorem pairs_tauPath (T : PermutationSystem D) (d0 : D) (n : ℕ) :
    ∀ p ∈ pairs (d0 :: tauPath T d0 n), ∃ i < n, p = ((tauP T ^ i) d0, (tauP T ^ (i + 1)) d0) := by
  induction n with
  | zero => simp [tauPath]
  | succ n ih =>
    intro p hp
    have e : d0 :: tauPath T d0 (n + 1) = (d0 :: tauPath T d0 n) ++ [(tauP T ^ (n + 1)) d0] := by
      simp [tauPath, List.range_succ]
    rw [e] at hp
    cases n with
    | zero =>
      simp [tauPath] at hp
      exact ⟨0, by omega, by rw [hp]; simp⟩
    | succ n =>
      have e2 : d0 :: tauPath T d0 (n + 1) =
          (d0 :: tauPath T d0 n) ++ [(tauP T ^ (n + 1)) d0] := by
        simp [tauPath, List.range_succ]
      rw [e2, List.append_assoc, List.singleton_append, pairs_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [← e2] at hp
        obtain ⟨i, hi, rfl⟩ := ih p hp
        exact ⟨i, by omega, rfl⟩
      · simp at hp
        exact ⟨n + 1, by omega, by rw [hp]⟩

/-- **The start of the walk**: a plane bipartite map (every edge joins a
row and a column), the landing dart `d₀` at a row, and `n` steps of `τ`
that do not return to `d₀` before the last one. -/
theorem inv_start {β : Type} [DecidableEq β] (T : PermutationSystem D)
    (plane : T.planarEulerMeasure = 0) (hinv : Function.Involutive T.right)
    (hfix : ∀ x, T.right x ≠ x) (row : D → Bool) (hrow : ∀ z, row (T.left z) = row z)
    (hbip : ∀ z, row (T.right z) = !row z) (o : D → β) (ho : Function.Injective o) {d0 : D}
    (hd0 : row d0 = true) {n : ℕ} (hn : ∀ i, 1 ≤ i → i < n → (tauP T ^ i) d0 ≠ d0) :
    Inv T row o none d0 (tauPath T d0 n) := by
  have hrowτ : ∀ w, row (tauP T w) = row w := by
    intro w
    rw [tauP_apply, hbip, fOf, ← hrow, Equiv.apply_symm_apply, tOf, hbip, hrow]
    simp
  have hrowpow : ∀ i : ℕ, row ((tauP T ^ i) d0) = true := by
    intro i
    induction i with
    | zero => simpa using hd0
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hrowτ, ih]
  have hdist : ∀ i j, 1 ≤ i → i < j → j ≤ n → (tauP T ^ i) d0 ≠ (tauP T ^ j) d0 := by
    intro i j hi hij hj e
    apply hn (j - i) (by omega) (by omega)
    have : (tauP T ^ j) d0 = (tauP T ^ i) ((tauP T ^ (j - i)) d0) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
    rw [this] at e
    exact ((tauP T ^ i).injective e).symm
  refine ⟨plane, hinv, hfix, hrow, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (by simp), ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := pairs_tauPath T d0 n p hp
    simp only
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact trans_tauP hinv _
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hd0
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact hrowpow _
  · intro p hp
    obtain ⟨i, _, rfl⟩ := pairs_tauPath T d0 n p hp
    simp only [zOf]
    rw [hbip, hrow, hrowpow]; rfl
  · rw [tauPath, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hdist (i + 1) (j + 1) (by omega) (by omega) (by omega) e
    · exact hdist (j + 1) (i + 1) (by omega) (by omega) (by omega) e.symm
  · intro hm
    rw [tauPath, List.dropLast_eq_take, List.length_map, List.length_range, ← List.map_take,
      List.take_range, List.mem_map] at hm
    obtain ⟨i, hi, e⟩ := hm
    simp only [List.mem_range] at hi
    exact hn (i + 1) (by omega) (by omega) e
  · intro p hp heq hne
    exact absurd (ho heq) hne

end Start

end SymPlGH.Hardness.Sorted.ThreadWalk
