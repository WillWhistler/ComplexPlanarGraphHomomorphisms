module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.Group.Action.Defs

/-!
# The two ends of a path of letters in a graph of degree two (Section 14.10, Lemma 14.40)

A list of joins `L` (pairs of letters) is a multigraph; the incidence of a letter `v` towards a test `P` counts the
joins at `v` whose other letter passes `P` (`incTo`). In a graph where every letter has at most two incidences, every
letter that is no dead end has exactly two, and the neighbour of a dead end is a marker leaf (a marker, or a letter
joined to a marker), let `xs` be a path of distinct letters, joined one after the other, that holds no marker leaf.
When the first letter of `xs` reaches two distinct markers, the path is left at each of its two ends, by a join to a
letter off the path, and from there two distinct markers are reached without meeting the path again
(`pathEnds_reach`); a path of one letter is left by two different joins.

The proof counts incidences. The joins that leave the path (from a letter of the path to a letter off it) are at its
two ends, at most one at each end of a path of two letters or more and at most two at a path of one letter; since
every letter of the path has two incidences, their number is even, and it is positive since a marker off the path is
reached. So each end is left once (`leave_count`). In the part `K` reached from the letter `z` where the path is left
at one end, without meeting the path, the incidences inside `K` add up to an even number; when `K` holds no dead end,
every letter of `K` has two incidences, so the joins between `K` and the path are even in number. They are at most
two, the join to `z` is one of them, so the letter where the path is left at its other end lies in `K`
(`reach_dead_or_other`). A dead end of `K` gives a marker of `K`.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

section RibbonGraph

variable {α : Type} [DecidableEq α] (L : List (α × α))

/-- **Two letters joined** in the list of joins, in one direction or the other. -/
def JoinAdj (u v : α) : Prop := (u, v) ∈ L ∨ (v, u) ∈ L

/-- **The incidences of `v` towards the test `P`**: the joins at `v` whose other letter passes `P`, counted at
either side. -/
def incTo (P : α → Bool) (v : α) : ℕ :=
  L.countP (fun pr => pr.1 == v && P pr.2) + L.countP (fun pr => pr.2 == v && P pr.1)

/-- **The incidences of `v`.** -/
def incAll (v : α) : ℕ := incTo L (fun _ => true) v

/-- **Joins between letters off the path `xs`.** -/
def OffAdj (xs : List α) (u v : α) : Prop := JoinAdj L u v ∧ u ∉ xs ∧ v ∉ xs

variable {L}

theorem joinAdj_symm {u v : α} (h : JoinAdj L u v) : JoinAdj L v u := h.symm

theorem offAdj_symm {xs : List α} {u v : α} (h : OffAdj L xs u v) : OffAdj L xs v u :=
  ⟨joinAdj_symm h.1, h.2.2, h.2.1⟩

theorem offReach_symm {xs : List α} {u v : α} (h : Relation.ReflTransGen (OffAdj L xs) u v) :
    Relation.ReflTransGen (OffAdj L xs) v u :=
by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (offAdj_symm hab) ih

/-! ## Counting -/

theorem countP_split (p q : α × α → Bool) (l : List (α × α)) :
    l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.countP_cons, ih]
      cases p a <;> cases q a <;> simp <;> omega

theorem incAll_split (P : α → Bool) (v : α) : incAll L v = incTo L P v + incTo L (fun u => !P u) v := by
  unfold incAll incTo
  rw [countP_split (fun pr => pr.1 == v && true) (fun pr => P pr.2),
    countP_split (fun pr => pr.2 == v && true) (fun pr => P pr.1)]
  simp only [Bool.and_true]
  omega

/-- The sum over a finite set of letters of the joins whose first letter is that letter. -/
theorem sum_countP_fst (S : Finset α) (Q : α × α → Bool) (l : List (α × α)) :
    ∑ v ∈ S, l.countP (fun pr => pr.1 == v && Q pr) = l.countP (fun pr => decide (pr.1 ∈ S) && Q pr) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.countP_cons, Finset.sum_add_distrib, ih]
      congr 1
      by_cases hq : Q a = true
      · by_cases ha : a.1 ∈ S
        · simp [hq, ha, Finset.sum_ite_eq]
        · simp only [hq, Bool.and_true, beq_iff_eq, ha, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Finset.sum_eq_zero fun v hv => by
            simp only [ite_eq_right_iff, one_ne_zero, imp_false]
            rintro rfl; exact ha hv
      · simp [hq]

theorem sum_countP_snd (S : Finset α) (Q : α × α → Bool) (l : List (α × α)) :
    ∑ v ∈ S, l.countP (fun pr => pr.2 == v && Q pr) = l.countP (fun pr => decide (pr.2 ∈ S) && Q pr) := by
  have := sum_countP_fst (S := S) (Q := fun pr => Q (pr.2, pr.1)) (l.map fun pr => (pr.2, pr.1))
  simpa [List.countP_map, Function.comp_def] using this

theorem sum_incTo (S : Finset α) (P : α → Bool) :
    ∑ v ∈ S, incTo L P v =
      L.countP (fun pr => decide (pr.1 ∈ S) && P pr.2) + L.countP (fun pr => decide (pr.2 ∈ S) && P pr.1) := by
  unfold incTo
  rw [Finset.sum_add_distrib, sum_countP_fst S (fun pr => P pr.2), sum_countP_snd S (fun pr => P pr.1)]

theorem countP_lt_of {p q : α × α → Bool} (h : ∀ x ∈ L, p x = true → q x = true) {y : α × α} (hy : y ∈ L)
    (hq : q y = true) (hp : p y = false) : L.countP p < L.countP q := by
  rw [countP_split q p L]
  have h1 : L.countP p ≤ L.countP (fun x => q x && p x) :=
    List.countP_mono_left fun x hx hpx => by simp [h x hx hpx, hpx]
  have h2 : 0 < L.countP (fun x => q x && !p x) := List.countP_pos_iff.mpr ⟨y, hy, by simp [hq, hp]⟩
  omega

theorem countP_or_le' (p q : α × α → Bool) (l : List (α × α)) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega

/-- **Distinct neighbours passing `P` give as many incidences.** -/
theorem length_le_incTo {P : α → Bool} {v : α} : ∀ {us : List α}, us.Nodup → (∀ u ∈ us, JoinAdj L v u ∧ P u = true ∧ u ≠ v) →
    us.length ≤ incTo L P v := by
  intro us hnd hus
  -- one join for every neighbour
  have hpick : ∀ u ∈ us, ∃ pr ∈ L, (pr = (v, u) ∨ pr = (u, v)) := fun u hu => by
    rcases (hus u hu).1 with h | h
    exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  choose f hfL hf using hpick
  let other : α × α → α := fun pr => if pr.1 = v then pr.2 else pr.1
  have hother : ∀ u (hu : u ∈ us), other (f u hu) = u := fun u hu => by
    rcases hf u hu with h | h <;> rw [h] <;> simp [other, (hus u hu).2.2]
  let es : List (α × α) := us.attach.map fun u => f u.1 u.2
  have hes : es.Nodup := by
    refine (List.nodup_attach.mpr hnd).map ?_
    intro a b hab
    apply Subtype.ext
    rw [← hother a.1 a.2, ← hother b.1 b.2]
    exact congrArg other hab
  have hsat : ∀ pr ∈ es, pr ∈ L ∧ ((pr.1 == v && P pr.2) || (pr.2 == v && P pr.1)) = true := by
    intro pr hpr
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := List.mem_map.mp hpr
    refine ⟨hfL u hu, ?_⟩
    rcases hf u hu with h | h <;> rw [h] <;> simp [(hus u hu).2.1]
  have h1 : es.length ≤ L.countP (fun pr => (pr.1 == v && P pr.2) || (pr.2 == v && P pr.1)) := by
    rw [List.countP_eq_length_filter]
    exact (List.subperm_of_subset hes fun pr hpr => List.mem_filter.mpr (hsat pr hpr)).length_le
  have h2 : L.countP (fun pr => (pr.1 == v && P pr.2) || (pr.2 == v && P pr.1)) ≤ incTo L P v :=
    countP_or_le' _ _ L
  have : es.length = us.length := by simp [es]
  omega

theorem incTo_pos {P : α → Bool} {v : α} (h : 0 < incTo L P v) : ∃ u, JoinAdj L v u ∧ P u = true := by
  unfold incTo at h
  rcases Nat.eq_zero_or_pos (L.countP fun pr => pr.1 == v && P pr.2) with h0 | h0
  · rw [h0, Nat.zero_add] at h
    obtain ⟨pr, hpr, hp⟩ := List.countP_pos_iff.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨pr.1, Or.inr (by simpa using hpr), hp⟩
  · obtain ⟨pr, hpr, hp⟩ := List.countP_pos_iff.mp h0
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨pr.2, Or.inl (by simpa using hpr), hp⟩

theorem one_le_incTo {P : α → Bool} {v u : α} (h : JoinAdj L v u) (hP : P u = true) : 1 ≤ incTo L P v := by
  unfold incTo
  rcases h with h | h
  · have : 0 < L.countP (fun pr => pr.1 == v && P pr.2) := List.countP_pos_iff.mpr ⟨_, h, by simp [hP]⟩
    omega
  · have : 0 < L.countP (fun pr => pr.2 == v && P pr.1) := List.countP_pos_iff.mpr ⟨_, h, by simp [hP]⟩
    omega

theorem reach_leaves {xs : List α} {x a : α} (h : Relation.ReflTransGen (JoinAdj L) x a) (hx : x ∈ xs)
    (ha : a ∉ xs) : ∃ v ∈ xs, ∃ u, JoinAdj L v u ∧ u ∉ xs := by
  induction h with
  | refl => exact absurd hx ha
  | @tail b c _ hbc ih =>
      by_cases hb : b ∈ xs
      · exact ⟨b, hb, c, hbc, ha⟩
      · exact ih hb

theorem offReach_not_mem {xs : List α} {z v : α} (hz : z ∉ xs) (h : Relation.ReflTransGen (OffAdj L xs) z v) :
    v ∉ xs := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, -, hb⟩
  · exact hz
  · exact hb.2.2

theorem offReach_mem_ends {z v : α} {xs : List α} (hz : z ∈ (L.map Prod.fst ++ L.map Prod.snd).toFinset)
    (h : Relation.ReflTransGen (OffAdj L xs) z v) : v ∈ (L.map Prod.fst ++ L.map Prod.snd).toFinset := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, -, hb⟩
  · exact hz
  · simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map]
    rcases hb.1 with h | h
    · exact Or.inr ⟨_, h, rfl⟩
    · exact Or.inl ⟨_, h, rfl⟩

theorem mem_ends_of_adj {v u : α} (h : JoinAdj L v u) : v ∈ (L.map Prod.fst ++ L.map Prod.snd).toFinset := by
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map]
  rcases h with h | h
  · exact Or.inl ⟨_, h, rfl⟩
  · exact Or.inr ⟨_, h, rfl⟩

/-- **The letters reached from a set of exits**: when every join leaving the path ends at an exit, every letter
reached from the path is on the path or reached from an exit without meeting the path. -/
theorem reach_exits {xs : List α} {A : List α} (hA : ∀ e ∈ A, e ∉ xs)
    (hex : ∀ v ∈ xs, ∀ u, JoinAdj L v u → u ∉ xs → u ∈ A) {x : α} (hx : x ∈ xs) :
    ∀ {v}, Relation.ReflTransGen (JoinAdj L) x v → v ∈ xs ∨ ∃ e ∈ A, Relation.ReflTransGen (OffAdj L xs) e v := by
  intro v h
  induction h with
  | refl => exact Or.inl hx
  | @tail b c _ hbc ih =>
      by_cases hc : c ∈ xs
      · exact Or.inl hc
      · rcases ih with hb | ⟨e, he, hr⟩
        · exact Or.inr ⟨c, hex b hb c hbc hc, Relation.ReflTransGen.refl⟩
        · exact Or.inr ⟨e, he, hr.tail ⟨hbc, offReach_not_mem (hA e he) hr, hc⟩⟩

/-- **The part reached from one end holds a dead end, or reaches the other end** (the handshake count in the part
`K` reached from `z` off the path). -/
theorem reach_dead_or_other {xs : List α} {D : α → Prop}
    (hreg : ∀ v u, JoinAdj L v u → ¬ D v → incAll L v = 2)
    (hT : L.countP (fun pr => decide (pr.1 ∈ xs) && !decide (pr.2 ∈ xs)) +
      L.countP (fun pr => decide (pr.2 ∈ xs) && !decide (pr.1 ∈ xs)) ≤ 2)
    {z w ez ew : α} (hz : z ∉ xs) (hwx : w ∉ xs) (hez : ez ∈ xs) (hew : ew ∈ xs) (hzA : JoinAdj L ez z)
    (hwA : JoinAdj L ew w) (hzw : ¬ Relation.ReflTransGen (OffAdj L xs) z w) :
    ∃ v, Relation.ReflTransGen (OffAdj L xs) z v ∧ D v := by
  classical
  by_contra hnd
  push Not at hnd
  set U := (L.map Prod.fst ++ L.map Prod.snd).toFinset with hU
  set K := U.filter (fun v => Relation.ReflTransGen (OffAdj L xs) z v) with hKdef
  have hzU : z ∈ U := mem_ends_of_adj (joinAdj_symm hzA)
  have hK : ∀ v, v ∈ K ↔ Relation.ReflTransGen (OffAdj L xs) z v := fun v => by
    rw [hKdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨offReach_mem_ends hzU h, h⟩⟩
  have hKx : ∀ v ∈ K, v ∉ xs := fun v hv => offReach_not_mem hz ((hK v).mp hv)
  have hdeg : ∀ v ∈ K, incAll L v = 2 := by
    intro v hv
    have hr := (hK v).mp hv
    have hex : ∃ u, JoinAdj L v u := by
      rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, -, hb⟩
      · exact ⟨ez, joinAdj_symm hzA⟩
      · exact ⟨b, joinAdj_symm hb.1⟩
    obtain ⟨u, hu⟩ := hex
    exact hreg v u hu (hnd v hr)
  -- the incidences inside `K`
  have hin : ∑ v ∈ K, incTo L (fun u => !decide (u ∈ xs)) v = ∑ v ∈ K, incTo L (fun u => decide (u ∈ K)) v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have key : ∀ u, JoinAdj L v u → ((!decide (u ∈ xs)) = decide (u ∈ K)) := by
      intro u hvu
      by_cases hu : u ∈ xs
      · have : u ∉ K := fun h => hKx u h hu
        simp [hu, this]
      · have : u ∈ K := (hK u).mpr (((hK v).mp hv).tail ⟨hvu, hKx v hv, hu⟩)
        simp [hu, this]
    unfold incTo
    congr 1
    · refine List.countP_congr fun pr hpr => ?_
      by_cases h1 : pr.1 = v
      · have : JoinAdj L v pr.2 := Or.inl (by rw [← h1]; exact hpr)
        simp [h1, key _ this]
      · simp [h1]
    · refine List.countP_congr fun pr hpr => ?_
      by_cases h1 : pr.2 = v
      · have : JoinAdj L v pr.1 := Or.inr (by rw [← h1]; exact hpr)
        simp [h1, key _ this]
      · simp [h1]
  have hinK := sum_incTo (L := L) K (fun u => decide (u ∈ K))
  have hsym : L.countP (fun pr => decide (pr.1 ∈ K) && decide (pr.2 ∈ K)) =
      L.countP (fun pr => decide (pr.2 ∈ K) && decide (pr.1 ∈ K)) :=
    List.countP_congr fun pr _ => by rw [Bool.and_comm]
  have hS := sum_incTo (L := L) K (fun u => decide (u ∈ xs))
  have hall : ∑ v ∈ K, incAll L v = ∑ v ∈ K, incTo L (fun u => decide (u ∈ xs)) v +
      ∑ v ∈ K, incTo L (fun u => !decide (u ∈ xs)) v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => incAll_split _ v
  have h2 : ∑ v ∈ K, incAll L v = 2 * K.card := by
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
  -- the joins between `K` and the path
  have A1 : L.countP (fun pr => decide (pr.1 ∈ K) && decide (pr.2 ∈ xs)) ≤
      L.countP (fun pr => decide (pr.2 ∈ xs) && !decide (pr.1 ∈ xs)) :=
    List.countP_mono_left fun pr _ h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.2, hKx _ h.1]
  have A2 : L.countP (fun pr => decide (pr.2 ∈ K) && decide (pr.1 ∈ xs)) ≤
      L.countP (fun pr => decide (pr.1 ∈ xs) && !decide (pr.2 ∈ xs)) :=
    List.countP_mono_left fun pr _ h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.2, hKx _ h.1]
  have hwK : w ∉ K := fun h => hzw ((hK w).mp h)
  have strict : L.countP (fun pr => decide (pr.1 ∈ K) && decide (pr.2 ∈ xs)) +
      L.countP (fun pr => decide (pr.2 ∈ K) && decide (pr.1 ∈ xs)) <
      L.countP (fun pr => decide (pr.1 ∈ xs) && !decide (pr.2 ∈ xs)) +
      L.countP (fun pr => decide (pr.2 ∈ xs) && !decide (pr.1 ∈ xs)) := by
    rcases hwA with h | h
    · have := countP_lt_of (L := L) (p := fun pr => decide (pr.2 ∈ K) && decide (pr.1 ∈ xs))
        (q := fun pr => decide (pr.1 ∈ xs) && !decide (pr.2 ∈ xs))
        (fun pr _ h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          simp [h.2, hKx _ h.1]) h (by simp [hew, hwx]) (by simp [hwK])
      omega
    · have := countP_lt_of (L := L) (p := fun pr => decide (pr.1 ∈ K) && decide (pr.2 ∈ xs))
        (q := fun pr => decide (pr.2 ∈ xs) && !decide (pr.1 ∈ xs))
        (fun pr _ h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          simp [h.2, hKx _ h.1]) h (by simp [hew, hwx]) (by simp [hwK])
      omega
  have hzK : z ∈ K := (hK z).mpr Relation.ReflTransGen.refl
  have pos : 1 ≤ L.countP (fun pr => decide (pr.1 ∈ K) && decide (pr.2 ∈ xs)) +
      L.countP (fun pr => decide (pr.2 ∈ K) && decide (pr.1 ∈ xs)) := by
    rcases hzA with h | h
    · have : 0 < L.countP (fun pr => decide (pr.2 ∈ K) && decide (pr.1 ∈ xs)) :=
        List.countP_pos_iff.mpr ⟨_, h, by simp [hzK, hez]⟩
      omega
    · have : 0 < L.countP (fun pr => decide (pr.1 ∈ K) && decide (pr.2 ∈ xs)) :=
        List.countP_pos_iff.mpr ⟨_, h, by simp [hzK, hez]⟩
      omega
  omega

section Ends

variable {xs : List α} (hne : xs ≠ []) {D Mk MkL : α → Prop}

/-- A dead end reached from `z` off the path gives a marker reached from `z` off the path. -/
theorem marker_of_dead (hD : ∀ v u, D v → JoinAdj L v u → MkL u)
    (hMkL : ∀ u, MkL u → u ∉ xs ∧ (Mk u ∨ ∃ a, Mk a ∧ JoinAdj L u a)) (hMk : ∀ a, Mk a → a ∉ xs)
    {z e v : α} (hez : JoinAdj L e z) (he : e ∈ xs) (hz : z ∉ xs)
    (hr : Relation.ReflTransGen (OffAdj L xs) z v) (hv : D v) :
    ∃ a, Mk a ∧ Relation.ReflTransGen (OffAdj L xs) z a := by
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, hzb, hb⟩
  · exact absurd he (hMkL e (hD v e hv (joinAdj_symm hez))).1
  · have hm := hMkL b (hD v b hv (joinAdj_symm hb.1))
    rcases hm.2 with hk | ⟨a, ha, hba⟩
    · exact ⟨b, hk, hzb⟩
    · exact ⟨a, ha, hzb.tail ⟨hba, hm.1, hMk a ha⟩⟩

/-- **The two ends of a path are left, and two distinct markers are reached from them off the path.** -/
theorem pathEnds_reach (hnd : xs.Nodup) (hch : xs.IsChain (JoinAdj L))
    (hreg : ∀ v u, JoinAdj L v u → ¬ D v → incAll L v = 2)
    (hD : ∀ v u, D v → JoinAdj L v u → MkL u)
    (hMkL : ∀ u, MkL u → u ∉ xs ∧ (Mk u ∨ ∃ a, Mk a ∧ JoinAdj L u a)) (hMk : ∀ a, Mk a → a ∉ xs)
    (hOD : ∀ v ∈ xs, ¬ D v)
    (hab : ∃ a b, a ≠ b ∧ Mk a ∧ Mk b ∧ Relation.ReflTransGen (JoinAdj L) (xs.head hne) a ∧
      Relation.ReflTransGen (JoinAdj L) (xs.head hne) b) :
    ∃ a b z₁ z₂, a ≠ b ∧ Mk a ∧ Mk b ∧ JoinAdj L (xs.head hne) z₁ ∧ JoinAdj L (xs.getLast hne) z₂ ∧
      z₁ ∉ xs ∧ z₂ ∉ xs ∧ (xs.length = 1 → z₁ ≠ z₂) ∧
      Relation.ReflTransGen (OffAdj L xs) z₁ a ∧ Relation.ReflTransGen (OffAdj L xs) z₂ b := by
  classical
  obtain ⟨a₀, b₀, hab₀, ha₀, hb₀, hra₀, hrb₀⟩ := hab
  set m := xs.length with hm
  have hm0 : 0 < m := List.length_pos_iff.mpr hne
  have hhead : xs.head hne = xs[0] := List.head_eq_getElem hne
  have hlast : xs.getLast hne = xs[m - 1] := List.getLast_eq_getElem hne
  have hcj : ∀ i (hi : i + 1 < m), JoinAdj L xs[i] xs[i + 1] := List.isChain_iff_getElem.mp hch
  have hinj : ∀ i j (hi : i < m) (hj : j < m), xs[i] = xs[j] → i = j := fun i j hi hj h =>
    (hnd.getElem_inj_iff).mp h
  have hhx : xs.head hne ∈ xs := List.head_mem hne
  have hlx : xs.getLast hne ∈ xs := List.getLast_mem hne
  -- every letter of the path has two incidences
  have hhn : ∃ u, JoinAdj L (xs.head hne) u := by
    rcases Relation.ReflTransGen.cases_head hra₀ with h | ⟨c, hc, -⟩
    · rw [h] at hhx; exact absurd hhx (hMk a₀ ha₀)
    · exact ⟨c, hc⟩
  have hneigh : ∀ v ∈ xs, ∃ u, JoinAdj L v u := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases h1 : i + 1 < m
    · exact ⟨_, hcj i h1⟩
    · by_cases h0 : 0 < i
      · have := hcj (i - 1) (by omega)
        simp only [show i - 1 + 1 = i by omega] at this
        exact ⟨_, joinAdj_symm this⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [← hhead]; exact hhn
  have hdeg : ∀ v ∈ xs, incAll L v = 2 := fun v hv =>
    let ⟨u, hu⟩ := hneigh v hv; hreg v u hu (hOD v hv)
  -- the incidences towards the path and off it
  have hsplit : ∀ v, incAll L v = incTo L (fun u => decide (u ∈ xs)) v + incTo L (fun u => !decide (u ∈ xs)) v :=
    fun v => incAll_split _ v
  have hoff1 : ∀ v ∈ xs, ∀ u, JoinAdj L v u → u ∉ xs → 1 ≤ incTo L (fun u => !decide (u ∈ xs)) v :=
    fun v hv u h hu => one_le_incTo h (by simp [hu])
  have hne_ij : ∀ i j (hi : i < m) (hj : j < m), i ≠ j → xs[i] ≠ xs[j] := fun i j hi hj h e => h (hinj i j hi hj e)
  have hO_next : ∀ i (hi : i + 1 < m), 1 ≤ incTo L (fun u => decide (u ∈ xs)) xs[i] := fun i hi =>
    one_le_incTo (hcj i hi) (by simp)
  have hprev : ∀ i (hi : i < m), 0 < i → JoinAdj L xs[i] xs[i - 1] := by
    intro i hi h0
    have := hcj (i - 1) (by omega)
    simp only [show i - 1 + 1 = i by omega] at this
    exact joinAdj_symm this
  have hO_prev : ∀ i (hi : i < m), 0 < i → 1 ≤ incTo L (fun u => decide (u ∈ xs)) xs[i] := fun i hi h0 =>
    one_le_incTo (hprev i hi h0) (by simp)
  have hO_int : ∀ i (hi : i + 1 < m), 0 < i → 2 ≤ incTo L (fun u => decide (u ∈ xs)) xs[i] := by
    intro i hi h0
    have := length_le_incTo (L := L) (P := fun u => decide (u ∈ xs)) (v := xs[i]) (us := [xs[i - 1], xs[i + 1]])
      (by simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
          and_true]; exact hne_ij _ _ _ _ (by omega))
      (by
        intro u hu
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨hprev i (by omega) h0, by simp, hne_ij _ _ _ _ (by omega)⟩
        · exact ⟨hcj i hi, by simp, hne_ij _ _ _ _ (by omega)⟩)
    simpa using this
  -- the joins leaving the path are at its ends
  have hloc : ∀ v ∈ xs, ∀ u, JoinAdj L v u → u ∉ xs → v = xs.head hne ∨ v = xs.getLast hne := by
    intro v hv u h hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases h0 : 0 < i
    · by_cases h1 : i + 1 < m
      · have := hO_int i h1 h0
        have := hoff1 _ hv u h hu
        have := hsplit xs[i]
        have := hdeg _ hv
        omega
      · right; rw [hlast]; congr 1; omega
    · left; rw [hhead]; congr 1; omega
  have hNh2 : 2 ≤ m → incTo L (fun u => !decide (u ∈ xs)) (xs.head hne) ≤ 1 := by
    intro h2
    have := hO_next 0 (by omega)
    have := hsplit (xs.head hne)
    have := hdeg _ hhx
    rw [hhead] at *
    omega
  have hNl2 : 2 ≤ m → incTo L (fun u => !decide (u ∈ xs)) (xs.getLast hne) ≤ 1 := by
    intro h2
    have := hO_prev (m - 1) (by omega) (by omega)
    have := hsplit (xs.getLast hne)
    have := hdeg _ hlx
    rw [hlast] at *
    omega
  -- the number of joins leaving the path
  set T := L.countP (fun pr => decide (pr.1 ∈ xs) && !decide (pr.2 ∈ xs)) +
    L.countP (fun pr => decide (pr.2 ∈ xs) && !decide (pr.1 ∈ xs)) with hTdef
  have hTsum : ∑ v ∈ xs.toFinset, incTo L (fun u => !decide (u ∈ xs)) v = T := by
    rw [sum_incTo]
    simp only [List.mem_toFinset]
    rfl
  have hOsum : ∑ v ∈ xs.toFinset, incTo L (fun u => decide (u ∈ xs)) v =
      2 * L.countP (fun pr => decide (pr.1 ∈ xs) && decide (pr.2 ∈ xs)) := by
    rw [sum_incTo]
    simp only [List.mem_toFinset]
    have : L.countP (fun pr => decide (pr.2 ∈ xs) && decide (pr.1 ∈ xs)) =
        L.countP (fun pr => decide (pr.1 ∈ xs) && decide (pr.2 ∈ xs)) :=
      List.countP_congr fun pr _ => by rw [Bool.and_comm]
    omega
  have hAsum : ∑ v ∈ xs.toFinset, incAll L v = 2 * xs.toFinset.card := by
    rw [Finset.sum_congr rfl (fun v hv => hdeg v (List.mem_toFinset.mp hv)), Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hTeven : T % 2 = 0 := by
    have : ∑ v ∈ xs.toFinset, incAll L v = ∑ v ∈ xs.toFinset, incTo L (fun u => decide (u ∈ xs)) v +
        ∑ v ∈ xs.toFinset, incTo L (fun u => !decide (u ∈ xs)) v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hsplit v
    omega
  have hTpos : 1 ≤ T := by
    obtain ⟨v, hv, u, h, hu⟩ := reach_leaves hra₀ hhx (hMk a₀ ha₀)
    rw [← hTsum]
    exact (hoff1 v hv u h hu).trans (Finset.single_le_sum (f := fun v => incTo L (fun u => !decide (u ∈ xs)) v)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hv))
  have hTends : T = ∑ v ∈ ({xs.head hne, xs.getLast hne} : Finset α), incTo L (fun u => !decide (u ∈ xs)) v := by
    rw [← hTsum]
    symm
    refine Finset.sum_subset (fun v hv => ?_) (fun v hv hv' => ?_)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hhx, hlx]
    · by_contra hpos
      obtain ⟨u, h, hu⟩ := incTo_pos (Nat.pos_of_ne_zero hpos)
      rcases hloc v (List.mem_toFinset.mp hv) u h (by simpa using hu) with rfl | rfl <;> simp at hv'
  -- the letters where the path is left
  have hcN2 : ∀ v ∈ xs, incTo L (fun u => !decide (u ∈ xs)) v ≤ 2 := fun v hv => by
    have := hsplit v; have := hdeg v hv; omega
  have hexits : ∃ w z, JoinAdj L (xs.head hne) w ∧ w ∉ xs ∧ JoinAdj L (xs.getLast hne) z ∧ z ∉ xs ∧
      (m = 1 → w ≠ z) ∧ (∀ v ∈ xs, ∀ u, JoinAdj L v u → u ∉ xs → u = w ∨ u = z) ∧ T ≤ 2 := by
    by_cases h2 : 2 ≤ m
    · have hhl : xs.head hne ≠ xs.getLast hne := by
        rw [hhead, hlast]; exact hne_ij _ _ _ _ (by omega)
      rw [Finset.sum_pair hhl] at hTends
      have e1 := hNh2 h2
      have e2 := hNl2 h2
      have f1 : 0 < incTo L (fun u => !decide (u ∈ xs)) (xs.head hne) := by omega
      have f2 : 0 < incTo L (fun u => !decide (u ∈ xs)) (xs.getLast hne) := by omega
      obtain ⟨w, hw, hwx⟩ := incTo_pos f1
      obtain ⟨z, hz, hzx⟩ := incTo_pos f2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hwx hzx
      refine ⟨w, z, hw, hwx, hz, hzx, fun h => by omega, fun v hv u h hu => ?_, by omega⟩
      rcases hloc v hv u h hu with rfl | rfl
      · left
        by_contra hne'
        have := length_le_incTo (L := L) (P := fun u => !decide (u ∈ xs)) (v := xs.head hne) (us := [w, u])
          (by simp [Ne.symm hne'])
          (by
            intro u' hu'
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu'
            rcases hu' with rfl | rfl
            · exact ⟨hw, by simp [hwx], fun e => hwx (e ▸ hhx)⟩
            · exact ⟨h, by simp [hu], fun e => hu (e ▸ hhx)⟩)
        simp at this; omega
      · right
        by_contra hne'
        have := length_le_incTo (L := L) (P := fun u => !decide (u ∈ xs)) (v := xs.getLast hne) (us := [z, u])
          (by simp [Ne.symm hne'])
          (by
            intro u' hu'
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu'
            rcases hu' with rfl | rfl
            · exact ⟨hz, by simp [hzx], fun e => hzx (e ▸ hlx)⟩
            · exact ⟨h, by simp [hu], fun e => hu (e ▸ hlx)⟩)
        simp at this; omega
    · have hm1 : m = 1 := by omega
      have hhl : xs.head hne = xs.getLast hne := by
        rw [hhead, hlast]; congr 1; omega
      rw [← hhl, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton] at hTends
      have e1 := hcN2 _ hhx
      have f1 : 0 < incTo L (fun u => !decide (u ∈ xs)) (xs.head hne) := by omega
      obtain ⟨z, hz, hzx⟩ := incTo_pos f1
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hzx
      have hall : ∀ v ∈ xs, v = xs.head hne := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        rw [hhead]; congr 1; omega
      by_cases hw : ∃ w, JoinAdj L (xs.head hne) w ∧ w ∉ xs ∧ w ≠ z
      · obtain ⟨w, hw, hwx, hwz⟩ := hw
        refine ⟨w, z, hw, hwx, hhl ▸ hz, hzx, fun _ => hwz, fun v hv u h hu => ?_, by omega⟩
        rw [hall v hv] at h
        by_contra hne'
        simp only [not_or] at hne'
        have := length_le_incTo (L := L) (P := fun u => !decide (u ∈ xs)) (v := xs.head hne) (us := [w, z, u])
          (by simp [hwz, Ne.symm hne'.1, Ne.symm hne'.2])
          (by
            intro u' hu'
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu'
            rcases hu' with rfl | rfl | rfl
            · exact ⟨hw, by simp [hwx], fun e => hwx (e ▸ hhx)⟩
            · exact ⟨hz, by simp [hzx], fun e => hzx (e ▸ hhx)⟩
            · exact ⟨h, by simp [hu], fun e => hu (e ▸ hhx)⟩)
        simp at this; omega
      · exfalso
        push Not at hw
        have hzN : ∀ u, JoinAdj L (xs.head hne) u → u ∉ xs → u = z := fun u h hu => by
          by_contra e; exact e (hw u h hu)
        have hzD : ¬ D z := fun hd => (hMkL _ (hD z _ hd (joinAdj_symm hz))).1 hhx
        have hz2 := hreg z _ (joinAdj_symm hz) hzD
        have hOz : incTo L (fun u => !decide (u ∈ xs)) (xs.head hne) ≤ incTo L (fun u => decide (u ∈ xs)) z := by
          unfold incTo
          beta_reduce
          have g1 : L.countP (fun pr => pr.1 == xs.head hne && !decide (pr.2 ∈ xs)) ≤
              L.countP (fun pr => pr.2 == z && decide (pr.1 ∈ xs)) :=
            List.countP_mono_left fun pr hpr h => by
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
                decide_eq_false_iff_not] at h
              have : pr.2 = z := hzN pr.2 (Or.inl (by rw [← h.1]; exact hpr)) h.2
              simp [this, h.1, hhx]
          have g2 : L.countP (fun pr => pr.2 == xs.head hne && !decide (pr.1 ∈ xs)) ≤
              L.countP (fun pr => pr.1 == z && decide (pr.2 ∈ xs)) :=
            List.countP_mono_left fun pr hpr h => by
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
                decide_eq_false_iff_not] at h
              have : pr.1 = z := hzN pr.1 (Or.inr (by rw [← h.1]; exact hpr)) h.2
              simp [this, h.1, hhx]
          omega
        have hsz := hsplit z
        have hzout : ∀ u, JoinAdj L z u → u ∈ xs := fun u h => by
          by_contra hu
          have := one_le_incTo (L := L) (P := fun u => !decide (u ∈ xs)) h (by simp [hu])
          omega
        have hrz : ∀ v, Relation.ReflTransGen (OffAdj L xs) z v → v = z := by
          intro v h
          induction h with
          | refl => rfl
          | @tail b c _ hbc ih => subst ih; exact absurd (hzout c hbc.1) hbc.2.2
        have hex : ∀ v ∈ xs, ∀ u, JoinAdj L v u → u ∉ xs → u ∈ [z] := fun v hv u h hu => by
          rw [hall v hv] at h; simp [hzN u h hu]
        have ra := reach_exits (A := [z]) (by simpa using hzx) hex hhx hra₀
        have rb := reach_exits (A := [z]) (by simpa using hzx) hex hhx hrb₀
        simp only [List.mem_singleton, exists_eq_left] at ra rb
        rcases ra with ha | ha
        · exact hMk a₀ ha₀ ha
        rcases rb with hb | hb
        · exact hMk b₀ hb₀ hb
        exact hab₀ ((hrz _ ha).trans (hrz _ hb).symm)
  obtain ⟨w, z, hw, hwx, hz, hzx, hwz, hex, hT⟩ := hexits
  by_cases hzw : Relation.ReflTransGen (OffAdj L xs) z w
  · have hex' : ∀ v ∈ xs, ∀ u, JoinAdj L v u → u ∉ xs → u ∈ [w, z] := fun v hv u h hu => by
      rcases hex v hv u h hu with rfl | rfl <;> simp
    have hA : ∀ e ∈ [w, z], e ∉ xs := by
      intro e he; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl; exacts [hwx, hzx]
    have ra := reach_exits hA hex' hhx hra₀
    have rb := reach_exits hA hex' hhx hrb₀
    have toW : ∀ {v}, (v ∈ xs ∨ ∃ e ∈ [w, z], Relation.ReflTransGen (OffAdj L xs) e v) → v ∉ xs →
        Relation.ReflTransGen (OffAdj L xs) w v := by
      intro v h hv
      rcases h with h | ⟨e, he, hr⟩
      · exact absurd h hv
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hr
        · exact (offReach_symm hzw).trans hr
    refine ⟨a₀, b₀, w, z, hab₀, ha₀, hb₀, hw, hz, hwx, hzx, hwz, toW ra (hMk a₀ ha₀), hzw.trans (toW rb (hMk b₀ hb₀))⟩
  · obtain ⟨v, hv, hvD⟩ := reach_dead_or_other hreg hT hzx hwx hlx hhx hz hw hzw
    obtain ⟨a, ha, hra⟩ := marker_of_dead hD hMkL hMk hz hlx hzx hv hvD
    have hwz' : ¬ Relation.ReflTransGen (OffAdj L xs) w z := fun h => hzw (offReach_symm h)
    obtain ⟨v', hv', hvD'⟩ := reach_dead_or_other hreg hT hwx hzx hhx hlx hw hz hwz'
    obtain ⟨b, hb, hrb⟩ := marker_of_dead hD hMkL hMk hw hhx hwx hv' hvD'
    have hba : b ≠ a := fun e => hzw (hra.trans (offReach_symm (e ▸ hrb)))
    exact ⟨b, a, w, z, hba, hb, ha, hw, hz, hwx, hzx, fun _ e => hzw (e ▸ Relation.ReflTransGen.refl), hrb, hra⟩
end Ends

end RibbonGraph

end SymPlGH.Paper.Section14Record
