module

public import SymPlGH.Hardness.Sorted.CyclesNet
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# (Corollary 27.11): simple cycles of a network

See Corollary 27.11. A simple cycle (`Net.Cycle`) is a cyclic
sequence of distinct vertices `x_0, …, x_{k-1}` and distinct links
`a_0, …, a_{k-1}` with `a_t` joining `x_t` and `x_{t+1}` (indices mod
`k`). A loop at a variable (`k = 1`) and a pair of parallel links
(`k = 2`) are cycles.

* `Net.Cycle.inc_iff`, `Net.Cycle.even_set`: the links of the cycle
  meet a vertex of the cycle in exactly the two links `a_{t-1}, a_t`, so
  the cycle has even degree everywhere.
* `Net.exists_cycle` (follow edges until a vertex repeats):
  every nonempty even set contains the links of a simple cycle.
* `Net.evenSet_sdiff`: deleting a cycle from an even set leaves an even
  set.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open scoped Classical

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable (N : Net Lk Cn V)

/-- The link `a` has an end at the vertex `x`. -/
def Inc (a : Lk) (x : Cn ⊕ V) : Prop := N.src a = x ∨ Sum.inr (N.tgt a) = x

/-- The link `a` joins `x` and `y`. -/
def Joins (a : Lk) (x y : Cn ⊕ V) : Prop :=
  (N.src a = x ∧ Sum.inr (N.tgt a) = y) ∨ (N.src a = y ∧ Sum.inr (N.tgt a) = x)

/-- The number of ends of `a` at the vertex `x`. -/
def ends (a : Lk) (x : Cn ⊕ V) : ℕ :=
  (if N.src a = x then 1 else 0) + (if Sum.inr (N.tgt a) = x then 1 else 0)

/-- The number of ends of a link at a variable is its end count there. -/
theorem ends_inr (a : Lk) (v : V) : N.ends a (.inr v) = N.endCount v a := by
  simp [ends, Net.endCount]

/-- The number of legs of a constraint whose links lie in `S` is the sum of the end counts of `S`
    at that constraint. -/
theorem card_legs_eq (S : Finset Lk) (c : Cn) :
    (Finset.univ.filter fun k => N.leg c k ∈ S).card = ∑ a ∈ S, N.ends a (.inl c) := by
  have hends : ∀ a, N.ends a (.inl c) = if N.src a = .inl c then 1 else 0 := fun a => by
    simp [ends]
  simp only [hends]
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun k _ => N.leg c k) (fun k hk => ?_) (fun k _ k' _ h => N.leg_inj c h)
    (fun a ha => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk, N.src_leg c k⟩
  · simp only [Finset.mem_filter] at ha
    obtain ⟨k, rfl⟩ := N.leg_of_src a c ha.2
    exact ⟨k, by simpa using ha.1, rfl⟩

/-- Even degree at every vertex, in terms of `ends`. -/
theorem evenSet_iff (S : Finset Lk) :
    N.EvenSet S ↔ ∀ x : Cn ⊕ V, Even (∑ a ∈ S, N.ends a x) := by
  constructor
  · rintro ⟨hc, hv⟩ (c | v)
    · rw [← N.card_legs_eq]; exact hc c
    · simp only [ends_inr]; exact hv v
  · intro h
    exact ⟨fun c => by rw [N.card_legs_eq]; exact h _, fun v => by
      have := h (.inr v); simpa only [ends_inr] using this⟩

/-- The difference of two nested even sets is even. -/
theorem evenSet_sdiff {S C : Finset Lk} (hS : N.EvenSet S) (hC : N.EvenSet C) (hCS : C ⊆ S) :
    N.EvenSet (S \ C) := by
  rw [evenSet_iff] at *
  intro x
  have h := Finset.sum_sdiff hCS (f := fun a => N.ends a x)
  have h1 := hS x
  have h2 := hC x
  rw [← h] at h1
  exact (Nat.even_add.mp h1).mpr h2

/-- The next index modulo `k`. -/
def nxt {k : ℕ} (t : Fin k) : Fin k := ⟨(t.val + 1) % k, Nat.mod_lt _ t.pos⟩

/-- **A simple cycle** of a network. -/
structure Cycle where
  k : ℕ
  pos : 0 < k
  vtx : Fin k → Cn ⊕ V
  lnk : Fin k → Lk
  vtx_inj : Function.Injective vtx
  lnk_inj : Function.Injective lnk
  joins : ∀ t, N.Joins (lnk t) (vtx t) (vtx (nxt t))

variable {N}

/-- The links of a cycle. -/
def Cycle.links (Z : N.Cycle) : Finset Lk := Finset.univ.image Z.lnk

/-- The ends of a link joining `x` and `y` are counted at `x` and at `y`. -/
theorem ends_of_joins {a : Lk} {x y : Cn ⊕ V} (h : N.Joins a x y) (z : Cn ⊕ V) :
    N.ends a z = (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
  unfold ends
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Nat.add_comm]

/-- On a cycle of length at least two, the successor of a position is different from it. -/
theorem Cycle.nxt_ne {Z : N.Cycle} (hk : 2 ≤ Z.k) (t : Fin Z.k) : nxt t ≠ t := by
  intro h
  have := congrArg Fin.val h
  simp only [nxt] at this
  have ht := t.2
  rcases Nat.lt_or_ge (t.val + 1) Z.k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · have e : t.val + 1 = Z.k := by omega
    rw [e, Nat.mod_self] at this; omega

/-- The successor map on cycle positions is injective. -/
theorem Cycle.nxt_inj {k : ℕ} {s t : Fin k} (h : nxt s = nxt t) : s = t := by
  have := congrArg Fin.val h
  simp only [nxt] at this
  have hs := s.2
  have ht := t.2
  apply Fin.ext
  rcases Nat.lt_or_ge (s.val + 1) k with h1 | h1 <;>
    rcases Nat.lt_or_ge (t.val + 1) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; omega
  · rw [Nat.mod_eq_of_lt h1, show t.val + 1 = k by omega, Nat.mod_self] at this; omega
  · rw [Nat.mod_eq_of_lt h2, show s.val + 1 = k by omega, Nat.mod_self] at this; omega
  · omega

/-- The ends of a link of the cycle at a vertex of the cycle. -/
theorem Cycle.ends_lnk (Z : N.Cycle) (s t : Fin Z.k) :
    N.ends (Z.lnk s) (Z.vtx t) = (if s = t then 1 else 0) + (if nxt s = t then 1 else 0) := by
  rw [ends_of_joins (Z.joins s)]
  congr 1
  · by_cases h : s = t
    · simp [h]
    · have : Z.vtx s ≠ Z.vtx t := fun e => h (Z.vtx_inj e)
      simp [h, this]
  · by_cases h : nxt s = t
    · simp [h]
    · have : Z.vtx (nxt s) ≠ Z.vtx t := fun e => h (Z.vtx_inj e)
      simp [h, this]

/-- A link of a cycle has no ends at vertices off the cycle. -/
theorem Cycle.ends_off (Z : N.Cycle) (s : Fin Z.k) (x : Cn ⊕ V) (hx : ∀ t, Z.vtx t ≠ x) :
    N.ends (Z.lnk s) x = 0 := by
  rw [ends_of_joins (Z.joins s)]
  simp [hx]

/-- **A cycle is even.** -/
theorem Cycle.even_set (Z : N.Cycle) : N.EvenSet Z.links := by
  rw [evenSet_iff]
  intro x
  rw [Cycle.links, Finset.sum_image fun s _ t _ h => Z.lnk_inj h]
  by_cases hx : ∃ t, Z.vtx t = x
  · obtain ⟨t, rfl⟩ := hx
    simp only [Z.ends_lnk]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole]
    have : (Finset.univ.filter fun s : Fin Z.k => nxt s = t).card = 1 := by
      rw [Finset.card_eq_one]
      obtain ⟨s, hs⟩ : ∃ s : Fin Z.k, nxt s = t := by
        refine ⟨⟨(t.val + Z.k - 1) % Z.k, Nat.mod_lt _ Z.pos⟩, Fin.ext ?_⟩
        simp only [nxt]
        rw [Nat.mod_add_mod, show t.val + Z.k - 1 + 1 = t.val + Z.k by have := Z.pos; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
      exact ⟨s, Finset.ext fun s' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Cycle.nxt_inj (h.trans hs.symm), fun h => h ▸ hs⟩⟩
    simp [this]
  · push Not at hx
    simp [Z.ends_off _ _ hx]

/-! ### Existence -/

variable (N)

/-- From a link of `S` at a vertex of even degree with no loops in `S`,
there is another link of `S` at that vertex. -/
theorem exists_other {S : Finset Lk} (hS : N.EvenSet S) (hloop : ∀ a ∈ S, ¬ N.src a = .inr (N.tgt a))
    {a : Lk} (ha : a ∈ S) {x : Cn ⊕ V} (hx : N.Inc a x) :
    ∃ b ∈ S, b ≠ a ∧ N.Inc b x := by
  have hends : ∀ b ∈ S, N.ends b x = if N.Inc b x then 1 else 0 := fun b hb => by
    unfold ends Inc
    by_cases h1 : N.src b = x <;> by_cases h2 : Sum.inr (N.tgt b) = x
    · exact absurd (h1.trans h2.symm) (hloop b hb)
    all_goals simp [h1, h2]
  have heven := (N.evenSet_iff S).mp hS x
  rw [Finset.sum_congr rfl hends, Finset.sum_boole, Nat.cast_id] at heven
  have hmem : a ∈ S.filter fun b => N.Inc b x := Finset.mem_filter.mpr ⟨ha, hx⟩
  have hcard : 1 < (S.filter fun b => N.Inc b x).card := by
    have hpos := Finset.card_pos.mpr ⟨a, hmem⟩
    rcases heven with ⟨r, hr⟩
    omega
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hcard a
  exact ⟨b, (Finset.mem_filter.mp hb).1, hba, (Finset.mem_filter.mp hb).2⟩

/-- The other end of a link. -/
def other (a : Lk) (x : Cn ⊕ V) : Cn ⊕ V := if N.src a = x then .inr (N.tgt a) else N.src a

/-- A link that is not a loop joins distinct vertices. -/
theorem ne_of_joins {a : Lk} {x y : Cn ⊕ V} (h : N.Joins a x y)
    (hl : ¬ N.src a = .inr (N.tgt a)) : x ≠ y := by
  rintro rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hl (h1.trans h2.symm)

/-- An incident link joins the vertex to its other end. -/
theorem joins_other {a : Lk} {x : Cn ⊕ V} (h : N.Inc a x) : N.Joins a x (N.other a x) := by
  unfold other Joins
  by_cases h1 : N.src a = x
  · simp [h1]
  · rcases h with h | h
    · exact absurd h h1
    · simp [h1, h]

/-- A link incident to a vertex is incident to its other end. -/
theorem inc_other {a : Lk} {x : Cn ⊕ V} (h : N.Inc a x) : N.Inc a (N.other a x) := by
  rcases N.joins_other h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr h2
  · exact Or.inl h1

/-- **(Corollary 27.11): every nonempty even set contains a simple cycle.** -/
theorem exists_cycle {S : Finset Lk} (hS : N.EvenSet S) (hne : S.Nonempty) :
    ∃ Z : N.Cycle, Z.links ⊆ S := by
  by_cases hloop : ∃ a ∈ S, N.src a = .inr (N.tgt a)
  · obtain ⟨a, ha, hl⟩ := hloop
    refine ⟨⟨1, one_pos, fun _ => .inr (N.tgt a), fun _ => a, fun s t _ => Subsingleton.elim s t,
      fun s t _ => Subsingleton.elim s t, fun _ => by simp [Joins, hl]⟩, ?_⟩
    intro b hb
    simp only [Cycle.links, Finset.mem_image] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact ha
  push Not at hloop
  obtain ⟨a0, ha0⟩ := hne
  -- the walk
  let step : (Cn ⊕ V) × Lk → (Cn ⊕ V) × Lk := fun p =>
    if h : p.2 ∈ S ∧ N.Inc p.2 p.1 then
      (N.other p.2 p.1, (N.exists_other hS hloop h.1 (N.inc_other h.2)).choose)
    else p
  let w : ℕ → (Cn ⊕ V) × Lk := fun n => step^[n] (N.src a0, a0)
  have hw0 : w 0 = (N.src a0, a0) := rfl
  have hwsucc : ∀ n, w (n + 1) = step (w n) := fun n =>
    Function.iterate_succ_apply' step n _
  have hinv : ∀ n, (w n).2 ∈ S ∧ N.Inc (w n).2 (w n).1 := by
    intro n
    induction n with
    | zero => exact ⟨ha0, Or.inl rfl⟩
    | succ n ih =>
      rw [hwsucc]
      simp only [step, ih, and_self, ↓reduceDIte]
      have := (N.exists_other hS hloop ih.1 (N.inc_other ih.2)).choose_spec
      exact ⟨this.1, this.2.2⟩
  have hstep : ∀ n, (w (n + 1)).1 = N.other (w n).2 (w n).1 ∧ (w (n + 1)).2 ≠ (w n).2 := by
    intro n
    rw [hwsucc]
    simp only [step, hinv n, and_self, ↓reduceDIte]
    exact ⟨trivial, (N.exists_other hS hloop (hinv n).1 (N.inc_other (hinv n).2)).choose_spec.2.1⟩
  have hjoin : ∀ n, N.Joins (w n).2 (w n).1 (w (n + 1)).1 := fun n => by
    rw [(hstep n).1]; exact N.joins_other (hinv n).2
  -- a first repeated vertex
  have hrep : ∃ j, ∃ i < j, (w i).1 = (w j).1 := by
    obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (w n).1
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨y, x, hlt, h⟩
    · exact ⟨x, y, hlt, h.symm⟩
  let j := Nat.find hrep
  obtain ⟨i, hij, hxij⟩ := Nat.find_spec hrep
  have hmin : ∀ s t, s < t → t < j → (w s).1 ≠ (w t).1 := fun s t hst htj h =>
    Nat.find_min hrep htj ⟨s, hst, h⟩
  let k := j - i
  have hk : 0 < k := by omega
  have hvtx : ∀ s t : Fin k, (w (i + s.val)).1 = (w (i + t.val)).1 → s = t := by
    intro s t h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hmin _ _ (by omega) (by have := t.2; omega) h
    · exact hmin _ _ (by omega) (by have := s.2; omega) h.symm
  have hnxt : ∀ t : Fin k, (w (i + (nxt t).val)).1 = (w (i + t.val + 1)).1 := by
    intro t
    simp only [nxt]
    by_cases ht : t.val + 1 < k
    · rw [Nat.mod_eq_of_lt ht, Nat.add_assoc]
    · have : t.val + 1 = k := by have := t.2; omega
      rw [this, Nat.mod_self, Nat.add_zero, Nat.add_assoc, this, show i + k = j by omega, hxij]
  refine ⟨⟨k, hk, fun t => (w (i + t.val)).1, fun t => (w (i + t.val)).2, fun s t h => hvtx s t h,
    ?_, fun t => by rw [hnxt]; exact hjoin _⟩, ?_⟩
  · intro s t h
    simp only at h
    by_contra hne
    wlog hlt : s.val < t.val generalizing s t
    · exact this h.symm (Ne.symm hne) (by have := Fin.val_ne_of_ne hne; omega)
    have hjs := hjoin (i + s.val)
    have hjt := hjoin (i + t.val)
    have hne1 : (w (i + s.val)).1 ≠ (w (i + s.val + 1)).1 :=
      N.ne_of_joins hjs (hloop _ (hinv _).1)
    rw [h] at hjs
    have hends := fun z => (ends_of_joins (N := N) hjs z).symm.trans (ends_of_joins hjt z)
    by_cases e1 : (w (i + t.val)).1 = (w (i + s.val)).1
    · exact hne (hvtx s t e1.symm)
    have e2 : (w (i + t.val + 1)).1 = (w (i + s.val)).1 := by
      by_contra e2
      have h1 := hends (w (i + s.val)).1
      simp only [Ne.symm hne1, e1, e2, ↓reduceIte] at h1
      simp at h1
    by_cases hlast : t.val + 1 < k
    · exact absurd (hvtx ⟨t.val + 1, hlast⟩ s (by simpa [Nat.add_assoc] using e2)) (by
        intro h'; have := congrArg Fin.val h'; simp at this; omega)
    have htk : t.val + 1 = k := by have := t.2; omega
    have hs0 : s.val = 0 := by
      have : (w (i + s.val)).1 = (w (i + 0)).1 := by
        rw [← e2, Nat.add_assoc, htk, show i + k = j by omega, ← hxij]
        rfl
      have := hvtx s ⟨0, hk⟩ this
      simpa using congrArg Fin.val this
    have e3 : (w (i + t.val)).1 = (w (i + s.val + 1)).1 := by
      by_contra e3
      have h2 := hends (w (i + s.val + 1)).1
      rw [e2] at h2
      simp only [hne1, e3, ↓reduceIte] at h2
      simp at h2
    have ht1 : t.val = s.val + 1 := by
      have hsk : s.val + 1 < k := by omega
      have := hvtx t ⟨s.val + 1, hsk⟩ (by simpa [Nat.add_assoc] using e3)
      have := congrArg Fin.val this
      simpa using this
    have := (hstep (i + s.val)).2
    rw [show i + s.val + 1 = i + t.val by omega] at this
    exact this h.symm
  · intro b hb
    simp only [Cycle.links, Finset.mem_image] at hb
    obtain ⟨t, _, rfl⟩ := hb
    exact (hinv _).1

end Net

end SymPlGH.Hardness.Sorted.Cycles
