module

public import SymPlGH.Paper.Section14RecordRunSelect

/-!
# The selection of a move read in polynomial time (Lemma 14.5 on records)

The configurations of the moves (`Applies`) are read on the dart code by tests that look at polynomially many darts
only:

* a walk of the rotation or of the faces from a dart visits all its darts within `|left| + 2` steps, since every
  dart after the first is an entry of the rotation table or `0` (`DartCode.orbit`, `sameCycle_iff_mem_orbit`);
* a move applies only at a dart below the length of the tables or at one of the two darts `selC₀ = L 0`,
  `selC₁ = F selC₀` that a dart beyond the tables could be (`DartCode.selDarts`).

`appliesB` is the test of the configuration of a move, equal to the configuration (`appliesB_iff`), so `Applies` is
decidable; `selectMove` is the first move and dart in order among the darts `selDarts` at which the test passes
(`selectMove_eq_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH

/-! ## Walks visit their darts early -/

/-- **A walk whose steps land in a list returns within the length of the list**: every point of the walk is reached
again at a step no later and at most the length of the list. -/
theorem iterate_reduce {f : ℕ → ℕ} {s : List ℕ} (hs : ∀ x, f x ∈ s) (i : ℕ) :
    ∀ k, ∃ k' ≤ k, k' ≤ s.length ∧ f^[k'] i = f^[k] i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ s.length
    · exact ⟨k, le_refl _, hk, rfl⟩
    · push_neg at hk
      set m := s.length
      have hcard : s.toFinset.card < (Finset.Icc (k - m) k).card := by
        rw [Nat.card_Icc]
        have := List.toFinset_card_le s
        omega
      have hmaps : ∀ j ∈ Finset.Icc (k - m) k, f^[j] i ∈ s.toFinset := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply', List.mem_toFinset]
        exact hs _
      obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      rw [Finset.mem_Icc] at ha hb
      have key : ∀ {a b : ℕ}, a < b → b ≤ k → f^[a] i = f^[b] i → f^[k - (b - a)] i = f^[k] i := by
        intro a b hlt hbk he
        have h1 : f^[k] i = f^[k - b] (f^[b] i) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        have h2 : f^[k - (b - a)] i = f^[k - b] (f^[a] i) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [h1, h2, he]
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · obtain ⟨k', hk', hm, he⟩ := ih (k - (b - a)) (by omega)
        exact ⟨k', by omega, hm, he.trans (key hlt hb.2 heq)⟩
      · obtain ⟨k', hk', hm, he⟩ := ih (k - (a - b)) (by omega)
        exact ⟨k', by omega, hm, he.trans (key hlt ha.2 heq.symm)⟩

namespace DartCode

variable (c : DartCode)

/-- **The first darts of a walk**: as many as `min (count + 1) (|left| + 2)`. -/
def orbit (f : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range (min (c.count + 1) (c.left.length + 2))).map fun k => f^[k] i

theorem getD_mem_zero_cons (l : List ℕ) (x : ℕ) : l.getD x 0 ∈ 0 :: l := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[x]? with _ | v
  · simp
  · exact List.mem_cons_of_mem _ (List.mem_of_getElem? h)

theorem L_mem (x : ℕ) : c.L x ∈ 0 :: c.left := getD_mem_zero_cons c.left x

theorem F_mem (x : ℕ) : c.F x ∈ 0 :: c.left := c.L_mem _

/-- **A walk of the rotation or of the faces visits a dart exactly when it is among its first darts.** -/
theorem sameCycle_iff_mem_orbit {f : ℕ → ℕ} (hf : ∀ x, f x ∈ 0 :: c.left) (i j : ℕ) :
    c.SameCycle f i j ↔ j ∈ c.orbit f i := by
  unfold DartCode.SameCycle orbit
  rw [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨k, hk, he⟩
    rw [beq_iff_eq] at he
    rw [List.mem_range] at hk
    obtain ⟨k', hk', hm, he'⟩ := iterate_reduce hf i k
    simp only [List.length_cons] at hm
    exact ⟨k', List.mem_range.2 (lt_min (by omega) (by omega)), he'.trans he⟩
  · rintro ⟨k, hk, he⟩
    rw [List.mem_range, lt_min_iff] at hk
    exact ⟨k, List.mem_range.2 hk.1, by rw [beq_iff_eq]; exact he⟩

/-- The darts on the walk from `i`, below the number of darts, counted without repetition. -/
theorem length_filter_sameCycle {f : ℕ → ℕ} (hf : ∀ x, f x ∈ 0 :: c.left) (i : ℕ) (l : List ℕ) (hl : l.Nodup)
    (hmem : ∀ x, x ∈ l ↔ x ∈ c.orbit f i) :
    ((List.range c.count).filter fun x => decide (c.SameCycle f i x)).length =
      (l.filter fun x => decide (x < c.count)).length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) (hl.filter _)]
  intro x
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hmem, c.sameCycle_iff_mem_orbit hf]
  tauto

/-- The bound of the tables: the darts below it are read in the tables. -/
def tableLen : ℕ := c.left.length + c.right.length

/-- The dart `L 0` that a dart beyond the tables reaches in two steps of the rotation. -/
def selC₀ : ℕ := c.L 0

/-- The dart `F (L 0)` that a dart beyond the tables reaches in two steps of the faces. -/
def selC₁ : ℕ := c.F c.selC₀

/-- The two darts beyond the tables at which a move could apply, in order. -/
def extraDarts : List ℕ :=
  (if c.selC₁ < c.selC₀ then [c.selC₁, c.selC₀] else if c.selC₀ < c.selC₁ then [c.selC₀, c.selC₁] else [c.selC₀]).filter
    fun x => decide (c.tableLen ≤ x) && decide (x < c.count)

/-- **The darts at which a move could apply**, in order: those below the tables, then the two darts `selC₀`, `selC₁`. -/
def selDarts : List ℕ := List.range (min c.count c.tableLen) ++ c.extraDarts

theorem L_beyond {x : ℕ} (hx : c.left.length ≤ x) : c.L x = 0 := by
  unfold DartCode.L; rw [List.getD_eq_default _ _ hx]

theorem R_beyond {x : ℕ} (hx : c.right.length ≤ x) : c.R x = 0 := by
  unfold DartCode.R; rw [List.getD_eq_default _ _ hx]

theorem selDarts_spec :
    c.selDarts = (List.range c.count).filter fun x => decide (x < c.tableLen) || x == c.selC₀ || x == c.selC₁ := by
  have hext : ∀ x, x ∈ c.extraDarts ↔ (x = c.selC₀ ∨ x = c.selC₁) ∧ c.tableLen ≤ x ∧ x < c.count := by
    intro x
    unfold extraDarts
    split_ifs with h1 h2 <;> simp [List.mem_filter] <;> omega
  have hsx : c.extraDarts.Pairwise (· < ·) := by
    unfold extraDarts
    refine List.Pairwise.filter _ ?_
    split_ifs with h1 h2
    · simpa using h1
    · simpa using h2
    · simp
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · refine List.pairwise_append.2 ⟨List.pairwise_lt_range, hsx, fun x hx y hy => ?_⟩
    rw [List.mem_range, lt_min_iff] at hx
    have := ((hext y).1 hy).2.1
    omega
  · exact List.pairwise_lt_range.filter _
  · intro x
    simp only [selDarts, List.mem_append, List.mem_range, lt_min_iff, hext, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    omega

end DartCode

/-! ## The test of a move -/

/-- **The test of the configuration of a move** at a dart, on polynomially many darts: the walks are read on their
first darts (`DartCode.orbit`). -/
def appliesB (r : Record) : MoveKind → ℕ → Bool
  | .contraction, d => decide (d < r.graph.count) && r.graph.L (r.graph.L d) == d && !(r.graph.L d == d) &&
      !((r.graph.orbit r.graph.L (r.graph.R d)).contains (r.graph.R (r.graph.L d)))
  | .shadedBigon, d => decide (d < r.graph.count) && r.graph.F (r.graph.F d) == d && !(r.graph.F d == d) &&
      !(r.outerDarts.contains d) && r.graph.shadedAt d &&
      !((r.graph.orbit r.graph.F (r.graph.R d)).contains (r.graph.R (r.graph.F d)))
  | .unshadedBigon, d => decide (d < r.graph.count) && r.graph.F (r.graph.F d) == d && !(r.graph.F d == d) &&
      !(r.outerDarts.contains d) && !(r.graph.shadedAt d) &&
      !((r.graph.orbit r.graph.F (r.graph.R d)).contains (r.graph.R (r.graph.F d)))
  | .shadedLeaf, d => decide (d < r.graph.count) && r.graph.L (r.graph.L d) == d && !(r.graph.L d == d) &&
      r.graph.L (r.graph.R d) == r.graph.R (r.graph.L d) && !(r.outerDarts.contains d) && r.graph.shadedAt d
  | .unshadedLeaf, d => decide (d < r.graph.count) && r.graph.L (r.graph.L d) == d && !(r.graph.L d == d) &&
      r.graph.L (r.graph.R d) == r.graph.R (r.graph.L d) && !(r.outerDarts.contains d) && !(r.graph.shadedAt d) &&
      decide (4 ≤ (((r.graph.orbit r.graph.L (r.graph.R d)).dedup).filter fun x => decide (x < r.graph.count)).length)

/-- **The test of a move is its configuration.** -/
theorem appliesB_iff (r : Record) (kind : MoveKind) (d : ℕ) : appliesB r kind d = true ↔ Applies r kind d := by
  have hL := r.graph.sameCycle_iff_mem_orbit r.graph.L_mem
  have hF := r.graph.sameCycle_iff_mem_orbit r.graph.F_mem
  have hcnt := r.graph.length_filter_sameCycle r.graph.L_mem (r.graph.R d) _ (List.nodup_dedup _)
    (fun x => List.mem_dedup)
  simp only [hL] at hcnt
  cases kind <;>
    simp only [appliesB, Applies, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not, hL, hF, and_assoc, ne_eq, hcnt,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false]

instance (r : Record) (kind : MoveKind) (d : ℕ) : Decidable (Applies r kind d) :=
  decidable_of_iff _ (appliesB_iff r kind d)

theorem decide_applies (r : Record) (kind : MoveKind) (d : ℕ) [Decidable (Applies r kind d)] :
    decide (Applies r kind d) = appliesB r kind d := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, appliesB_iff]

/-! ## The selection on the darts that matter -/

/-- The test of a move given by its code (the codes `0` to `4` of `MoveKind.code`). -/
def appliesCode (r : Record) (c d : ℕ) : Bool :=
  if c = 0 then appliesB r .contraction d else if c = 1 then appliesB r .shadedBigon d
  else if c = 2 then appliesB r .unshadedBigon d else if c = 3 then appliesB r .shadedLeaf d
  else appliesB r .unshadedLeaf d

theorem appliesCode_code (r : Record) (kind : MoveKind) (d : ℕ) : appliesCode r kind.code d = appliesB r kind d := by
  cases kind <;> rfl

/-- The codes of the moves and a dart, in order. -/
def moveCodesAt (d : ℕ) : List (ℕ × ℕ) := [(0, d), (1, d), (2, d), (3, d), (4, d)]

/-- No move applies at a dart that is neither below the tables nor one of the darts `selC₀`, `selC₁`. -/
theorem not_applies_beyond (r : Record) (kind : MoveKind) {d : ℕ} (h1 : r.graph.tableLen ≤ d)
    (h2 : d ≠ r.graph.selC₀) (h3 : d ≠ r.graph.selC₁) : ¬ Applies r kind d := by
  have hl : r.graph.left.length ≤ d := by unfold DartCode.tableLen at h1; omega
  have hr : r.graph.right.length ≤ d := by unfold DartCode.tableLen at h1; omega
  have hLL : r.graph.L (r.graph.L d) ≠ d := by
    rw [r.graph.L_beyond hl]; exact fun h => h2 h.symm
  have hFF : r.graph.F (r.graph.F d) ≠ d := by
    have : r.graph.F d = r.graph.selC₀ := by
      show r.graph.L (r.graph.R d) = r.graph.L 0
      rw [r.graph.R_beyond hr]
    rw [this]; exact fun h => h3 h.symm
  cases kind
  · exact fun h => hLL h.2.1
  · exact fun h => hFF h.2.1
  · exact fun h => hFF h.2.1
  · exact fun h => hLL h.2.1
  · exact fun h => hLL h.2.1

theorem find?_flatMap_filter {α β : Type} (p : β → Bool) (g : α → List β) (q : α → Bool)
    (hq : ∀ a, q a = false → ∀ b ∈ g a, p b = false) :
    ∀ l : List α, (l.flatMap g).find? p = ((l.filter q).flatMap g).find? p
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons]
      cases hqa : q a
      · rw [if_neg (by simp), List.find?_append, List.find?_eq_none.2 (fun b hb => by simp [hq a hqa b hb]),
          Option.none_or, find?_flatMap_filter p g q hq l]
      · rw [if_pos rfl, List.flatMap_cons, List.find?_append, List.find?_append, find?_flatMap_filter p g q hq l]

/-- **The selection of a move on the darts that matter**: the first code and dart among the darts `selDarts` at
which the test of the move passes. -/
theorem selectMove_eq_codes (r : Record) :
    selectMove r = (r.graph.selDarts.flatMap moveCodesAt).find? fun cd => appliesCode r cd.1 cd.2 := by
  classical
  unfold selectMove moveCandidates
  have hmap : ((List.range r.graph.count).flatMap fun d => MoveKind.all.map fun k => (k, d)).map
      (fun kd : MoveKind × ℕ => (kd.1.code, kd.2)) = (List.range r.graph.count).flatMap moveCodesAt := by
    rw [List.map_flatMap]; rfl
  simp only [decide_applies]
  have hp : ((fun kd : MoveKind × ℕ => appliesB r kd.1 kd.2)) =
      (fun cd : ℕ × ℕ => appliesCode r cd.1 cd.2) ∘ fun kd : MoveKind × ℕ => (kd.1.code, kd.2) := by
    funext kd
    simp only [Function.comp_apply, appliesCode_code]
  rw [hp, ← List.find?_map, hmap, r.graph.selDarts_spec]
  apply find?_flatMap_filter
  intro d hd b hb
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, beq_eq_false_iff_ne] at hd
  obtain ⟨⟨h1, h2⟩, h3⟩ := hd
  have hb' : b ∈ moveCodesAt d := hb
  have hn : ∀ kind, appliesB r kind d = false := fun kind =>
    Bool.eq_false_iff.2 fun h => not_applies_beyond r kind h1 h2 h3 ((appliesB_iff _ _ _).1 h)
  simp only [moveCodesAt, List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl | rfl | rfl
  · exact hn .contraction
  · exact hn .shadedBigon
  · exact hn .unshadedBigon
  · exact hn .shadedLeaf
  · exact hn .unshadedLeaf

end SymPlGH.Paper.Section14Record
