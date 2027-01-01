module

public import SymPlGH.Paper.Example.Rules

/-!
# Degrees under the rules of the Euler reduction

Deleting a parallel pair lowers two degrees by two, deleting an isolated vertex
changes no degree, and the degree-two elimination gives the merged vertex the
degree `deg u + deg v - 2`. So every degree stays even.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type} [Fintype E] [DecidableEq V]

/-- The number of ends of the edge occurrence `e` at `w` (two for a loop). -/
def incidence (G : MultiGraph V E) (e : E) (w : V) : ℕ :=
  (if G.src e = w then 1 else 0) + (if G.dst e = w then 1 else 0)

theorem degree_eq_sum (G : MultiGraph V E) (w : V) :
    degree G w = ∑ e, incidence G e w := by
  simp only [degree, incidence, Finset.sum_add_distrib, Finset.card_filter]

theorem sum_eq_add_add_sum_ne [DecidableEq E] {M : Type} [AddCommMonoid M]
    {e f : E} (hef : e ≠ f) (F : E → M) [Fintype {x : E // x ≠ e ∧ x ≠ f}] :
    ∑ x, F x = F e + F f + ∑ x : {x : E // x ≠ e ∧ x ≠ f}, F x.1 := by
  rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ e),
    ← Finset.add_sum_erase (Finset.univ.erase e) F
      (Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩),
    ← add_assoc,
    Finset.sum_subtype ((Finset.univ.erase e).erase f) (p := fun x => x ≠ e ∧ x ≠ f)
      (by intro x; simp [and_comm])]

omit [Fintype E] in
theorem incidence_of_joins {G : MultiGraph V E} {e : E} {x y : V} (h : Joins G e x y)
    (w : V) : incidence G e w = (if x = w then 1 else 0) + (if y = w then 1 else 0) := by
  rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simp only [incidence, hs, hd]
  · simp only [incidence, hs, hd, add_comm]

/-- The handshake identity. -/
theorem sum_degree [Fintype V] (G : MultiGraph V E) :
    ∑ v, degree G v = 2 * Fintype.card E := by
  simp only [degree_eq_sum, incidence]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  ring

theorem degree_eq_zero_iff (G : MultiGraph V E) (z : V) :
    degree G z = 0 ↔ ∀ e, G.src e ≠ z ∧ G.dst e ≠ z := by
  rw [degree_eq_sum, Finset.sum_eq_zero_iff]
  simp [incidence]

theorem degree_deleteTwo [DecidableEq E] (G : MultiGraph V E) {e f : E} (hef : e ≠ f)
    (hsame : Joins G f (G.src e) (G.dst e)) (w : V) :
    degree G w = degree (deleteTwo G e f) w + 2 * incidence G e w := by
  rw [degree_eq_sum, degree_eq_sum, sum_eq_add_add_sum_ne hef,
    incidence_of_joins hsame w]
  simp only [incidence]
  change _ = ∑ x : {x : E // x ≠ e ∧ x ≠ f}, incidence G x.1 w + _
  simp only [incidence]
  ring

theorem degree_deleteVertex (G : MultiGraph V E) {z : V}
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) (w : {x : V // x ≠ z}) :
    degree (deleteVertex G z hz) w = degree G w.1 := by
  simp only [degree_eq_sum, incidence, deleteVertex, Subtype.ext_iff]

theorem merge_indicator {z u v : V} (hu : u ≠ z) (huv : u ≠ v) (x : V) (hx : x ≠ z)
    (w : {x : V // x ≠ z ∧ x ≠ v}) :
    (if mergeVertex hu huv x hx = w then 1 else 0) =
      (if x = w.1 then 1 else 0) + (if w.1 = u then (if x = v then 1 else 0) else 0) := by
  have hwv : w.1 ≠ v := w.2.2
  unfold mergeVertex
  by_cases hxv : x = v
  · rw [dite_eq_left hxv]
    by_cases hwu : w.1 = u
    · have : (⟨u, hu, huv⟩ : {x : V // x ≠ z ∧ x ≠ v}) = w := Subtype.ext hwu.symm
      simp [this, hwu, hxv, Ne.symm huv]
    · have : (⟨u, hu, huv⟩ : {x : V // x ≠ z ∧ x ≠ v}) ≠ w :=
        fun h => hwu (congrArg Subtype.val h).symm
      simp [this, hwu, hxv, Ne.symm hwv]
  · rw [dite_eq_right hxv]
    simp [Subtype.ext_iff, hxv]

/-- The degree after the degree-two elimination: unchanged except at `u`,
which receives `deg u + deg v - 2`. -/
theorem degree_mergeAt [DecidableEq E] (G : MultiGraph V E) {z u v : V} {e₁ e₂ : E}
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) (w : {x : V // x ≠ z ∧ x ≠ v}) :
    degree (mergeAt G hinc hu huv) w + (if w.1 = u then 2 else 0) =
      degree G w.1 + (if w.1 = u then degree G v else 0) := by
  have he := edges_ne_of_joins h₁ h₂ hu hv huv
  have hwz : w.1 ≠ z := w.2.1
  have hwv : w.1 ≠ v := w.2.2
  have hloc : ∀ f : {e : E // e ≠ e₁ ∧ e ≠ e₂},
      incidence (mergeAt G hinc hu huv) f w =
        incidence G f.1 w.1 + (if w.1 = u then incidence G f.1 v else 0) := by
    intro f
    have hs : G.src f.1 ≠ z := fun h => (hinc f.1 (Or.inl h)).elim f.2.1 f.2.2
    have hd : G.dst f.1 ≠ z := fun h => (hinc f.1 (Or.inr h)).elim f.2.1 f.2.2
    have h1 := merge_indicator hu huv (G.src f.1) hs w
    have h2 := merge_indicator hu huv (G.dst f.1) hd w
    simp only [incidence]
    change ((if mergeVertex hu huv (G.src f.1) hs = w then 1 else 0) +
      (if mergeVertex hu huv (G.dst f.1) hd = w then 1 else 0)) = _
    rw [h1, h2]
    split_ifs <;> ring
  rw [degree_eq_sum, Finset.sum_congr rfl (fun f _ => hloc f), Finset.sum_add_distrib,
    degree_eq_sum G w.1, sum_eq_add_add_sum_ne he, incidence_of_joins h₁,
    incidence_of_joins h₂]
  by_cases hwu : w.1 = u
  · simp only [hwu, ite_true]
    rw [degree_eq_sum G v, sum_eq_add_add_sum_ne he, incidence_of_joins h₁,
      incidence_of_joins h₂]
    simp only [Ne.symm hu, Ne.symm hv, Ne.symm huv, huv, ite_true, ite_false]
    omega
  · simp only [hwu, ite_false, Finset.sum_const_zero, add_zero, Ne.symm hwz, Ne.symm hwv,
      Ne.symm hwu]
    ring

omit [Fintype E] [DecidableEq V] in
/-- Proper shore assignments exclude loops. -/
theorem properSide_src_ne_dst {G : MultiGraph V E} {side : V → Bool}
    (h : G.ProperSide side) (e : E) : G.src e ≠ G.dst e :=
  fun heq => h e (congrArg side heq)

/-- Without loops, a vertex of degree two has exactly two edge occurrences, to
two neighbours other than itself; without parallel pairs these neighbours are
distinct. -/
theorem exists_degreeTwo_data [DecidableEq E] {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side)
    (hpar : ∀ e f, e ≠ f → ¬ Joins G f (G.src e) (G.dst e))
    {z : V} (hz : degree G z = 2) :
    ∃ (u v : V) (e₁ e₂ : E), Joins G e₁ z u ∧ Joins G e₂ z v ∧
      (∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂) ∧
      u ≠ z ∧ v ≠ z ∧ u ≠ v := by
  have hcard : (Finset.univ.filter fun e => G.src e = z ∨ G.dst e = z).card = 2 := by
    rw [← hz, degree, Finset.filter_or, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro e _ hs hd
    exact properSide_src_ne_dst hside e (hs.trans hd.symm)
  obtain ⟨e₁, e₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ e, (G.src e = z ∨ G.dst e = z) ↔ (e = e₁ ∨ e = e₂) := by
    intro e
    have := congrArg (fun s => e ∈ s) hset
    simpa using this
  have hjoin : ∀ e, (G.src e = z ∨ G.dst e = z) →
      ∃ y, Joins G e z y ∧ y ≠ z := by
    intro e he
    rcases he with h | h
    · exact ⟨G.dst e, Or.inl ⟨h, rfl⟩, fun hd => properSide_src_ne_dst hside e (h.trans hd.symm)⟩
    · exact ⟨G.src e, Or.inr ⟨rfl, h⟩, fun hs => properSide_src_ne_dst hside e (hs.trans h.symm)⟩
  obtain ⟨u, hu1, hu⟩ := hjoin e₁ ((hmem e₁).mpr (Or.inl rfl))
  obtain ⟨v, hv1, hv⟩ := hjoin e₂ ((hmem e₂).mpr (Or.inr rfl))
  refine ⟨u, v, e₁, e₂, hu1, hv1, fun e he => (hmem e).mp he, hu, hv, ?_⟩
  rintro rfl
  apply hpar e₁ e₂ hne
  rcases hu1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hv1 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact Or.inl ⟨a2.trans a1.symm, b2.trans b1.symm⟩
  · exact Or.inr ⟨a2.trans b1.symm, b2.trans a1.symm⟩
  · exact Or.inr ⟨a2.trans b1.symm, b2.trans a1.symm⟩
  · exact Or.inl ⟨a2.trans a1.symm, b2.trans b1.symm⟩

end SymPlGH.Paper.Example
