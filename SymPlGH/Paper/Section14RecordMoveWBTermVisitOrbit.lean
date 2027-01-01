module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCyc
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitHost
public import SymPlGH.Decision.Even.Open.SeedFaces

/-!
# A face read around from one of its darts (proof of Theorem 14.10, `The diagram`)

The reading of a face listed by a cycle of the face walk is the join of the entries of its darts against the walk.
Up to the starting point it is the join of the entries along the orbit of the inverse walk from any dart of the face
(`orbit_cyc`). Two items read one after the other around the face (`CycAdj`) stay so up to the starting point, and the
last item of one entry is followed by the first item of the next nonempty entry along the orbit (`cycAdj_orbit`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Decision.Even.Open

variable {α D : Type}

/-- **The item `y` is read right after `x`** around the cyclic list `R`. -/
def CycAdj (x y : α) (R : List α) : Prop :=
  ∃ (j : ℕ) (h : j < R.length), R[j] = x ∧ R[(j + 1) % R.length]'(Nat.mod_lt _ (by omega)) = y

theorem idx_rotate_back {n : ℕ} (hn : 0 < n) (j k c : ℕ) :
    ((j + (n - k % n)) % n + c + k) % n = (j + c) % n := by
  have h1 := Nat.div_add_mod k n
  have h2 := Nat.mod_lt k hn
  rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
    show j + (n - k % n) + c + k = (j + c) + n * (k / n + 1) by rw [Nat.mul_add]; omega,
    Nat.add_mul_mod_self_left]

theorem CycAdj.rotate {x y : α} {R : List α} (h : CycAdj x y R) (k : ℕ) : CycAdj x y (R.rotate k) := by
  obtain ⟨j, hj, hx, hy⟩ := h
  have hn : 0 < R.length := by omega
  refine ⟨(j + (R.length - k % R.length)) % R.length, by rw [List.length_rotate]; exact Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [List.getElem_rotate]
    convert hx using 2
    have := idx_rotate_back hn j k 0
    simp only [Nat.add_zero] at this
    rw [this, Nat.mod_eq_of_lt hj]
  · rw [List.getElem_rotate]
    convert hy using 2
    simp only [List.length_rotate]
    rw [Nat.mod_add_mod]
    exact idx_rotate_back hn j k 1

theorem CycAdj.of_cyc {x y : α} {R R' : List α} (h : CycAdj x y R) (hc : CycEq R' R) : CycAdj x y R' := by
  obtain ⟨s, rfl⟩ := hc
  exact h.rotate s

/-- **The orbit of the inverse walk from a dart**, as long as the face. -/
def orbitInv (p : Equiv.Perm D) (n : ℕ) (w : D) : List D := (List.range n).map fun k => (p⁻¹ ^ k) w

/-- **A cycle list reversed, read from one of its entries, is the orbit of the inverse from that entry.** -/
theorem IsCycleList.reverse_rotate_orbit {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {w : D}
    (hw : w ∈ l) : ∃ s, l.reverse.rotate s = orbitInv p l.length w := by
  have hr := SymPlGH.Decision.Even.Open.IsCycleList.reverse h
  obtain ⟨s, hs, hsw⟩ := List.getElem_of_mem (List.mem_reverse.mpr hw)
  refine ⟨s, ?_⟩
  have hrr := SymPlGH.Decision.Even.Open.IsCycleList.rotate hr s
  have hlen : (l.reverse.rotate s).length = l.length := by simp
  apply List.ext_getElem (by simp [orbitInv])
  intro k h₁ h₂
  rw [IsCycleList.getElem_pow hrr k h₁]
  simp only [orbitInv, List.getElem_map, List.getElem_range]
  congr 1
  rw [List.getElem_rotate]
  simp only [List.length_reverse] at hs ⊢
  rw [← hsw]
  congr 1
  rw [Nat.zero_add, Nat.mod_eq_of_lt hs]

/-- **The reading of a face up to its starting point**: the entries along the orbit of the inverse walk. -/
theorem orbit_cyc {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {w : D} (hw : w ∈ l)
    (E : D → List α) : CycEq (((orbitInv p l.length w).map E).flatten) ((l.map E).reverse.flatten) := by
  obtain ⟨s, hs⟩ := IsCycleList.reverse_rotate_orbit h hw
  rw [← hs, ← List.map_reverse, List.map_rotate]
  exact flatten_rotate_cyc _ s

theorem orbitInv_add (p : Equiv.Perm D) (a b : ℕ) (w : D) :
    orbitInv p (a + b) w = orbitInv p a w ++ orbitInv p b ((p⁻¹ ^ a) w) := by
  simp only [orbitInv, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  rw [Nat.add_comm a k, pow_add, Equiv.Perm.mul_apply]

theorem orbitInv_succ (p : Equiv.Perm D) (n : ℕ) (w : D) :
    orbitInv p (1 + n) w = w :: orbitInv p n (p⁻¹ w) := by
  rw [orbitInv_add]
  simp only [orbitInv, List.range_one, List.map_cons, List.map_nil, pow_zero, Equiv.Perm.one_apply, pow_one,
    List.singleton_append]

/-- **The last item of an entry is followed by the first item of the next nonempty entry** along the orbit, across
`t` empty entries. -/
theorem cycAdj_orbit {p : Equiv.Perm D} (E : D → List α) {n : ℕ} {w : D} {t : ℕ} (hn : t + 1 < n)
    {x y : α} {P Q : List α} (hP : E w = P ++ [x]) (hQ : E ((p⁻¹ ^ (t + 1)) w) = y :: Q)
    (hmid : ∀ s, 1 ≤ s → s ≤ t → E ((p⁻¹ ^ s) w) = []) :
    CycAdj x y (((orbitInv p n w).map E).flatten) := by
  have hsplit := orbitInv_add p (t + 1) (n - (t + 1)) w
  rw [show t + 1 + (n - (t + 1)) = n by omega] at hsplit
  have hfirst : ((orbitInv p (t + 1) w).map E).flatten = P ++ [x] := by
    rw [Nat.add_comm, orbitInv_succ, List.map_cons, List.flatten_cons, hP]
    have : ((orbitInv p t (p⁻¹ w)).map E).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
      have hk' := List.mem_range.mp hk
      have := hmid (k + 1) (by omega) (by omega)
      rwa [pow_succ, Equiv.Perm.mul_apply] at this
    rw [this, List.append_nil]
  have hrest : ((orbitInv p (n - (t + 1)) ((p⁻¹ ^ (t + 1)) w)).map E).flatten =
      y :: (Q ++ ((orbitInv p (n - (t + 1) - 1) (p⁻¹ ((p⁻¹ ^ (t + 1)) w))).map E).flatten) := by
    rw [show n - (t + 1) = 1 + (n - (t + 1) - 1) by omega, orbitInv_succ, List.map_cons, List.flatten_cons, hQ]
    simp
  rw [hsplit, List.map_append, List.flatten_append, hfirst, hrest]
  refine ⟨P.length, by simp, by simp, ?_⟩
  have hl : P.length + 1 < (P ++ [x] ++ y :: (Q ++ ((orbitInv p (n - (t + 1) - 1)
      (p⁻¹ ((p⁻¹ ^ (t + 1)) w))).map E).flatten)).length := by simp
  simp only [Nat.mod_eq_of_lt hl]
  simp

/-- The last item of an entry is followed by the first of the same entry when every other entry is empty. -/
theorem cycAdj_orbit_self {p : Equiv.Perm D} (E : D → List α) {n : ℕ} {w : D} (hn : 0 < n)
    {x y : α} {P Q : List α} (hP : E w = P ++ [x]) (hQ : E w = y :: Q)
    (hmid : ∀ s, 1 ≤ s → s < n → E ((p⁻¹ ^ s) w) = []) :
    CycAdj x y (((orbitInv p n w).map E).flatten) := by
  have hall : ((orbitInv p n w).map E).flatten = E w := by
    rw [show n = 1 + (n - 1) by omega, orbitInv_succ, List.map_cons, List.flatten_cons]
    have : ((orbitInv p (n - 1) (p⁻¹ w)).map E).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
      have hk' := List.mem_range.mp hk
      have := hmid (k + 1) (by omega) (by omega)
      rwa [pow_succ, Equiv.Perm.mul_apply] at this
    rw [this, List.append_nil]
  rw [hall]
  have hlen : (E w).length = P.length + 1 := by rw [hP]; simp
  refine ⟨P.length, by omega, by simp [hP], ?_⟩
  simp only [hlen, Nat.mod_self]
  simp [hQ]

/-- **Two items side by side in one entry** are read one after the other. -/
theorem cycAdj_orbit_inner {p : Equiv.Perm D} (E : D → List α) {n : ℕ} {w : D} (hn : 0 < n)
    {x y : α} {P Q : List α} (hE : E w = P ++ x :: y :: Q) :
    CycAdj x y (((orbitInv p n w).map E).flatten) := by
  rw [show n = 1 + (n - 1) by omega, orbitInv_succ, List.map_cons, List.flatten_cons, hE]
  refine ⟨P.length, by simp, by simp, ?_⟩
  have hl : P.length + 1 < (P ++ x :: y :: Q ++ ((orbitInv p (n - 1) (p⁻¹ w)).map E).flatten).length := by simp
  simp only [Nat.mod_eq_of_lt hl]
  simp

theorem CycAdj.map {β : Type} (g : α → β) {x y : α} {R : List α} (h : CycAdj x y R) :
    CycAdj (g x) (g y) (R.map g) := by
  obtain ⟨j, hj, hx, hy⟩ := h
  exact ⟨j, by simpa using hj, by simp [hx], by simp [hy]⟩

/-- The inverse walk returns to a dart of a face after as many steps as the face has darts. -/
theorem IsCycleList.inv_pow_length {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {w : D} (hw : w ∈ l) :
    (p⁻¹ ^ l.length) w = w := by
  have hr := SymPlGH.Decision.Even.Open.IsCycleList.reverse h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mpr hw)
  have := hr.getElem_add k hk l.length
  rw [this]
  congr 1
  simp only [List.length_reverse] at hk ⊢
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem IsCycleList.inv_pow_mem {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) {w : D} (hw : w ∈ l) :
    ∀ s, (p⁻¹ ^ s) w ∈ l
  | 0 => by simpa using hw
  | s + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h.inv_apply_mem (IsCycleList.inv_pow_mem h hw s)

end SymPlGH.Paper.Section14Record
