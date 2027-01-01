module

public import SymPlGH.Algorithm.Bands.System
public import Mathlib.Data.Finset.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Finset.Max
public import Batteries.Data.List.Pairwise
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Flatten

/-!
# First returns to an initial segment

See Lemma 14.34. One reduction of a band system deletes a final interval `[M', M)` of the coordinates and
keeps, on the remaining prefix, the first return of the permutation; the function of a reduced band is the composite of
the functions along the skipped portion of the orbit. This file proves, for a permutation `f` of `[0, M)` whose every
orbit meets `[0, M')`:

* `PermOn.exists_period`, `Orbit.symm`: every point is periodic, so the orbit relation is an equivalence on `[0, M)`;
* `firstReturn`, `retTime`: the first return to `[0, M')` and its time; `permOn_firstReturn`: a permutation of
  `[0, M')`;
* `orbit_firstReturn_iff`: two points of `[0, M')` lie on one orbit of the first return exactly when they lie on one
  orbit of `f`;
* `exists_along_iff`: an orbit passes a point of a property exactly when an orbit of the first return passes a point
  whose skipped portion does;
* `solvesOn_of_firstReturn`: values on `[0, M)` that solve the composite equations of the first return on `[0, M')` and
  are carried by `f` into every deleted coordinate solve the equations of `f` (the reconstruction of a reduction).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **A permutation of `[0, M)`**: a map of `[0, M)` into itself, injective there. -/
structure PermOn (f : ℕ → ℕ) (M : ℕ) : Prop where
  lt : ∀ x < M, f x < M
  inj : Set.InjOn f {x | x < M}

/-- Two points on one orbit of a map. -/
def Orbit (f : ℕ → ℕ) (x y : ℕ) : Prop := ∃ k, f^[k] x = y

namespace PermOn

variable {f : ℕ → ℕ} {M : ℕ}

/-- A permutation of `[0, M)` maps `[0, M)` into itself. -/
theorem mapsTo (hf : PermOn f M) : Set.MapsTo f {x | x < M} {x | x < M} := fun x hx => hf.lt x hx

/-- Every iterate of a permutation of `[0, M)` keeps points of `[0, M)` in `[0, M)`. -/
theorem iterate_lt (hf : PermOn f M) {x : ℕ} (hx : x < M) : ∀ k, f^[k] x < M
  | 0 => hx
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hf.lt _ (iterate_lt hf hx k)

/-- Every iterate of a permutation of `{x | x < M}` is injective on that set. -/
theorem iterate_injOn (hf : PermOn f M) (k : ℕ) : Set.InjOn f^[k] {x | x < M} := hf.inj.iterate hf.mapsTo k

/-- **Every point of `[0, M)` is periodic.** -/
theorem exists_period (hf : PermOn f M) {x : ℕ} (hx : x < M) : ∃ n, 0 < n ∧ f^[n] x = x := by
  obtain ⟨i, -, j, -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (M + 1)) (t := Finset.range M) (f := fun k => f^[k] x) (by simp)
    (fun k _ => by simpa using hf.iterate_lt hx k)
  have key : ∀ {i j : ℕ}, i < j → f^[i] x = f^[j] x → ∃ n, 0 < n ∧ f^[n] x = x := by
    intro i j h he
    refine ⟨j - i, by omega, ?_⟩
    have e : f^[i] (f^[j - i] x) = f^[i] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
      exact he.symm
    exact hf.iterate_injOn i (hf.iterate_lt hx _) hx e
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key h he
  · exact key h he.symm

end PermOn

namespace Orbit

variable {f : ℕ → ℕ}

/-- Every point lies on its own orbit. -/
theorem refl (x : ℕ) : Orbit f x x := ⟨0, rfl⟩

/-- Lying on the same forward orbit is transitive. -/
theorem trans {x y z : ℕ} (h : Orbit f x y) (h' : Orbit f y z) : Orbit f x z := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', rfl⟩ := h'
  exact ⟨k' + k, Function.iterate_add_apply f k' k x⟩

/-- If `y` lies on the forward orbit of `x`, so does `f y`. -/
theorem step {x y : ℕ} (h : Orbit f x y) : Orbit f x (f y) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, Function.iterate_succ_apply' f k x⟩

/-- A point reaches its image in one step. -/
theorem of_step (x : ℕ) : Orbit f x (f x) := step (refl x)

/-- **The orbit relation is symmetric on a periodic point.** -/
theorem symm {M : ℕ} (hf : PermOn f M) {x y : ℕ} (hx : x < M) (h : Orbit f x y) : Orbit f y x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨n, hn, hp⟩ := hf.exists_period hx
  have per : ∀ m, f^[n * m] x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]
  refine ⟨n * (k + 1) - k, ?_⟩
  have hle : k ≤ n * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hn)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, per]

/-- Points on the forward orbit of a point of `[0, M)` under a permutation of `[0, M)` lie in `[0,
    M)`. -/
theorem lt {M : ℕ} (hf : PermOn f M) {x y : ℕ} (hx : x < M) (h : Orbit f x y) : y < M := by
  obtain ⟨k, rfl⟩ := h
  exact hf.iterate_lt hx k

end Orbit

/-! ## The first return -/

section Return

variable (f : ℕ → ℕ) (M' : ℕ)

open Classical in
/-- **The first return time** of a point to `[0, M')`: the least positive number of steps after which it lies in
`[0, M')` (one when it never does). -/
noncomputable def retTime (x : ℕ) : ℕ := if h : ∃ k, f^[k + 1] x < M' then Nat.find h + 1 else 1

/-- **The first return** of a point to `[0, M')`. -/
noncomputable def firstReturn (x : ℕ) : ℕ := f^[retTime f M' x] x

variable {f M'}

/-- The return time is positive. -/
theorem retTime_pos (x : ℕ) : 0 < retTime f M' x := by
  unfold retTime
  split_ifs <;> omega

/-- The return time is the least positive iterate landing below `M'`. -/
theorem retTime_spec {x : ℕ} (h : ∃ k, f^[k + 1] x < M') :
    f^[retTime f M' x] x < M' ∧ ∀ j, 0 < j → j < retTime f M' x → M' ≤ f^[j] x := by
  classical
  have e : retTime f M' x = Nat.find h + 1 := by unfold retTime; simp only [h, dite_true]
  rw [e]
  refine ⟨Nat.find_spec h, fun j hj hlt => ?_⟩
  have := Nat.find_min h (m := j - 1) (by omega)
  rw [Nat.sub_add_cancel hj] at this
  omega

/-- The return time is at most any positive iterate that lands below `M'`. -/
theorem retTime_le {x j : ℕ} (hj : 0 < j) (h : f^[j] x < M') : retTime f M' x ≤ j := by
  have hex : ∃ k, f^[k + 1] x < M' := ⟨j - 1, by rwa [Nat.sub_add_cancel hj]⟩
  by_contra hlt
  have := (retTime_spec hex).2 j hj (by omega)
  omega

/-- If `f x` already lies in `[0, M')`, the first return time of `x` is one. -/
theorem retTime_eq_one {x : ℕ} (h : f x < M') : retTime f M' x = 1 :=
  le_antisymm (retTime_le Nat.one_pos h) (retTime_pos x)

/-- The first return lands below `M'`. -/
theorem firstReturn_lt {x : ℕ} (h : ∃ k, f^[k + 1] x < M') : firstReturn f M' x < M' := (retTime_spec h).1

/-- If `f x` already lies in `[0, M')`, the first return of `x` to `[0, M')` is `f x`. -/
theorem firstReturn_eq_of_lt {x : ℕ} (h : f x < M') : firstReturn f M' x = f x := by
  rw [firstReturn, retTime_eq_one h]
  rfl

variable {M : ℕ}

/-- A point of `[0, M')` returns to `[0, M')`. -/
theorem returns_of_lt (hf : PermOn f M) (hM : M' ≤ M) {x : ℕ} (hx : x < M') : ∃ k, f^[k + 1] x < M' := by
  obtain ⟨n, hn, hp⟩ := hf.exists_period (lt_of_lt_of_le hx hM)
  exact ⟨n - 1, by rwa [Nat.sub_add_cancel hn, hp]⟩

/-- **The first return is a permutation of `[0, M')`.** -/
theorem permOn_firstReturn (hf : PermOn f M) (hM : M' ≤ M) : PermOn (firstReturn f M') M' := by
  refine ⟨fun x hx => firstReturn_lt (returns_of_lt hf hM hx), ?_⟩
  have key : ∀ {x y : ℕ}, x < M' → y < M' → retTime f M' x ≤ retTime f M' y →
      firstReturn f M' x = firstReturn f M' y → x = y := by
    intro x y hx hy hle he
    unfold firstReturn at he
    have e : f^[retTime f M' x] x = f^[retTime f M' x] (f^[retTime f M' y - retTime f M' x] y) := by
      rw [he, ← Function.iterate_add_apply, Nat.add_sub_cancel' hle]
    have hxy := hf.iterate_injOn _ (lt_of_lt_of_le hx hM) (hf.iterate_lt (lt_of_lt_of_le hy hM) _) e
    by_cases hd : retTime f M' y - retTime f M' x = 0
    · rw [hd] at hxy
      exact hxy
    · have := (retTime_spec (returns_of_lt hf hM hy)).2 (retTime f M' y - retTime f M' x) (by omega)
        (by have := retTime_pos (f := f) (M' := M') x; omega)
      rw [← hxy] at this
      omega
  intro x hx y hy he
  rcases le_total (retTime f M' x) (retTime f M' y) with h | h
  · exact key hx hy h he
  · exact (key hy hx h he.symm).symm

/-- An iterate of the first return is an iterate of `f`. -/
theorem exists_iterate_firstReturn (x : ℕ) : ∀ k, ∃ m, (firstReturn f M')^[k] x = f^[m] x
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
      obtain ⟨m, hm⟩ := exists_iterate_firstReturn x k
      refine ⟨retTime f M' (f^[m] x) + m, ?_⟩
      rw [Function.iterate_succ_apply', hm, firstReturn, Function.iterate_add_apply]

/-- **Two points of `[0, M')` lie on one orbit of the first return exactly when they lie on one orbit of `f`.** -/
theorem orbit_firstReturn_iff (hf : PermOn f M) (hM : M' ≤ M) {x y : ℕ} (hx : x < M') (hy : y < M') :
    Orbit (firstReturn f M') x y ↔ Orbit f x y := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := exists_iterate_firstReturn (f := f) (M' := M') x k
    exact ⟨m, hm.symm⟩
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact ⟨0, hk⟩
        · have hr := retTime_le hk0 (show f^[k] x < M' by rw [hk]; exact hy)
          have e : f^[k] x = f^[k - retTime f M' x] (firstReturn f M' x) := by
            rw [firstReturn, ← Function.iterate_add_apply, Nat.sub_add_cancel hr]
          obtain ⟨j, hj⟩ := ih (k - retTime f M' x) (by have := retTime_pos (f := f) (M' := M') x; omega)
            (firstReturn_lt (returns_of_lt hf hM hx)) (by rw [← e, hk])
          exact ⟨j + 1, by rw [Function.iterate_succ_apply, hj]⟩

/-- **An orbit passes a point of a property exactly when an orbit of the first return passes a point whose skipped
portion does.** -/
theorem exists_along_iff (hf : PermOn f M) (hM : M' ≤ M) (P : ℕ → Prop) {x : ℕ} (hx : x < M') :
    (∃ k, P (f^[k] x)) ↔
      ∃ k, ∃ i < retTime f M' ((firstReturn f M')^[k] x), P (f^[i] ((firstReturn f M')^[k] x)) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
        by_cases hlt : k < retTime f M' x
        · exact ⟨0, k, hlt, hk⟩
        · have e : f^[k] x = f^[k - retTime f M' x] (firstReturn f M' x) := by
            rw [firstReturn, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
          obtain ⟨k', i, hi, hP⟩ := ih (k - retTime f M' x)
            (by have := retTime_pos (f := f) (M' := M') x; omega)
            (firstReturn_lt (returns_of_lt hf hM hx)) (by rw [← e]; exact hk)
          exact ⟨k' + 1, i, by rwa [Function.iterate_succ_apply], by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨k, i, -, hP⟩
    obtain ⟨m, hm⟩ := exists_iterate_firstReturn (f := f) (M' := M') x k
    exact ⟨i + m, by rw [Function.iterate_add_apply, ← hm]; exact hP⟩

/-- **The last point of `[0, M')` before a deleted point.** -/
theorem exists_last_before (hf : PermOn f M) {x : ℕ} (hxM : x < M) (hx : M' ≤ x) (hret : ∃ k, f^[k] x < M') :
    ∃ z < M', ∃ j, 0 < j ∧ f^[j] z = x ∧ ∀ i, 0 < i → i ≤ j → M' ≤ f^[i] z := by
  classical
  obtain ⟨n, hn, hp⟩ := hf.exists_period hxM
  have per : Function.IsPeriodicPt f n x := hp
  have hK : ∃ k, k < n ∧ f^[k] x < M' := by
    obtain ⟨k, hk⟩ := hret
    exact ⟨k % n, Nat.mod_lt _ hn, by rwa [per.iterate_mod_apply]⟩
  let K := (Finset.range n).filter fun k => f^[k] x < M'
  have hne : K.Nonempty := by
    obtain ⟨k, hk, hk'⟩ := hK
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk'⟩⟩
  have hk₀ : K.max' hne ∈ K := K.max'_mem hne
  obtain ⟨hk₀n, hk₀M⟩ := Finset.mem_filter.mp hk₀
  rw [Finset.mem_range] at hk₀n
  refine ⟨f^[K.max' hne] x, hk₀M, n - K.max' hne, by omega, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk₀n.le, hp]
  · intro i hi hij
    rw [← Function.iterate_add_apply]
    by_cases hlt : i + K.max' hne < n
    · by_contra hc
      have hmem : i + K.max' hne ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.lt_of_not_le hc⟩
      have := K.le_max' _ hmem
      omega
    · have : i + K.max' hne = n := by omega
      rw [this, hp]
      exact hx

/-- **The composite of functions along the first `k` steps from `x`**, the first step applied first. -/
def compAlong {V : Type} (f : ℕ → ℕ) (T : ℕ → V → V) (x : ℕ) : ℕ → V → V
  | 0 => id
  | k + 1 => fun v => T (f^[k] x) (compAlong f T x k v)

/-- **The equations of a map with functions**: the value at the image of every point of `[0, M)` is the function of the
point at its value. -/
def SolvesOn {V : Type} (f : ℕ → ℕ) (M : ℕ) (T : ℕ → V → V) (v : ℕ → V) : Prop := ∀ x < M, v (f x) = T x (v x)

/-- **Values solving the composite equations of the first return on `[0, M')`, carried by `f` into every deleted
coordinate, solve the equations of `f`.** -/
theorem solvesOn_of_firstReturn {V : Type} (hf : PermOn f M) (hM : M' ≤ M) (hret : ∀ x < M, ∃ k, f^[k] x < M')
    (T : ℕ → V → V) (v : ℕ → V)
    (h1 : ∀ x < M', v (firstReturn f M' x) = compAlong f T x (retTime f M' x) (v x))
    (h2 : ∀ x < M, M' ≤ f x → v (f x) = T x (v x)) : SolvesOn f M T v := by
  intro x hx
  by_cases hfx : M' ≤ f x
  · exact h2 x hx hfx
  · have hfx' : f x < M' := Nat.lt_of_not_le hfx
    by_cases hxM : x < M'
    · have := h1 x hxM
      rwa [firstReturn_eq_of_lt hfx', retTime_eq_one hfx'] at this
    · obtain ⟨z, hz, j, hj, hzx, hD⟩ := exists_last_before hf hx (Nat.le_of_not_lt hxM) (hret x hx)
      have hrz : retTime f M' z = j + 1 := by
        have hex : ∃ k, f^[k + 1] z < M' := ⟨j, by rw [Function.iterate_succ_apply', hzx]; exact hfx'⟩
        refine le_antisymm (retTime_le (Nat.succ_pos j) (by rw [Function.iterate_succ_apply', hzx]; exact hfx')) ?_
        by_contra hlt
        have h1' := (retTime_spec hex).1
        have hD' := hD (retTime f M' z) (retTime_pos z) (by omega)
        omega
      have along : ∀ i, i ≤ j → compAlong f T z i (v z) = v (f^[i] z) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
            intro hi
            simp only [compAlong]
            rw [ih (by omega), Function.iterate_succ_apply']
            exact (h2 _ (hf.iterate_lt (lt_of_lt_of_le hz hM) i) (by
              rw [← Function.iterate_succ_apply' f i z]
              exact hD (i + 1) (Nat.succ_pos i) hi)).symm
      have e := h1 z hz
      rw [firstReturn, hrz, Function.iterate_succ_apply', hzx] at e
      rw [e]
      simp only [compAlong]
      rw [along j le_rfl, hzx]

end Return

end SymPlGH.Algorithm.Bands
