module

public import SymPlGH.Algorithm.Bands.Values

/-!
# Operation 2 with the resets at the least points of the orbits

Section 14 (operation 2 of the reduction: in each orbit some transition
sets the value to a specified constant, and every other transition carries it by its function, with
`v(πx) = T_A(v(x))` on a band `A`). Here the reset of every orbit sits at its least point and writes a value depending
on that point, its seed `σ` (`seedT`). The reduction deletes final intervals, so the least points of an orbit remain
until the orbit is isolated: an isolated interval writes the seeds of its own coordinates, and at the other point of a
reversed pair the function of the band at the seed of its partner (`seedWord`). A deleted interval reads the function of
the recorded band on the slice it comes from, as in operation 2 (`seedPart`). With the coordinate as seed, these are
the slice resets of the index word `0, 1, 2, …`: every orbit reads its least point.

* `IsOrbMin`, `isOrbMin_firstReturn_iff`: the least points of the first return on `[0, M')` are those of the
  permutation;
* `seedT_firstReturn`: along a skipped portion the seeded transitions compose to the seeded first return;
* `seedOK_move`, `seedOK_iso`: the reconstructions of a deletion and of an isolated interval;
* `seedOK_runs`, `seedFold_reduce`: along a run of the reduction the rebuilt word solves the equations of the seeded
  transitions.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Least points of orbits -/

section Least

variable {f : ℕ → ℕ} {M M' : ℕ}

/-- **A least point of its orbit**: no point of its orbit is smaller. -/
def IsOrbMin (f : ℕ → ℕ) (x : ℕ) : Prop := ∀ k, x ≤ f^[k] x

/-- A point with a smaller point on its orbit is not least. -/
theorem not_isOrbMin_of_iterate_lt {y k : ℕ} (h : f^[k] y < y) : ¬ IsOrbMin f y :=
  fun hm => absurd (hm k) (Nat.not_le.mpr h)

/-- **The least points of the first return**: on `[0, M')` a point is least on its orbit of the first return exactly
when it is least on its orbit. -/
theorem isOrbMin_firstReturn_iff (hf : PermOn f M) (hM : M' ≤ M) {y : ℕ} (hy : y < M') :
    IsOrbMin (firstReturn f M') y ↔ IsOrbMin f y := by
  constructor
  · intro h k
    by_cases hk : f^[k] y < M'
    · obtain ⟨j, hj⟩ := (orbit_firstReturn_iff hf hM hy hk).mpr ⟨k, rfl⟩
      rw [← hj]
      exact h j
    · omega
  · intro h k
    obtain ⟨m, hm⟩ := exists_iterate_firstReturn (f := f) (M' := M') y k
    rw [hm]
    exact h m

/-- The least points of two maps agreeing on a set that the first maps into itself. -/
theorem isOrbMin_congr {g : ℕ → ℕ} (hpre : ∀ x < M', f x < M') (hfg : ∀ x < M', g x = f x) {y : ℕ}
    (hy : y < M') : IsOrbMin g y ↔ IsOrbMin f y := by
  have key : ∀ k, g^[k] y = f^[k] y ∧ f^[k] y < M' := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hy⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hfg _ ih.2]
        exact ⟨rfl, hpre _ ih.2⟩
  constructor
  · intro h k
    rw [← (key k).1]
    exact h k
  · intro h k
    rw [(key k).1]
    exact h k

end Least

/-! ## The seeded transitions -/

section Seeded

variable {V : Type} {f : ℕ → ℕ} {M M' : ℕ}

open Classical in
/-- **The transitions with seeds at the least points**: the transition entering a least point of its orbit writes the
seed `σ` of that point; every other transition is the given one. -/
noncomputable def seedT (f : ℕ → ℕ) (T : ℕ → V → V) (σ : ℕ → V) (x : ℕ) : V → V :=
  if IsOrbMin f (f x) then fun _ => σ (f x) else T x

/-- At a point whose image is an orbit minimum, the seeded map is the constant seed. -/
theorem seedT_of_min {T : ℕ → V → V} {σ : ℕ → V} {x : ℕ} (h : IsOrbMin f (f x)) :
    seedT f T σ x = fun _ => σ (f x) := by
  unfold seedT
  rw [ite_eq_left h]

/-- At a point whose image is not an orbit minimum, the seeded map is the original map. -/
theorem seedT_of_not_min {T : ℕ → V → V} {σ : ℕ → V} {x : ℕ} (h : ¬ IsOrbMin f (f x)) : seedT f T σ x = T x := by
  unfold seedT
  rw [ite_eq_right h]

/-- The seeded map at `x` depends only on the map at `x`. -/
theorem seedT_congr {T T' : ℕ → V → V} {σ : ℕ → V} {x : ℕ} (h : T x = T' x) : seedT f T σ x = seedT f T' σ x := by
  unfold seedT
  rw [h]

/-- Composites of two families of functions agreeing along the first `n` points of an orbit. -/
theorem compAlong_congr {T T' : ℕ → V → V} {x : ℕ} :
    ∀ n, (∀ j < n, T (f^[j] x) = T' (f^[j] x)) → compAlong f T x n = compAlong f T' x n
  | 0, _ => rfl
  | n + 1, h => by
      funext v
      simp only [compAlong]
      rw [compAlong_congr n fun j hj => h j (by omega), h n (by omega)]

/-- Composition along an orbit for `n + 1` steps applies `T` at `f^[n] x` after the composition for
    `n` steps. -/
theorem compAlong_succ (T : ℕ → V → V) (x n : ℕ) :
    compAlong f T x (n + 1) = fun v => T (f^[n] x) (compAlong f T x n v) := rfl

/-- **The seeded composite along a skipped portion**: the portion passes deleted points only, which are not least, and
its last transition enters the first return. -/
theorem seedT_firstReturn (hf : PermOn f M) (hM : M' ≤ M) {T T' : ℕ → V → V}
    (hT' : ∀ x < M', T' x = compAlong f T x (retTime f M' x)) (σ : ℕ → V) {x : ℕ} (hx : x < M') :
    seedT (firstReturn f M') T' σ x = compAlong f (seedT f T σ) x (retTime f M' x) := by
  have hret := returns_of_lt hf hM hx
  obtain ⟨hlt, hmid⟩ := retTime_spec hret
  obtain ⟨n, hn⟩ : ∃ n, retTime f M' x = n + 1 :=
    ⟨retTime f M' x - 1, by have := retTime_pos (f := f) (M' := M') x; omega⟩
  have hfr : f (f^[n] x) = firstReturn f M' x := by
    rw [← Function.iterate_succ_apply' f n x]
    unfold firstReturn
    rw [hn]
  have hy : firstReturn f M' x < M' := firstReturn_lt hret
  -- the transitions before the last one enter deleted points, which are not least
  have hpre : ∀ j < n, seedT f T σ (f^[j] x) = T (f^[j] x) := by
    intro j hj
    apply seedT_of_not_min
    rw [← Function.iterate_succ_apply' f j x]
    have hdel : M' ≤ f^[j + 1] x := hmid (j + 1) (by omega) (by omega)
    refine not_isOrbMin_of_iterate_lt (k := n - j) ?_
    rw [← Function.iterate_add_apply, show n - j + (j + 1) = n + 1 by omega, ← hn]
    exact lt_of_lt_of_le hlt hdel
  rw [hn, compAlong_succ, compAlong_congr n hpre]
  by_cases hm : IsOrbMin f (firstReturn f M' x)
  · rw [seedT_of_min ((isOrbMin_firstReturn_iff hf hM hy).mpr hm), seedT_of_min (by rw [hfr]; exact hm), hfr]
  · rw [seedT_of_not_min (fun h => hm ((isOrbMin_firstReturn_iff hf hM hy).mp h)), hT' x hx, hn,
      seedT_of_not_min (by rw [hfr]; exact hm)]
    rfl

/-- **The reconstruction of a deletion with seeds**: a word solving the seeded equations of the first return on
`[0, M')`, extended so that every deleted coordinate reads the transition of its predecessor, solves the seeded
equations of the permutation. -/
theorem seedOK_move (hf : PermOn f M) (hM : M' ≤ M) (hsucc : ∀ d, M' ≤ d → d < M → f d < M')
    {T T' : ℕ → V → V} (hT' : ∀ x < M', T' x = compAlong f T x (retTime f M' x)) {σ : ℕ → V} {w' w : List V}
    (hw' : ValsOK (firstReturn f M') M' (seedT (firstReturn f M') T' σ) w') (hpre : ∀ x < M', w[x]? = w'[x]?)
    (hlen : w.length = M) (hD : ∀ x < M, M' ≤ f x → w[f x]? = w[x]?.map (T x)) :
    ValsOK f M (seedT f T σ) w := by
  refine valsOK_move hf hM hsucc (fun x hx => seedT_firstReturn hf hM hT' σ hx) hw' hpre hlen fun x hx hfx => ?_
  have hnot : ¬ IsOrbMin f (f x) := not_isOrbMin_of_iterate_lt (k := 1) (by
    have := hsucc (f x) hfx (hf.lt x hx)
    show f (f x) < f x
    omega)
  rw [seedT_of_not_min hnot]
  exact hD x hx hfx

/-- **The values written on an isolated interval**: at the least point of each orbit its seed; at the other point of a
reversed pair the function `g` of the band at the seed of its partner. -/
def seedWord (σ : ℕ → V) (g : V → V) (M' w : ℕ) (ρ : Bool) : List V :=
  (List.range w).map fun o => if ρ = true ∧ w - 1 - o < o then g (σ (M' + (w - 1 - o))) else σ (M' + o)

/-- The seed word has length `w`. -/
theorem length_seedWord (σ : ℕ → V) (g : V → V) (M' w : ℕ) (ρ : Bool) : (seedWord σ g M' w ρ).length = w := by
  simp [seedWord]

/-- Entry `o` of the seed word is `g (σ (M' + (w - 1 - o)))` when `ρ` holds and `w - 1 - o < o`,
    and `σ (M' + o)` otherwise. -/
theorem getElem?_seedWord (σ : ℕ → V) (g : V → V) (M' w : ℕ) (ρ : Bool) {o : ℕ} (ho : o < w) :
    (seedWord σ g M' w ρ)[o]? =
      some (if ρ = true ∧ w - 1 - o < o then g (σ (M' + (w - 1 - o))) else σ (M' + o)) := by
  rw [seedWord, List.getElem?_map, List.getElem?_range ho, Option.map_some]

/-- A point fixed by the map is least on its orbit. -/
theorem isOrbMin_of_fixed {y : ℕ} (h : f y = y) : IsOrbMin f y := by
  intro k
  have : f^[k] y = y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h]
  rw [this]

/-- The lesser point of a pair exchanged by the map is least on its orbit. -/
theorem isOrbMin_of_pair {y y' : ℕ} (h1 : f y = y') (h2 : f y' = y) (hle : y ≤ y') : IsOrbMin f y := by
  intro k
  have : f^[k] y = y ∨ f^[k] y = y' := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with e | e
        · rw [e, h1]; exact Or.inr rfl
        · rw [e, h2]; exact Or.inl rfl
  rcases this with e | e
  · rw [e]
  · rw [e]
    exact hle

/-- **The reconstruction of an isolated interval with seeds**: the seeds of its least points, and the function of its
band at the other point of a reversed pair. -/
theorem seedOK_iso {w₀ : ℕ} (hM : M' + w₀ = M) {ρ : Bool}
    (hin : ∀ t < w₀, f (M' + t) = M' + (if ρ then w₀ - 1 - t else t)) (hpre : ∀ x < M', f x < M')
    {f' : ℕ → ℕ} (hff : ∀ x < M', f' x = f x) {T T' : ℕ → V → V} (hTT : ∀ x < M', T' x = T x) {g : V → V}
    (hg : ∀ t < w₀, T (M' + t) = g) {σ : ℕ → V} {w' : List V} (hw' : ValsOK f' M' (seedT f' T' σ) w') :
    ValsOK f M (seedT f T σ) (w' ++ seedWord σ g M' w₀ ρ) := by
  have hlen' := hw'.len
  refine ⟨by rw [List.length_append, hlen', length_seedWord, hM], fun x hx => ?_⟩
  by_cases hxL : x < M'
  · -- the prefix keeps its equations
    have hfx := hpre x hxL
    have hseed : seedT f T σ x = seedT f' T' σ x := by
      by_cases hm : IsOrbMin f (f x)
      · rw [seedT_of_min hm, seedT_of_min (by rw [hff x hxL]; exact (isOrbMin_congr hpre hff hfx).mpr hm),
          hff x hxL]
      · rw [seedT_of_not_min hm, seedT_of_not_min (by
          rw [hff x hxL]; exact fun h => hm ((isOrbMin_congr hpre hff hfx).mp h)), hTT x hxL]
    rw [List.getElem?_append_left (by rw [hlen']; exact hfx), List.getElem?_append_left (by rw [hlen']; exact hxL),
      hseed, ← hff x hxL, hw'.solves x hxL]
  · obtain ⟨t, ht, rfl⟩ : ∃ t < w₀, x = M' + t := ⟨x - M', by omega, by omega⟩
    have hget : ∀ o < w₀, (w' ++ seedWord σ g M' w₀ ρ)[M' + o]? =
        some (if ρ = true ∧ w₀ - 1 - o < o then g (σ (M' + (w₀ - 1 - o))) else σ (M' + o)) := by
      intro o ho
      rw [List.getElem?_append_right (by rw [hlen']; omega), hlen', Nat.add_sub_cancel_left,
        getElem?_seedWord σ g M' w₀ ρ ho]
    have hfx := hin t ht
    cases ρ with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hfx
        rw [seedT_of_min (by rw [hfx]; exact isOrbMin_of_fixed hfx), hfx, hget t ht]
        simp
    | true =>
        simp only [↓reduceIte] at hfx
        rcases Nat.lt_trichotomy t (w₀ - 1 - t) with hlo | hmid | hhi
        · -- the lesser point of a pair: its image is not least
          have hout : f (M' + (w₀ - 1 - t)) = M' + t := by
            rw [hin (w₀ - 1 - t) (by omega)]
            simp only [↓reduceIte]
            congr 1
            omega
          have hnot : ¬ IsOrbMin f (f (M' + t)) := not_isOrbMin_of_iterate_lt (k := 1) (by
            show f (f (M' + t)) < f (M' + t)
            rw [hfx, hout]
            omega)
          rw [seedT_of_not_min hnot, hg t ht, hfx, hget (w₀ - 1 - t) (by omega), hget t ht]
          have h1 : (true = true ∧ w₀ - 1 - (w₀ - 1 - t) < w₀ - 1 - t) := ⟨rfl, by omega⟩
          have h2 : ¬ (true = true ∧ w₀ - 1 - t < t) := fun h => by omega
          rw [ite_eq_left h1, ite_eq_right h2, Option.map_some, show w₀ - 1 - (w₀ - 1 - t) = t by omega]
        · -- the middle point is fixed
          have hfix : f (M' + t) = M' + t := by rw [hfx, ← hmid]
          rw [seedT_of_min (by rw [hfix]; exact isOrbMin_of_fixed hfix), hfix, hget t ht]
          have h2 : ¬ (true = true ∧ w₀ - 1 - t < t) := fun h => by omega
          rw [ite_eq_right h2]
          simp
        · -- the greater point of a pair: its image is least
          have hback : f (M' + (w₀ - 1 - t)) = M' + t := by
            rw [hin (w₀ - 1 - t) (by omega)]
            simp only [↓reduceIte]
            congr 1
            omega
          have hmin : IsOrbMin f (f (M' + t)) := by
            rw [hfx]
            exact isOrbMin_of_pair hback hfx (by omega)
          rw [seedT_of_min hmin, hfx, hget (w₀ - 1 - t) (by omega), hget t ht]
          have h2 : ¬ (true = true ∧ w₀ - 1 - (w₀ - 1 - t) < w₀ - 1 - t) := fun h => by omega
          rw [ite_eq_right h2]
          simp

/-- The seeded equations of two maps agreeing on `[0, M)`, which the first maps into itself. -/
theorem valsOK_seedT_congr {g : ℕ → ℕ} (hpre : ∀ x < M, f x < M) (hfg : ∀ x < M, g x = f x) {T : ℕ → V → V}
    {σ : ℕ → V} {w : List V} (h : ValsOK f M (seedT f T σ) w) : ValsOK g M (seedT g T σ) w := by
  refine ⟨h.len, fun x hx => ?_⟩
  have hfx := hpre x hx
  have hseed : seedT g T σ x = seedT f T σ x := by
    by_cases hm : IsOrbMin f (f x)
    · rw [seedT_of_min hm, seedT_of_min (by rw [hfg x hx]; exact (isOrbMin_congr hpre hfg hfx).mpr hm), hfg x hx]
    · rw [seedT_of_not_min hm, seedT_of_not_min (by
        rw [hfg x hx]; exact fun h' => hm ((isOrbMin_congr hpre hfg hfx).mp h'))]
  rw [hseed, hfg x hx]
  exact h.solves x hx


/-! ## The values from the least point -/

/-- **Every point of `[0, M)` is reached from the least point of its orbit**, within one period. -/
theorem exists_isOrbMin (hf : PermOn f M) {x : ℕ} (hx : x < M) :
    ∃ μ k, IsOrbMin f μ ∧ f^[k] μ = x ∧ ∀ j, 0 < j → j ≤ k → f^[j] μ ≠ μ := by
  classical
  -- the least point of the orbit
  have hex : ∃ y, ∃ k, f^[k] x = y := ⟨x, 0, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k, f^[k] x = Nat.find hex := Nat.find_spec hex
  have hmin : ∀ k, Nat.find hex ≤ f^[k] x := fun k => Nat.find_min' hex ⟨k, rfl⟩
  have hμ : IsOrbMin f (Nat.find hex) := by
    intro k
    have e := hmin (k + k₀)
    rw [Function.iterate_add_apply, hk₀] at e
    exact e
  -- the least number of steps from it to `x`
  have horb : ∃ k, f^[k] (Nat.find hex) = x := Orbit.symm hf hx ⟨k₀, hk₀⟩
  refine ⟨Nat.find hex, Nat.find horb, hμ, Nat.find_spec horb, fun j hj hjk he => ?_⟩
  have hlt : Nat.find horb - j < Nat.find horb := by omega
  refine Nat.find_min horb hlt ?_
  have e := Nat.find_spec horb
  rw [← Nat.sub_add_cancel hjk, Function.iterate_add_apply, he] at e
  exact e

/-- A least point of an orbit is the only least point on it. -/
theorem eq_of_isOrbMin (hf : PermOn f M) {μ y k : ℕ} (hμM : μ < M) (hμ : IsOrbMin f μ) (hy : IsOrbMin f y)
    (hk : f^[k] μ = y) : y = μ := by
  have h1 : μ ≤ y := hk ▸ hμ k
  obtain ⟨j, hj⟩ := Orbit.symm hf hμM ⟨k, hk⟩
  have h2 : y ≤ μ := hj ▸ hy j
  omega

/-- **The values from the least point**: on a word solving the seeded equations, the point `k` steps after the least
point of its orbit, within one period, reads the composite of the transitions from the least point at its seed. -/
theorem seed_along {T : ℕ → V → V} {σ : ℕ → V} {w : List V} (hf : PermOn f M) (h : ValsOK f M (seedT f T σ) w)
    {μ : ℕ} (hμM : μ < M) (hμ : IsOrbMin f μ) :
    ∀ k, (∀ j, 0 < j → j ≤ k → f^[j] μ ≠ μ) → w[f^[k] μ]? = some (compAlong f T μ k (σ μ))
  | 0, _ => by
      -- the transition entering the least point writes its seed
      obtain ⟨n, hn, hper⟩ := hf.exists_period hμM
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hpred : f (f^[m] μ) = μ := by rw [← Function.iterate_succ_apply' f m μ]; exact hper
      have hlt : f^[m] μ < M := hf.iterate_lt hμM m
      have e := h.solves _ hlt
      rw [seedT_of_min (by rw [hpred]; exact hμ), hpred] at e
      have hsome : w[f^[m] μ]? = some (w[f^[m] μ]'(by rw [h.len]; exact hlt)) := List.getElem?_eq_getElem _
      rw [hsome, Option.map_some] at e
      exact e
  | k + 1, hk => by
      have ih := seed_along hf h hμM hμ k fun j hj hjk => hk j hj (by omega)
      have hlt : f^[k] μ < M := hf.iterate_lt hμM k
      have hnot : ¬ IsOrbMin f (f (f^[k] μ)) := by
        rw [← Function.iterate_succ_apply' f k μ]
        intro hm
        exact hk (k + 1) (by omega) le_rfl (eq_of_isOrbMin hf hμM hμ hm rfl)
      have e := h.solves _ hlt
      rw [seedT_of_not_min hnot, ih, Option.map_some, ← Function.iterate_succ_apply' f k μ] at e
      rw [e]
      rfl

end Seeded

/-! ## Along the reduction -/

variable {B : Type}

/-- **The values appended by a record** when the isolations write seeds: an isolated interval its seeds, a deleted
interval the function of its band on the slice it comes from. -/
def seedPart {V : Type} (σ : ℕ → V) (act : ℕ → V → V) (u : List V) : Record → List V
  | .iso w ρ f => seedWord σ (act f) u.length w ρ
  | .move l s ρ f => (if ρ then ((u.drop s).take l).reverse else (u.drop s).take l).map (act f)

/-- **The word of the records** (newest first), each appending its values to the word of the later ones. -/
def seedFold {V : Type} (σ : ℕ → V) (act : ℕ → V → V) (rs : List Record) : List V :=
  rs.foldl (fun u r => u ++ seedPart σ act u r) []

/-- The seeded fold of `rs ++ [r]` is the seeded fold of `rs` followed by the seeded part of `r`
    read against that fold. -/
theorem seedFold_append_single {V : Type} (σ : ℕ → V) (act : ℕ → V → V) (rs : List Record) (r : Record) :
    seedFold σ act (rs ++ [r]) = seedFold σ act rs ++ seedPart σ act (seedFold σ act rs) r := by
  unfold seedFold
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Operation 2 with seeds along a run of the reduction**: the word of the records solves the equations of the
seeded transitions of the system. -/
theorem seedOK_runs {V : Type} (ι : B → V → V) (σ : ℕ → V) {S : System ℕ} {fp : List (FnNode B)}
    {rs : List Record} {fpf : List (FnNode B)} (hrun : Runs S fp rs fpf) (hS : S.WF) (hfn : FnOK S fp) :
    ValsOK S.perm S.size (seedT S.perm (transFn ι S fpf) σ) (seedFold σ (fnEval ι fpf) rs) := by
  induction hrun with
  | done S fp hnil =>
      have hsize : S.size = 0 := by simp [System.size, hnil]
      exact ⟨by rw [hsize]; rfl, fun x hx => absurd hx (by omega)⟩
  | step S S' fp fp' r rs fpf hstep hrun' ih =>
      have hextf := hrun'.ext
      obtain ⟨S'', fp'', r', hst', hcase⟩ := System.step_cases hS hfn (by
        intro hnil
        rw [System.step_nil hnil] at hstep
        exact absurd hstep (by simp))
      rw [hstep] at hst'
      simp only [Option.some.injEq, Prod.mk.injEq] at hst'
      obtain ⟨rfl, rfl, rfl⟩ := hst'
      have hfS := System.perm_on hS
      rw [seedFold_append_single]
      have hextfp : ∃ e, fpf = fp ++ e := by
        obtain ⟨e, he⟩ := hrun'.ext
        obtain ⟨e', he'⟩ := step_ext hstep
        exact ⟨e' ++ e, by rw [he, he', List.append_assoc]⟩
      have hTS : ∀ x < S.size, transFn ι S fpf x = transFn ι S fp x := fun x hx =>
        transFn_ext ι hS hfn hextfp hx
      rcases hcase with ⟨w, ρ, f, rfl, rfl, hfn', hiso⟩ | ⟨l, s, ρ, f, rfl, hsp⟩
      · -- an isolated interval
        have hok₁ := ih hiso.wf hfn'
        simp only [seedPart]
        rw [hok₁.len]
        have hpre : ∀ x < S'.size, S.perm x < S'.size := by
          intro x hx
          rw [← hiso.perm x hx]
          exact System.perm_lt_size hiso.wf hx
        refine seedOK_iso hiso.size (fun t ht => (hiso.inside t ht).1) hpre (fun x hx => hiso.perm x hx)
          (T := transFn ι S fpf) (fun x hx => ?_) (fun t ht => ?_) hok₁
        · unfold transFn
          rw [hiso.band x hx]
        · unfold transFn
          rw [(hiso.inside t ht).2]
      · -- a deleted interval
        have hok₁ := ih hsp.wf hsp.fnOK
        simp only [seedPart]
        have hM : S'.size ≤ S.size := by have := hsp.size; omega
        have hlenW₁ := hok₁.len
        set W₁ := seedFold σ (fnEval ι fpf) rs with hW₁
        have hlenPart : ((if ρ then ((W₁.drop s).take l).reverse else (W₁.drop s).take l).map
            (fnEval ι fpf f)).length = l := by
          have := hsp.slice
          cases ρ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_reverse,
            List.length_take, List.length_drop] <;> omega
        have hpartGet : ∀ j < l, ((if ρ then ((W₁.drop s).take l).reverse else (W₁.drop s).take l).map
            (fnEval ι fpf f))[j]? = W₁[s + if ρ then l - 1 - j else j]?.map (fnEval ι fpf f) := by
          intro j hj
          have hslice := hsp.slice
          have hlen : ((W₁.drop s).take l).length = l := by
            simp only [List.length_take, List.length_drop]
            omega
          rw [List.getElem?_map]
          congr 1
          cases ρ
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
          · simp only [↓reduceIte]
            rw [List.getElem?_reverse (by rw [hlen]; exact hj), hlen, List.getElem?_take_of_lt (by omega),
              List.getElem?_drop]
        have hpreP : ∀ x < S'.size, S'.perm x < S'.size := fun x hx => System.perm_lt_size hsp.wf hx
        have hw' := valsOK_seedT_congr hpreP (fun x hx => (hsp.perm x hx).symm) hok₁
        refine seedOK_move hfS hM hsp.succ (T := transFn ι S fpf) (T' := transFn ι S' fpf) (fun x hx => ?_) hw'
          ?_ ?_ ?_
        · -- the reduced functions are the composites
          rw [transFn_ext ι hsp.wf hsp.fnOK hextf hx, hsp.fn ι x hx]
          exact compAlong_congr _ fun j _ => (hTS _ (hfS.iterate_lt (lt_of_lt_of_le hx hM) j)).symm
        · intro x hx
          rw [List.getElem?_append_left (by rw [hlenW₁]; exact hx)]
        · rw [List.length_append, hlenW₁, hlenPart]
          exact hsp.size
        · intro x hx hpx
          obtain ⟨h1, h2, h3, h4⟩ := hsp.pred x hx hpx
          have hxs : x < S'.size := by have := hsp.slice; omega
          have hj : (if ρ then l - 1 - (x - s) else x - s) < l := by split_ifs <;> omega
          rw [h3, List.getElem?_append_right (by rw [hlenW₁]; omega), hlenW₁, Nat.add_sub_cancel_left,
            hpartGet _ hj, List.getElem?_append_left (by rw [hlenW₁]; exact hxs)]
          have hidx : s + (if ρ then l - 1 - (if ρ then l - 1 - (x - s) else x - s) else
              (if ρ then l - 1 - (x - s) else x - s)) = x := by
            split_ifs <;> omega
          rw [hidx]
          unfold transFn
          rw [h4]

/-! ## The seeded value word of a system -/

/-- The function of the transition at a coordinate of a system with codes (the identity off the bands). -/
def System.transOf {V : Type} (S : System B) (ι : B → V → V) (x : ℕ) : V → V :=
  ((S.fnOf (S.band x)).map ι).getD id

/-- The transitions of the started system are those of the codes. -/
theorem transFn_initSys_eq {V : Type} (ι : B → V → V) {S : System B} (hS : S.WF) {fpf : List (FnNode B)}
    (hext : ∃ e, fpf = initFp S ++ e) {x : ℕ} (hx : x < S.size) : transFn ι (initSys S) fpf x = S.transOf ι x := by
  obtain ⟨j, hj, t, ht, rfl⟩ := System.exists_src hS hx
  have hband : S.band (S.srcStart j + t) = j := by
    unfold System.band
    rw [System.bandAt_srcStart_add hS hj ht]
    rfl
  have hjL : j < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos j hj)
  have hfn : S.fnOf j = some (S.bands[j]'hjL).2.2 := by
    unfold System.fnOf
    rw [List.getElem?_eq_getElem hjL, Option.map_some]
  rw [System.transFn_initSys ι hS hext hx (System.bandAt_srcStart_add hS hj ht) hfn]
  unfold System.transOf
  rw [hband, hfn]
  rfl

/-- **Operation 2 with seeds** (Lemma 14.34): the word of the records of the reduction of a well-formed system solves
the equations of its transitions with the seeds `σ` at the least points of the orbits. -/
theorem seedFold_reduce {V : Type} {S : System B} (hS : S.WF) (ι : B → V → V) (σ : ℕ → V) :
    ValsOK S.perm S.size (seedT S.perm (S.transOf ι) σ) (seedFold σ (fnEval ι (reduce S).2) (reduce S).1) := by
  have hrun := runs_reduce hS
  have hok := seedOK_runs ι σ hrun hS.initSys (System.fnOK_initSys hS)
  rw [System.perm_initSys, System.size_initSys] at hok
  refine ⟨hok.len, fun x hx => ?_⟩
  rw [seedT_congr (transFn_initSys_eq ι hS hrun.ext hx).symm]
  exact hok.solves x hx

end SymPlGH.Algorithm.Bands
