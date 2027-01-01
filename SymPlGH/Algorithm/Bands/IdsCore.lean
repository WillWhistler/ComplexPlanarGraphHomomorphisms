module

public import SymPlGH.Algorithm.Bands.FirstReturn

/-!
# Identifier words of permutations with marks

Section 14 (operation 1: for `d` orbits, a straight-line word of orbit identifiers `1, …, d` in
coordinate order). An identifier word of a permutation `f` of `[0, M)` with a property `marked` of the coordinates is a
word of length `M` reading `0` exactly at the marked coordinates, whose identifiers at the unmarked coordinates are
exactly `lo + 1, …, hi`, two unmarked coordinates reading one identifier exactly when they lie on one orbit (`IdsOK`).

* `idsOK_move`: the reconstruction of a deletion: an identifier word of the first return on `[0, M')`, extended so that
  every deleted coordinate reads the identifier of its predecessor, is an identifier word of `f`.
* `idsOK_iso`: the reconstruction of an isolated interval: fresh identifiers for its orbits (single coordinates, or
  pairs of opposite coordinates for a reversing band) when it carries no mark, `0` when it does.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **An identifier word** of a permutation `f` of `[0, M)` with marked coordinates. -/
structure IdsOK (f : ℕ → ℕ) (M : ℕ) (marked : ℕ → Prop) (w : List ℕ) (lo hi : ℕ) : Prop where
  len : w.length = M
  le : lo ≤ hi
  zero : ∀ x < M, w.getD x 0 = 0 ↔ marked x
  range : ∀ x < M, ¬ marked x → lo < w.getD x 0 ∧ w.getD x 0 ≤ hi
  onto : ∀ i, lo < i → i ≤ hi → ∃ x < M, w.getD x 0 = i
  orbit : ∀ x < M, ∀ y < M, ¬ marked x → (w.getD x 0 = w.getD y 0 ↔ Orbit f x y)

section Move

variable {f : ℕ → ℕ} {M M' : ℕ}

/-- Composing identity maps along any path gives the identity. -/
theorem compAlong_id {V : Type} (g : ℕ → ℕ) (x : ℕ) : ∀ n, compAlong g (fun _ => (id : V → V)) x n = id
  | 0 => rfl
  | n + 1 => by
      funext v
      simp only [compAlong, compAlong_id g x n]
      rfl

/-- A property invariant along `f` is invariant along the orbits. -/
theorem iff_of_orbit (hf : PermOn f M) {P : ℕ → Prop} (hP : ∀ x < M, P (f x) ↔ P x) {x y : ℕ} (hx : x < M)
    (h : Orbit f x y) : P y ↔ P x := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hP _ (hf.iterate_lt hx k), ih]

/-- A word constant along `f` is constant along the orbits. -/
theorem getD_eq_of_orbit (hf : PermOn f M) {w : List ℕ} (hw : ∀ x < M, w.getD (f x) 0 = w.getD x 0) {x y : ℕ}
    (hx : x < M) (h : Orbit f x y) : w.getD y 0 = w.getD x 0 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hw _ (hf.iterate_lt hx k), ih]

/-- **The reconstruction of a deletion.** -/
theorem idsOK_move (hf : PermOn f M) (hM : M' ≤ M) (hsucc : ∀ d, M' ≤ d → d < M → f d < M')
    {marked marked' : ℕ → Prop} (hinv : ∀ x < M, marked (f x) ↔ marked x) (hmk : ∀ x < M', marked' x ↔ marked x)
    {w' w : List ℕ} {lo hi : ℕ} (hw' : IdsOK (firstReturn f M') M' marked' w' lo hi)
    (hpre : ∀ x < M', w.getD x 0 = w'.getD x 0) (hlen : w.length = M)
    (hD : ∀ x < M, M' ≤ f x → w.getD (f x) 0 = w.getD x 0) : IdsOK f M marked w lo hi := by
  have hret : ∀ x < M, ∃ k, f^[k] x < M' := by
    intro x hx
    by_cases h : x < M'
    · exact ⟨0, h⟩
    · exact ⟨1, hsucc x (Nat.le_of_not_lt h) hx⟩
  have hfr := permOn_firstReturn hf hM
  have hinv' : ∀ x < M', marked (firstReturn f M' x) ↔ marked x := by
    intro x hx
    exact iff_of_orbit hf hinv (lt_of_lt_of_le hx hM) ⟨_, rfl⟩
  have hconst : ∀ x < M, w.getD (f x) 0 = w.getD x 0 := by
    have key := solvesOn_of_firstReturn hf hM hret (fun _ => (id : ℕ → ℕ)) (fun x => w.getD x 0) ?_ hD
    · intro x hx
      exact key x hx
    · intro x hx
      rw [compAlong_id]
      have hfx := hfr.lt x hx
      show w.getD (firstReturn f M' x) 0 = w.getD x 0
      rw [hpre _ hfx, hpre _ hx]
      by_cases hm : marked x
      · rw [(hw'.zero _ hfx).mpr ((hmk _ hfx).mpr ((hinv' x hx).mpr hm)), (hw'.zero _ hx).mpr ((hmk _ hx).mpr hm)]
      · exact ((hw'.orbit x hx _ hfx (fun h => hm ((hmk _ hx).mp h))).mpr ⟨1, rfl⟩).symm
  have hrep : ∀ x < M, ∃ z < M', Orbit f x z := by
    intro x hx
    obtain ⟨k, hk⟩ := hret x hx
    exact ⟨_, hk, ⟨k, rfl⟩⟩
  have hwz : ∀ {x z : ℕ}, x < M → Orbit f x z → z < M' → w.getD x 0 = w'.getD z 0 ∧ (marked x ↔ marked z) := by
    intro x z hx hxz hz
    exact ⟨by rw [← getD_eq_of_orbit hf hconst hx hxz, hpre z hz], (iff_of_orbit hf hinv hx hxz).symm⟩
  refine ⟨hlen, hw'.le, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := hrep x hx
    obtain ⟨e1, e2⟩ := hwz hx hxz hz
    rw [e1, hw'.zero z hz, hmk z hz, e2]
  · intro x hx hm
    obtain ⟨z, hz, hxz⟩ := hrep x hx
    obtain ⟨e1, e2⟩ := hwz hx hxz hz
    rw [e1]
    exact hw'.range z hz (fun h => hm (e2.mpr ((hmk z hz).mp h)))
  · intro i hi1 hi2
    obtain ⟨x, hx, hxi⟩ := hw'.onto i hi1 hi2
    exact ⟨x, lt_of_lt_of_le hx hM, by rw [hpre x hx]; exact hxi⟩
  · intro x hx y hy hm
    obtain ⟨zx, hzx, hxz⟩ := hrep x hx
    obtain ⟨zy, hzy, hyz⟩ := hrep y hy
    obtain ⟨ex, mx⟩ := hwz hx hxz hzx
    obtain ⟨ey, -⟩ := hwz hy hyz hzy
    rw [ex, ey, hw'.orbit zx hzx zy hzy (fun h => hm (mx.mpr ((hmk zx hzx).mp h))),
      orbit_firstReturn_iff hf hM hzx hzy]
    constructor
    · intro h
      exact hxz.trans (h.trans (Orbit.symm hf hy hyz))
    · intro h
      exact (Orbit.symm hf hx hxz).trans (h.trans hyz)

end Move

section Iso

/-- **The fresh identifiers of an isolated interval** of length `w` after the identifier `c`: `c + 1, …, c + w`, or for
a reversing band the identifier `c + 1 + min t (w - 1 - t)` at offset `t`. -/
def isoIds (c w : ℕ) (ρ : Bool) : List ℕ :=
  (List.range w).map fun t => if ρ then c + 1 + min t (w - 1 - t) else c + 1 + t

/-- The number of orbits of an isolated interval. -/
def isoCount (w : ℕ) (ρ : Bool) : ℕ := if ρ then (w + 1) / 2 else w

/-- The identifier word of an isolated band has its width as length. -/
theorem length_isoIds (c w : ℕ) (ρ : Bool) : (isoIds c w ρ).length = w := by simp [isoIds]

/-- For `t < w`, the identifier at position `t` of the isometry identifier list is `c + 1 + min t
    (w - 1 - t)` when `ρ` holds and `c + 1 + t` otherwise. -/
theorem getD_isoIds (c w : ℕ) (ρ : Bool) {t : ℕ} (ht : t < w) :
    (isoIds c w ρ).getD t 0 = if ρ then c + 1 + min t (w - 1 - t) else c + 1 + t := by
  simp [isoIds, List.getD_eq_getElem?_getD, ht]

variable {f : ℕ → ℕ} {M M' : ℕ}

/-- The identifier at an offset of an isolated interval. -/
theorem isoId_bounds (hi t w₀ : ℕ) (ρ : Bool) (ht : t < w₀) :
    hi < (if ρ then hi + 1 + min t (w₀ - 1 - t) else hi + 1 + t) ∧
      (if ρ then hi + 1 + min t (w₀ - 1 - t) else hi + 1 + t) ≤ hi + isoCount w₀ ρ := by
  unfold isoCount
  cases ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    constructor
    · omega
    · have := Nat.min_le_left t (w₀ - 1 - t)
      have := Nat.min_le_right t (w₀ - 1 - t)
      omega

/-- **The reconstruction of an isolated interval.** -/
theorem idsOK_iso {w₀ : ℕ} (hM : M' + w₀ = M) {ρ : Bool}
    (hin : ∀ t < w₀, f (M' + t) = M' + (if ρ then w₀ - 1 - t else t))
    (hpre : ∀ x < M', f x < M')
    {marked marked' : ℕ → Prop} {m : Bool} (hmk : ∀ x < M', marked' x ↔ marked x)
    (hmi : ∀ t < w₀, marked (M' + t) ↔ m = true)
    {f' : ℕ → ℕ} (hff : ∀ x < M', f' x = f x)
    {w' : List ℕ} {lo hi : ℕ} (hw' : IdsOK f' M' marked' w' lo hi) :
    IdsOK f M marked (w' ++ if m then List.replicate w₀ 0 else isoIds hi w₀ ρ) lo
      (hi + if m then 0 else isoCount w₀ ρ) := by
  have hIlen : (if m then List.replicate w₀ 0 else isoIds hi w₀ ρ).length = w₀ := by
    cases m <;> simp [length_isoIds]
  have hgL : ∀ x < M', (w' ++ if m then List.replicate w₀ 0 else isoIds hi w₀ ρ).getD x 0 = w'.getD x 0 := by
    intro x hx
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hw'.len]; exact hx)]
  have hIval : ∀ t < w₀, (w' ++ if m then List.replicate w₀ 0 else isoIds hi w₀ ρ).getD (M' + t) 0 =
      if m then 0 else if ρ then hi + 1 + min t (w₀ - 1 - t) else hi + 1 + t := by
    intro t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hw'.len]; omega), hw'.len,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [getD_isoIds _ _ _ ht]
    · simp [List.getD_eq_getElem?_getD, ht]
  have hiter : ∀ x < M', ∀ k, f^[k] x < M' ∧ f'^[k] x = f^[k] x := by
    intro x hx k
    induction k with
    | zero => exact ⟨hx, rfl⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2, hff _ ih.1]
        exact ⟨hpre _ ih.1, rfl⟩
  have horbL : ∀ x < M', ∀ y, Orbit f x y → y < M' ∧ Orbit f' x y := by
    rintro x hx y ⟨k, rfl⟩
    exact ⟨(hiter x hx k).1, k, (hiter x hx k).2⟩
  have horbL' : ∀ x < M', ∀ y, Orbit f' x y → Orbit f x y := by
    rintro x hx y ⟨k, rfl⟩
    exact ⟨k, ((hiter x hx k).2).symm⟩
  have hfi : ∀ t < w₀, ∀ k, f^[k] (M' + t) = M' + t ∨ (ρ = true ∧ f^[k] (M' + t) = M' + (w₀ - 1 - t)) := by
    intro t ht k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | ⟨hρ, h⟩
        · rw [h, hin t ht]
          cases ρ
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
        · rw [h, hin _ (by omega), hρ]
          left
          simp only [↓reduceIte]
          congr 1
          omega
  have horbI : ∀ t < w₀, ∀ y, Orbit f (M' + t) y ↔ y = M' + t ∨ (ρ = true ∧ y = M' + (w₀ - 1 - t)) := by
    intro t ht y
    constructor
    · rintro ⟨k, rfl⟩
      exact hfi t ht k
    · rintro (rfl | ⟨hρ, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by rw [Function.iterate_one, hin t ht, hρ]; rfl⟩
  have hsplit : ∀ x < M, x < M' ∨ ∃ t < w₀, x = M' + t := by
    intro x hx
    by_cases h : x < M'
    · exact Or.inl h
    · exact Or.inr ⟨x - M', by omega, by omega⟩
  refine ⟨by rw [List.length_append, hw'.len, hIlen, hM], by have := hw'.le; omega, ?_, ?_, ?_, ?_⟩
  · -- zero
    intro x hx
    rcases hsplit x hx with h | ⟨t, ht, rfl⟩
    · rw [hgL x h, hw'.zero x h, hmk x h]
    · rw [hIval t ht, hmi t ht]
      cases m
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
        split_ifs <;> omega
      · simp
  · -- range
    intro x hx hm
    rcases hsplit x hx with h | ⟨t, ht, rfl⟩
    · rw [hgL x h]
      have := hw'.range x h (fun h' => hm ((hmk x h).mp h'))
      omega
    · rw [hIval t ht]
      have hmf : m = false := by
        cases m
        · rfl
        · exact absurd ((hmi t ht).mpr rfl) hm
      subst hmf
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := hw'.le
      have := isoId_bounds hi t w₀ ρ ht
      omega
  · -- onto
    intro i hi1 hi2
    by_cases hlow : i ≤ hi
    · obtain ⟨x, hx, hxi⟩ := hw'.onto i hi1 hlow
      exact ⟨x, by omega, by rw [hgL x hx]; exact hxi⟩
    · have hmf : m = false := by
        cases m
        · rfl
        · simp only [↓reduceIte, Nat.add_zero] at hi2
          omega
      subst hmf
      simp only [Bool.false_eq_true, ↓reduceIte] at hi2
      unfold isoCount at hi2
      have ht : i - hi - 1 < w₀ := by
        cases ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi2 <;> omega
      refine ⟨M' + (i - hi - 1), by omega, ?_⟩
      rw [hIval _ ht]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ρ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte] at hi2 ⊢
        rw [Nat.min_eq_left (by omega)]
        omega
  · -- orbit
    intro x hx y hy hm
    rcases hsplit x hx with hxL | ⟨t, ht, rfl⟩
    · rcases hsplit y hy with hyL | ⟨t', ht', rfl⟩
      · rw [hgL x hxL, hgL y hyL, hw'.orbit x hxL y hyL (fun h => hm ((hmk x hxL).mp h))]
        exact ⟨horbL' x hxL y, fun h => (horbL x hxL y h).2⟩
      · rw [hgL x hxL, hIval t' ht']
        have hr := hw'.range x hxL (fun h => hm ((hmk x hxL).mp h))
        have hb := isoId_bounds hi t' w₀ ρ ht'
        constructor
        · intro h
          cases m
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            omega
          · simp only [↓reduceIte] at h
            omega
        · intro h
          have := (horbL x hxL _ h).1
          omega
    · have hmf : m = false := by
        cases m
        · rfl
        · exact absurd ((hmi t ht).mpr rfl) hm
      subst hmf
      have hb := isoId_bounds hi t w₀ ρ ht
      rcases hsplit y hy with hyL | ⟨t', ht', rfl⟩
      · rw [hgL y hyL, hIval t ht]
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          by_cases hmy : marked y
          · rw [(hw'.zero y hyL).mpr ((hmk y hyL).mpr hmy)] at h
            omega
          · have := hw'.range y hyL (fun h' => hmy ((hmk y hyL).mp h'))
            omega
        · intro h
          rcases (horbI t ht y).mp h with e | ⟨-, e⟩ <;> omega
      · rw [hIval t ht, hIval t' ht', horbI t ht]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ρ
        · simp only [Bool.false_eq_true, ↓reduceIte, false_and, or_false]
          omega
        · simp only [↓reduceIte, true_and]
          constructor
          · intro h
            have h1 := min_def t (w₀ - 1 - t)
            have h2 := min_def t' (w₀ - 1 - t')
            split_ifs at h1 h2 <;> omega
          · rintro (h | h)
            · omega
            · have h1 := min_def t (w₀ - 1 - t)
              have h2 := min_def t' (w₀ - 1 - t')
              split_ifs at h1 h2 <;> omega

end Iso

end SymPlGH.Algorithm.Bands
