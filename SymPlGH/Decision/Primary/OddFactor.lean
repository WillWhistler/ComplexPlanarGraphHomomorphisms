module

public import SymPlGH.Structure.Primary.MomentLaws
public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkFactorClosure

/-!
# The odd factor of a source mark

Theorem 11.1 (the moments): on all colours a normalized moment is
`W_{a,x}(j) = b_j g_j(a) f_j(x)`. In the lift of `exists_twoPrimaryMarkLift_of_momentLaws` the
two-power factor is the projected field of the mark. Here the odd factor is read off the moment
itself:

* `oddFactor W u a`: `W(a, y)^u` for any `y` with `W(a, y) ≠ 0` (chosen), and `0` if there is none;
  with `u ≡ 1` modulo the odd period and `u ≡ 0` modulo `2^t` (`oddExponent`).
* `TwoPrimaryMarkLift.markTable_eq_oddFactor_mul`: at a lift with trivial gauges whose numbering
  is the split `e`, the mark table at `e.symm (a, x)` is `oddFactor a * projectedField x`. Only the
  rectangle law, the odd law (Lemma 10.6) and the roots are used.
* `oddFactor_pow`: the odd factor has odd order or vanishes.
* `groupCopyEasyMark_oddFactor`: if the `2^t`-th power of the moment at one two-power label is a
  zero-or-quadratic-coset table on the odd group (the check of Theorem 11.1), so is the odd factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH.TwoSorted SymPlGH.Core
open scoped Classical

section Generic

variable {K : Type*} [Field K] {m n : ℕ}

/-- The odd factor of a table on `Fin m × Fin n`. -/
def oddFactor (W : Fin m → Fin n → K) (u : ℕ) (a : Fin m) : K :=
  if h : ∃ y, W a y ≠ 0 then W a h.choose ^ u else 0

/-- The exponent `N p + 1 - p`: `1` modulo the odd period and `0` modulo `2^t` when
`p ≡ 0` modulo the odd period and `p ≡ 1` modulo `2^t`. -/
def oddExponent (oddPeriod t p : ℕ) : ℕ := oddPeriod * 2 ^ t * p + 1 - p

variable {oddPeriod t p : ℕ}

/-- The odd exponent plus `p` is `oddPeriod 2^t p + 1`. -/
theorem oddExponent_add (ho : 0 < oddPeriod) :
    oddExponent oddPeriod t p + p = oddPeriod * 2 ^ t * p + 1 := by
  unfold oddExponent
  have : p ≤ oddPeriod * 2 ^ t * p :=
    Nat.le_mul_of_pos_left p (Nat.mul_pos ho (by positivity))
  omega

/-- If `p ≡ 1 (mod 2^t)`, then `2^t` divides the odd exponent. -/
theorem two_dvd_oddExponent (ho : 0 < oddPeriod) (mod : p ≡ 1 [MOD 2 ^ t]) :
    2 ^ t ∣ oddExponent oddPeriod t p := by
  have sum := oddExponent_add (t := t) (p := p) ho
  have h1 : (oddExponent oddPeriod t p + p) % 2 ^ t = 1 % 2 ^ t := by
    rw [sum, show oddPeriod * 2 ^ t * p = 2 ^ t * (oddPeriod * p) by ring, Nat.mul_add_mod]
  have h2 : (oddExponent oddPeriod t p + p) % 2 ^ t = (oddExponent oddPeriod t p + 1) % 2 ^ t :=
    Nat.ModEq.add_left _ mod
  have : oddExponent oddPeriod t p + 1 ≡ 0 + 1 [MOD 2 ^ t] := by
    rw [zero_add]
    exact h2.symm.trans h1
  exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_right_cancel' 1 this)

/-- The odd exponent is positive for a positive odd period. -/
theorem oddExponent_pos (ho : 0 < oddPeriod) : 0 < oddExponent oddPeriod t p := by
  have := oddExponent_add (t := t) (p := p) ho
  have : p ≤ oddPeriod * 2 ^ t * p :=
    Nat.le_mul_of_pos_left p (Nat.mul_pos ho (by positivity))
  unfold oddExponent
  omega

/-- A root of order dividing `N = oddPeriod * 2^t` splits as `w^p * w^u`. -/
theorem split_root {w : K} (root : w ^ (oddPeriod * 2 ^ t) = 1) (ho : 0 < oddPeriod) :
    w = w ^ p * w ^ oddExponent oddPeriod t p := by
  rw [← pow_add, add_comm, oddExponent_add ho, pow_succ, pow_mul, root, one_pow, one_mul]

variable (W : Fin m → Fin n → K)

/-- The odd factor of a nonzero entry is the `u`-th power of that entry. -/
theorem oddFactor_of_ne {u : ℕ} {a : Fin m} {x : Fin n} (hx : W a x ≠ 0)
    (oddLaw : ∀ y y', W a y ≠ 0 → W a y' ≠ 0 → W a y ^ (2 ^ t) = W a y' ^ (2 ^ t))
    (div : 2 ^ t ∣ u) : oddFactor W u a = W a x ^ u := by
  have h : ∃ y, W a y ≠ 0 := ⟨x, hx⟩
  simp only [oddFactor, h, ↓reduceDIte]
  obtain ⟨k, rfl⟩ := div
  rw [pow_mul, pow_mul, oddLaw _ _ h.choose_spec hx]

end Generic

section Lift

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (L : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- **The mark table splits into odd factor and projected field** (Theorem 11.1), at a lift with trivial gauges numbered
by `e`. -/
theorem markTable_eq_oddFactor_mul (side : Bool) (mark : ShoreMark P side)
    (e : Fin q ≃ Fin m × Fin n) (number : (L.powered.onShore side).rowNumber = e)
    (gauge : ∀ i, L.gauge side i = 1) {oddPeriod t : ℕ}
    (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod)
    (roots : ∀ a x, numberedMarkTable P side mark (e.symm (a, x)) = 0 ∨
      numberedMarkTable P side mark (e.symm (a, x)) ^ (oddPeriod * 2 ^ t) = 1)
    (rect : ∀ a x, numberedMarkTable P side mark (e.symm (a, x)) ≠ 0 ↔
      (∃ y, numberedMarkTable P side mark (e.symm (a, y)) ≠ 0) ∧
        ∃ b, numberedMarkTable P side mark (e.symm (b, x)) ≠ 0)
    (oddLaw : ∀ a y y', numberedMarkTable P side mark (e.symm (a, y)) ≠ 0 →
      numberedMarkTable P side mark (e.symm (a, y')) ≠ 0 →
      numberedMarkTable P side mark (e.symm (a, y)) ^ (2 ^ t) =
        numberedMarkTable P side mark (e.symm (a, y')) ^ (2 ^ t))
    (a : Fin m) (x : Fin n) :
    numberedMarkTable P side mark (e.symm (a, x)) =
      oddFactor (fun a x => numberedMarkTable P side mark (e.symm (a, x)))
        (oddExponent oddPeriod t L.period.power) a * L.projectedField side mark x := by
  set W : Fin m → Fin n → P.field.K := fun a x => numberedMarkTable P side mark (e.symm (a, x))
    with hW
  have hp := L.period.power_pos
  have ho : 0 < oddPeriod := oddEq ▸ L.period.odd.pos
  have mod : L.period.power ≡ 1 [MOD 2 ^ t] := two ▸ L.period.power_mod_two
  have oddDvd : oddPeriod ∣ L.period.power := oddEq ▸ L.period.odd_dvd_power
  have phaseOne (y : Fin n) : L.phase side y = 1 := gauge _
  have read (b : Fin m) (y : Fin n) : W b y ^ L.period.power =
      if b ∈ L.discardedSupport side mark then L.projectedField side mark y else 0 := by
    have h := L.fieldRead side mark b y
    rw [number] at h
    have g1 := gauge (e.symm (b, y))
    simp only [TwoPrimaryMarkLift.gauge] at g1
    rw [g1, one_pow, mul_one] at h
    change W b y ^ L.period.power = _
    rw [h]
    split
    · have := phaseOne y
      simp only [TwoPrimaryMarkLift.phase] at this
      rw [this, one_pow, mul_one]
    · rfl
  have oddLaw' : ∀ y y', W a y ≠ 0 → W a y' ≠ 0 → W a y ^ (2 ^ t) = W a y' ^ (2 ^ t) :=
    oddLaw a
  have div := two_dvd_oddExponent ho mod
  by_cases live : W a x ≠ 0
  · have inSupp : a ∈ L.discardedSupport side mark := by
      by_contra out
      have h := read a x
      rw [ite_eq_right out] at h
      exact live (pow_eq_zero_iff hp.ne' |>.mp h)
    have pf : W a x ^ L.period.power = L.projectedField side mark x := by
      rw [read, ite_eq_left inSupp]
    have root := (roots a x).resolve_left live
    change W a x = _
    rw [oddFactor_of_ne W live oddLaw' div, ← pf, mul_comm]
    exact split_root root ho
  · push Not at live
    change W a x = _
    rw [live]
    by_cases h : ∃ y, W a y ≠ 0
    · have noCol : ¬ ∃ b, W b x ≠ 0 := by
        intro hb
        exact (rect a x).mpr ⟨h, hb⟩ live
      push Not at noCol
      obtain ⟨b, hb⟩ := L.discardedNonempty side mark
      have pfz : L.projectedField side mark x = 0 := by
        have := read b x
        rw [ite_eq_left hb, noCol b, zero_pow hp.ne'] at this
        exact this.symm
      rw [pfz, mul_zero]
    · simp only [oddFactor, h, ↓reduceDIte, zero_mul]

end Lift

section Quadratic

variable {K : Type*} [Field K] {m n : ℕ} {J : Type} [CommGroup J]

/-- Every power of an easy-mark function is an easy-mark function. -/
theorem groupCopyEasyMark_pow {A : Type*} [AddCommGroup A] {f : A → ℂ}
    (hf : GroupCopyEasyMark f) : ∀ k : ℕ, GroupCopyEasyMark (fun a => f a ^ k)
  | 0 => by simpa using groupCopyEasyMark_one (A := A)
  | k + 1 => by
    simpa [pow_succ] using groupCopyEasyMark_mul (groupCopyEasyMark_pow hf k) hf

/-- **The odd factor inherits the quadratic check** (Theorem 11.1: `g_j` is
quadratic on its coset): if for every two-power label `b` the `2^t`-th power of the table at `b`,
read through the chart `χ` of the odd group and the embedding `ι`, is a zero-or-quadratic-coset
table, then so is the odd factor. -/
theorem groupCopyEasyMark_oddFactor (ι : K →+* ℂ) (χ : Fin m ≃ J) (W : Fin m → Fin n → K)
    {t u : ℕ} (div : 2 ^ t ∣ u) (upos : 0 < u)
    (rect : ∀ a x, W a x ≠ 0 ↔ (∃ y, W a y ≠ 0) ∧ ∃ b, W b x ≠ 0)
    (oddLaw : ∀ a y y', W a y ≠ 0 → W a y' ≠ 0 → W a y ^ (2 ^ t) = W a y' ^ (2 ^ t))
    (quadratic : ∀ b : Fin n, GroupCopyEasyMark (fun a : Additive J =>
      ι (W (χ.symm a.toMul) b) ^ (2 ^ t))) :
    GroupCopyEasyMark (fun a : Additive J => ι (oddFactor W u (χ.symm a.toMul))) := by
  by_cases any : ∃ a y, W a y ≠ 0
  · obtain ⟨a₀, b, hb⟩ := any
    obtain ⟨k, rfl⟩ := div
    have kpos : 0 < k := Nat.pos_of_mul_pos_left upos
    have read (a : Fin m) : ι (oddFactor W (2 ^ t * k) a) = (ι (W a b) ^ (2 ^ t)) ^ k := by
      by_cases live : W a b ≠ 0
      · rw [oddFactor_of_ne W live (oddLaw a) ⟨k, rfl⟩, map_pow, pow_mul]
      · push Not at live
        have none : ¬ ∃ y, W a y ≠ 0 := by
          intro h
          exact (rect a b).mpr ⟨h, a₀, hb⟩ live
        simp only [oddFactor, none, ↓reduceDIte, live, map_zero]
        rw [zero_pow (by positivity), zero_pow kpos.ne']
    simp only [read]
    exact groupCopyEasyMark_pow (quadratic b) k
  · push Not at any
    left
    funext a
    have none : ¬ ∃ y, W (χ.symm a.toMul) y ≠ 0 := fun ⟨y, hy⟩ => hy (any _ y)
    simp [oddFactor, none]

end Quadratic

end SymPlGH.Decision.Primary
