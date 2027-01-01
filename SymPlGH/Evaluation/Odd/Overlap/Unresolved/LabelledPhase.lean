module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledLive
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseInverse
public import Mathlib.Analysis.Complex.Basic

/-!
# Quadratic phases from root-quadratic functions and from sign exponents

See Lemma 10.8.

* `quadratic_of_rootQuadratic`, `quadratic_of_polar_char`: a root-quadratic function on a subgroup
  and its polar at a fixed point are quadratic phases after a complex embedding.
* `quadratic_of_sign`: `(-1)^{f(k) - f(0)}` is a quadratic phase when the second difference of
  `f : K → ZMod 2` is additive; `secondDiff_prod_affine`: products of two affine functions have
  such second differences.
* `quadratic_list_prod`, `quadratic_star`: finite products and complex conjugates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Core

section General

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A}

/-- `(-1)^e` in `ℂ`. -/
def sgnC (e : ZMod 2) : ℂ := if e = 0 then 1 else -1

/-- In `ZMod 2`, `1 + 1 = 0`. -/
theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The complex sign is additive to multiplicative. -/
theorem sgnC_add (a b : ZMod 2) : sgnC (a + b) = sgnC a * sgnC b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgnC, zmod2_one_add_one]

/-- The complex sign is nonzero. -/
theorem sgnC_ne_zero (a : ZMod 2) : sgnC a ≠ 0 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgnC]

/-- A sign has modulus one. -/
theorem norm_sgnC (a : ZMod 2) : ‖sgnC a‖ = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgnC]

/-- The second difference of a function. -/
def secondDiff {G R : Type*} [AddCommGroup G] [AddCommGroup R] (f : G → R) (x y : G) : R :=
  f (x + y) - f x - f y + f 0

/-- **A sign with additive second difference is a quadratic phase.** -/
theorem quadratic_of_sign (f : K → ZMod 2)
    (hD : ∀ x y z, secondDiff f (x + y) z = secondDiff f x z + secondDiff f y z) :
    GroupCopyQuadraticPhase K (fun k => sgnC (f k - f 0)) := by
  have hpol : ∀ x y, groupCopyPolarization K (fun k => sgnC (f k - f 0)) x y = sgnC (secondDiff f x y) := by
    intro x y
    unfold groupCopyPolarization secondDiff
    show sgnC (f (x + y) - f 0) / (sgnC (f x - f 0) * sgnC (f y - f 0)) = _
    have e : f (x + y) - f 0 = (f (x + y) - f x - f y + f 0) + (f x - f 0) + (f y - f 0) := by ring
    rw [e, sgnC_add, sgnC_add]
    have h1 := sgnC_ne_zero (f x - f 0)
    have h2 := sgnC_ne_zero (f y - f 0)
    field_simp
  have hsymm : ∀ x y, secondDiff f x y = secondDiff f y x := by
    intro x y; unfold secondDiff; rw [add_comm x y]; ring
  constructor
  · simp [sgnC]
  · intro x
    exact norm_sgnC _
  · intro x y z
    rw [hpol, hpol, hpol, hD, sgnC_add]
  · intro x y z
    rw [hpol, hpol, hpol, hsymm x (y + z), hD, sgnC_add, hsymm y x, hsymm z x]

/-- The second difference of a product of two affine functions to `ZMod 2`. -/
theorem secondDiff_prod_affine {G : Type*} [AddCommGroup G] (P Q : G → ZMod 2)
    (hP : ∀ x y, secondDiff P x y = 0) (hQ : ∀ x y, secondDiff Q x y = 0) (x y : G) :
    secondDiff (fun k => P k * Q k) x y = (P x - P 0) * (Q y - Q 0) + (P y - P 0) * (Q x - Q 0) := by
  have hp := hP x y
  have hq := hQ x y
  unfold secondDiff at hp hq ⊢
  simp only []
  have ep : P (x + y) = P x + P y - P 0 := by linear_combination hp
  have eq : Q (x + y) = Q x + Q y - Q 0 := by linear_combination hq
  rw [ep, eq]
  ring

/-- Finite products of quadratic phases. -/
theorem quadratic_list_prod {ι : Type*} (phase : ι → K → ℂ) (l : List ι)
    (h : ∀ i ∈ l, GroupCopyQuadraticPhase K (phase i)) :
    GroupCopyQuadraticPhase K (fun k => (l.map fun i => phase i k).prod) := by
  induction l with
  | nil => simpa using (groupCopyQuadraticPhase_one (L := K))
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simpa using hi.mul hl

/-- The complex conjugate of a quadratic phase. -/
theorem quadratic_star {phase : K → ℂ} (hphase : GroupCopyQuadraticPhase K phase) :
    GroupCopyQuadraticPhase K (fun k => starRingEnd ℂ (phase k)) := by
  have e : (fun k => starRingEnd ℂ (phase k)) = fun k => (phase k)⁻¹ := by
    funext k
    have hn := hphase.norm_one k
    have hne := hphase.ne_zero k
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp
  rw [e]
  exact hphase.inv

/-- A character is a quadratic phase. -/
theorem quadratic_of_char (χ : K → ℂ) (h0 : χ 0 = 1) (hn : ∀ x, ‖χ x‖ = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y) : GroupCopyQuadraticPhase K χ := by
  have hne : ∀ x, χ x ≠ 0 := fun x h => by have := hn x; rw [h, norm_zero] at this; exact zero_ne_one this
  have hpol : ∀ x y, groupCopyPolarization K χ x y = 1 := by
    intro x y; unfold groupCopyPolarization; rw [hadd]; field_simp [hne x, hne y]
  exact ⟨h0, hn, fun x y z => by simp [hpol], fun x y z => by simp [hpol]⟩

end General

section Root

variable {G : Type} [AddCommGroup G] {J : AddSubgroup G} {K : Type} [Field K] (e : K →+* ℂ)
  {N : ℕ} (hN : 0 < N) {q : J → K} (hq : IsRootQuadratic N q)

include hN hq

/-- A root-quadratic function is nonzero. -/
theorem rootQuadratic_ne_zero (s : J) : q s ≠ 0 := by
  intro h
  have := hq.pow s
  rw [h, zero_pow (Nat.pos_iff_ne_zero.mp hN)] at this
  exact zero_ne_one this

/-- **A root-quadratic function is a quadratic phase after a complex embedding.** -/
theorem quadratic_of_rootQuadratic : GroupCopyQuadraticPhase J (fun j => e (q j)) := by
  obtain ⟨b, hsymm, hadd, hpol⟩ := hq.polar
  have hne := rootQuadratic_ne_zero hN hq
  have hpolC : ∀ x y, groupCopyPolarization J (fun j => e (q j)) x y = e (b x y) := by
    intro x y
    unfold groupCopyPolarization
    show e (q (x + y)) / (e (q x) * e (q y)) = e (b x y)
    rw [hpol, map_mul, map_mul]
    have h1 : e (q x) ≠ 0 := (map_ne_zero e).mpr (hne x)
    have h2 : e (q y) ≠ 0 := (map_ne_zero e).mpr (hne y)
    field_simp
  refine ⟨by simp [hq.zero], fun x => ?_, fun x y z => ?_, fun x y z => ?_⟩
  · apply Complex.norm_eq_one_of_pow_eq_one (n := N)
    · rw [← map_pow, hq.pow, map_one]
    · exact Nat.pos_iff_ne_zero.mp hN
  · rw [hpolC, hpolC, hpolC, hadd, map_mul]
  · rw [hpolC, hpolC, hpolC, hsymm, hadd, map_mul, hsymm y x, hsymm z x]

/-- **The polar of a root-quadratic function at a fixed point is a character.** -/
theorem quadratic_of_polar_char (j₀ : J) :
    ∃ b : J → J → K, (∀ s t, q (s + t) = q s * q t * b s t) ∧
      GroupCopyQuadraticPhase J (fun j => e (b j₀ j)) := by
  obtain ⟨b, hsymm, hadd, hpol⟩ := hq.polar
  have hne := rootQuadratic_ne_zero hN hq
  have hbval : ∀ s t, b s t = q (s + t) / (q s * q t) := by
    intro s t; rw [hpol]; field_simp [hne s, hne t]
  have hb0 : ∀ t, b 0 t = 1 := by
    intro t
    have h := hpol 0 t
    rw [zero_add, hq.zero, one_mul] at h
    have hqt := hne t
    calc b 0 t = q t * b 0 t / q t := by field_simp
      _ = 1 := by rw [← h]; field_simp
  refine ⟨b, hpol, quadratic_of_char _ ?_ (fun x => ?_) (fun x y => ?_)⟩
  · rw [hsymm, hb0, map_one]
  · apply Complex.norm_eq_one_of_pow_eq_one (n := N)
    · rw [← map_pow, hbval, div_pow, mul_pow, hq.pow, hq.pow, hq.pow, one_mul, div_one, map_one]
    · exact Nat.pos_iff_ne_zero.mp hN
  · rw [hsymm j₀ (x + y), hadd, map_mul, hsymm, hsymm y]

end Root

end SymPlGH.Evaluation.Odd.Overlap
