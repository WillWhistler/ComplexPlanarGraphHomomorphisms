module

public import SymPlGH.Paper.WithoutMagnitudes
public import SymPlGH.Paper.ProcedureQuotient

/-!
# The second stage of the procedure on one side of a block

Section 40, the second stage, on the side of the rows of a complex table `T` (the side of the
columns is the side of the rows of the transpose). The stage computes:

* the twin classes, the classes of proportional rows (`TwinClass`), and a colour `x_C` in each
  class `C` (`ChosenColours`); this is a choice;
* the magnitude `ρ(x)` of each colour, the positive number whose square is the row norm of `x`
  divided by the least row norm (`SymPlGH.Paper.Magnitudes.magnitude`);
* the number `u_x` with `T(x, y) = (ρ(x)/ρ(x_C)) u_x T(x_C, y)` for all `y`, `C` the class of `x`
  (`relPhase`); Test 2 asks that every `u_x` be a root of unity (`RelPhasesRoots`), and it is then
  the relative phase of `x`;
* the profiles `π_C(d)_ρ = ∑_{x ∈ C, ρ(x) = ρ} u_x^d` (`profile`), and, for a common order `h` of
  the relative phases (`RelOrder`, a choice), Test 3, the profile law at the degrees `0 ≤ d < h`
  (`ProfileTest`);
* admissible multiplicities (`Admissible`, a choice): positive integers `n_ρ`, one for each
  magnitude, with `∑_ρ n_ρ π_C(d)_ρ ≠ 0` whenever `π_C(d) ≠ 0`, for all classes and all `d < h`.

The facts proved here: the defining relation of `u_x` (`row_eq_relPhase`), `u_{x_C} = 1`
(`relPhase_pick`), the periodicity of the profiles (`profile_mod`), the weighted sum
`∑_ρ n_ρ π_C(d)_ρ` as a sum over the colours of the class (`weightedSum_eq`), and the aligned
magnitudes that Tests 2 and 3 give (`alignedMagnitudes_of_tests`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Stages

open SymPlGH.Structure SymPlGH.Paper.Magnitudes SymPlGH.Paper.Procedure
open scoped BigOperators

variable {l r : ℕ}

/-! ### Twin classes and chosen colours -/

/-- The twin relation of the side of the rows: proportional rows. -/
def twinSetoid (T : Fin l → Fin r → ℂ) : Setoid (Fin l) where
  r := RowsProportional T
  iseqv := ⟨rowsProportional_refl T, rowsProportional_symm, rowsProportional_trans⟩

/-- **The twin classes** of the side of the rows of `T`: the classes of proportional rows. -/
abbrev TwinClass (T : Fin l → Fin r → ℂ) : Type := Quotient (twinSetoid T)

/-- The twin class of a row. -/
def twinClass (T : Fin l → Fin r → ℂ) (x : Fin l) : TwinClass T := Quotient.mk _ x

instance (T : Fin l → Fin r → ℂ) : Fintype (TwinClass T) := by
  classical exact Quotient.fintype _

instance (T : Fin l → Fin r → ℂ) : DecidableEq (TwinClass T) := Classical.decEq _

theorem twinClass_eq_iff {T : Fin l → Fin r → ℂ} {x x' : Fin l} :
    twinClass T x = twinClass T x' ↔ RowsProportional T x x' :=
  Quotient.eq (r := twinSetoid T)

theorem twinClass_surjective (T : Fin l → Fin r → ℂ) : Function.Surjective (twinClass T) :=
  Quotient.mk_surjective

/-- **A colour `x_C` chosen in each twin class `C`.** -/
structure ChosenColours (T : Fin l → Fin r → ℂ) where
  pick : TwinClass T → Fin l
  pick_mem : ∀ C, twinClass T (pick C) = C

variable {T : Fin l → Fin r → ℂ} (c : ChosenColours T)

/-- The chosen colour of the class of `x`. -/
abbrev ChosenColours.rep (x : Fin l) : Fin l := c.pick (twinClass T x)

theorem ChosenColours.proportional_rep (x : Fin l) : RowsProportional T x (c.rep x) :=
  twinClass_eq_iff.mp (c.pick_mem (twinClass T x)).symm

theorem ChosenColours.rep_pick (C : TwinClass T) : c.rep (c.pick C) = c.pick C := by
  unfold ChosenColours.rep; rw [c.pick_mem]

/-! ### Relative phases, profiles and the tests -/

open Classical in
/-- **The number `u_x`** of a colour `x` in the class `C`: the number with
`T(x, y) = (ρ(x)/ρ(x_C)) u_x T(x_C, y)` for all `y` (zero if there is none). -/
def relPhase (x : Fin l) : ℂ :=
  if h : ∃ u : ℂ, ∀ y, T x y = (magnitude T x : ℂ) / (magnitude T (c.rep x) : ℂ) * u *
      T (c.rep x) y then h.choose else 0

/-- **Test 2** on one side: every `u_x` is a root of unity. -/
def RelPhasesRoots : Prop := ∀ x, IsOfFinOrder (relPhase c x)

/-- `h` is a common order of the relative phases of the side: positive, with `u_x^h = 1`. -/
def RelOrder (h : ℕ) : Prop := 0 < h ∧ ∀ x, relPhase c x ^ h = 1

open Classical in
/-- **The profile** `π_C(d)`: its component at the magnitude `ρ` is `∑ u_x^d` over the colours
`x` of the class `C` with `ρ(x) = ρ`. -/
def profile (C : TwinClass T) (d : ℕ) : ℝ → ℂ := fun ρ =>
  ∑ x, if twinClass T x = C ∧ magnitude T x = ρ then relPhase c x ^ d else 0

/-- **Test 3, the profile law**, at the degrees `0 ≤ d < h`: the profiles of the classes that
are not zero are multiples of one of them by roots of unity. -/
def ProfileTest (h : ℕ) : Prop :=
  ∀ d, d < h → ∃ C₀ : TwinClass T, ∀ C, profile c C d ≠ 0 →
    ∃ ε : ℂ, IsOfFinOrder ε ∧ profile c C d = ε • profile c C₀ d

/-- **Admissible multiplicities** for the degrees `0 ≤ d < h`: a positive integer `n_ρ` for each
magnitude `ρ` of the side, with `∑_ρ n_ρ π_C(d)_ρ ≠ 0` whenever `π_C(d) ≠ 0`. -/
def Admissible (h : ℕ) (n : ℝ → ℕ) : Prop :=
  (∀ x, 0 < n (magnitude T x)) ∧
    ∀ (C : TwinClass T) (d : ℕ), d < h → profile c C d ≠ 0 →
      ∑ ρ ∈ Finset.univ.image (magnitude T), (n ρ : ℂ) * profile c C d ρ ≠ 0

/-! ### The defining relation of the relative phase -/

section Live

variable (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, T x y ≠ 0)
include hl hr live

theorem magnitude_ne_zero (x : Fin l) : (magnitude T x : ℂ) ≠ 0 := by
  exact_mod_cast (magnitude_pos hl hr live x).ne'

theorem exists_relPhase (x : Fin l) : ∃ u : ℂ, ∀ y, T x y =
    (magnitude T x : ℂ) / (magnitude T (c.rep x) : ℂ) * u * T (c.rep x) y := by
  obtain ⟨μ, -, hμ⟩ := c.proportional_rep x
  have h1 := magnitude_ne_zero hl hr live x
  have h2 := magnitude_ne_zero hl hr live (c.rep x)
  refine ⟨μ * (magnitude T (c.rep x) : ℂ) / (magnitude T x : ℂ), fun y => ?_⟩
  rw [hμ y]
  field_simp

/-- **The defining relation of `u_x`**: `T(x, y) = (ρ(x)/ρ(x_C)) u_x T(x_C, y)`. -/
theorem row_eq_relPhase (x : Fin l) (y : Fin r) :
    T x y = (magnitude T x : ℂ) / (magnitude T (c.rep x) : ℂ) * relPhase c x * T (c.rep x) y := by
  have h := exists_relPhase c hl hr live x
  have hu : relPhase c x = h.choose := by unfold relPhase; rw [dif_pos h]
  have e := h.choose_spec y
  rw [hu]
  exact e

/-- `u_x` read at one column. -/
theorem relPhase_eq (x : Fin l) (y : Fin r) :
    relPhase c x = T x y / T (c.rep x) y * ((magnitude T (c.rep x) : ℂ) / (magnitude T x : ℂ)) := by
  have e := row_eq_relPhase c hl hr live x y
  have h1 := magnitude_ne_zero hl hr live x
  have h2 := magnitude_ne_zero hl hr live (c.rep x)
  have h3 := live (c.rep x) y
  rw [e]
  field_simp

/-- The chosen colour of a class has the relative phase `1`. -/
theorem relPhase_pick (C : TwinClass T) : relPhase c (c.pick C) = 1 := by
  have e := relPhase_eq c hl hr live (c.pick C) ⟨0, hr⟩
  rw [c.rep_pick] at e
  rw [e]
  have h1 := magnitude_ne_zero hl hr live (c.pick C)
  have h3 := live (c.pick C) ⟨0, hr⟩
  field_simp

theorem relPhase_ne_zero (x : Fin l) : relPhase c x ≠ 0 := by
  intro h0
  have e := row_eq_relPhase c hl hr live x ⟨0, hr⟩
  rw [h0, mul_zero, zero_mul] at e
  exact live x ⟨0, hr⟩ e

end Live

/-! ### Periodicity and weighted sums -/

theorem profile_mod {h : ℕ} (hh : ∀ x, relPhase c x ^ h = 1) (C : TwinClass T) (d : ℕ) :
    profile c C d = profile c C (d % h) := by
  funext ρ
  unfold profile
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · conv_lhs => rw [← Nat.mod_add_div d h, pow_add, pow_mul, hh x, one_pow, mul_one]
  · rfl

/-- **The weighted sum of a profile** `∑_ρ n_ρ π_C(d)_ρ` is the sum of `n_{ρ(x)} u_x^d` over the
colours `x` of the class `C`. -/
theorem weightedSum_eq (n : ℝ → ℕ) (C : TwinClass T) (d : ℕ) :
    ∑ ρ ∈ Finset.univ.image (magnitude T), (n ρ : ℂ) * profile c C d ρ =
      ∑ x, if twinClass T x = C then (n (magnitude T x) : ℂ) * relPhase c x ^ d else 0 := by
  classical
  unfold profile
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (magnitude T x)]
  · by_cases hx : twinClass T x = C
    · simp [hx]
    · simp [hx]
  · intro ρ _ hρ
    rw [if_neg (fun h => hρ h.2.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ x)) h

/-! ### Aligned magnitudes from Tests 2 and 3 -/

/-- A positive real number that is a root of unity is `1`. -/
theorem eq_one_of_pos_of_isOfFinOrder {t : ℝ} (ht : 0 < t) (h : IsOfFinOrder (t : ℂ)) : t = 1 := by
  have hn := norm_tors h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hn
  exact hn

/-- The profile at the degree `0` counts the colours of the class with a given magnitude. -/
theorem profile_zero (C : TwinClass T) (ρ : ℝ) :
    profile c C 0 ρ =
      ((Finset.univ.filter fun x => twinClass T x = C ∧ magnitude T x = ρ).card : ℂ) := by
  classical
  unfold profile
  simp only [pow_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

section Aligned

variable (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, T x y ≠ 0)
include hl hr live

omit hl hr live in
/-- By Test 3 at the degree `0`, all classes have the same profile at the degree `0`: the
same magnitudes, each the same number of times. -/
theorem profile_zero_eq {h : ℕ} (hh : 0 < h) (h3 : ProfileTest c h) (C C' : TwinClass T) :
    profile c C 0 = profile c C' 0 := by
  obtain ⟨C₀, hC₀⟩ := h3 0 hh
  have key : ∀ C, profile c C 0 = profile c C₀ 0 := by
    intro C
    have hne : profile c C 0 ≠ 0 := by
      intro h0
      have e := congrFun h0 (magnitude T (c.pick C))
      rw [profile_zero, Pi.zero_apply] at e
      have : (Finset.univ.filter fun x => twinClass T x = C ∧
          magnitude T x = magnitude T (c.pick C)).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨c.pick C, by simp [c.pick_mem]⟩
      exact this (by exact_mod_cast e)
    obtain ⟨ε, hε, e⟩ := hC₀ C hne
    set ρ₀ := magnitude T (c.pick C)
    have e0 := congrFun e ρ₀
    rw [Pi.smul_apply, smul_eq_mul, profile_zero, profile_zero] at e0
    set k := (Finset.univ.filter fun x => twinClass T x = C ∧ magnitude T x = ρ₀).card
    set k₀ := (Finset.univ.filter fun x => twinClass T x = C₀ ∧ magnitude T x = ρ₀).card
    have hk : k ≠ 0 := Finset.card_ne_zero.mpr ⟨c.pick C, by simp [ρ₀, c.pick_mem]⟩
    have hk₀ : (k₀ : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e0; exact hk (by exact_mod_cast e0)
    have hεr : ε = ((k / k₀ : ℝ) : ℂ) := by
      push_cast
      rw [e0]; field_simp
    have hk₀' : (0 : ℝ) < k₀ := by
      rcases Nat.eq_zero_or_pos k₀ with h0 | h0
      · exact absurd (by rw [h0]; simp) hk₀
      · exact_mod_cast h0
    have hpos : (0 : ℝ) < k / k₀ := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hk₀'
    have h1 := eq_one_of_pos_of_isOfFinOrder hpos (hεr ▸ hε)
    rw [hεr, h1, Complex.ofReal_one, one_smul] at e
    exact e
  rw [key C, key C']

/-- **Tests 2 and 3 give aligned magnitudes**: on a side whose relative phases are roots of
unity and whose profiles pass Test 3 at the degree `0`, the magnitudes `ρ(x)` are nonzero, two
proportional rows differ by `ρ(x)/ρ(x')` times a root of unity, two magnitudes differing by a
root of unity are equal, and every class has the same magnitudes, each the same number of
times. -/
theorem alignedMagnitudes_of_tests {h : ℕ} (hh : 0 < h) (h2 : RelPhasesRoots c)
    (h3 : ProfileTest c h) : AlignedMagnitudes T fun x => (magnitude T x : ℂ) where
  ne_zero x := magnitude_ne_zero hl hr live x
  twin x x' y hxx' := by
    have hrep : c.rep x' = c.rep x := by
      unfold ChosenColours.rep; rw [twinClass_eq_iff.mpr hxx']
    have e := row_eq_relPhase c hl hr live x y
    have e' := row_eq_relPhase c hl hr live x' y
    rw [hrep] at e'
    have q : T x y / T x' y / ((magnitude T x : ℂ) / (magnitude T x' : ℂ)) =
        relPhase c x / relPhase c x' := by
      rw [e, e']
      have := magnitude_ne_zero hl hr live x
      have := magnitude_ne_zero hl hr live x'
      have := magnitude_ne_zero hl hr live (c.rep x)
      have := live (c.rep x) y
      have := relPhase_ne_zero c hl hr live x'
      field_simp
    rw [q]
    exact tors_div (h2 x) (h2 x')
  reduced x x' hq := by
    have hp := div_pos (magnitude_pos hl hr live x) (magnitude_pos hl hr live x')
    have e := eq_one_of_pos_of_isOfFinOrder hp (by push_cast; exact hq)
    have := (magnitude_pos hl hr live x').ne'
    have e' : magnitude T x = magnitude T x' := by
      field_simp at e; exact e
    rw [e']
  uniform x x' v := by
    classical
    by_cases hv : ∃ ρ : ℝ, (ρ : ℂ) = v
    · obtain ⟨ρ, rfl⟩ := hv
      have e := congrFun (profile_zero_eq c hh h3 (twinClass T x) (twinClass T x')) ρ
      rw [profile_zero, profile_zero] at e
      have e' := Nat.cast_injective e
      have sx : (Finset.univ.filter fun z => RowsProportional T z x ∧ (magnitude T z : ℂ) = ρ) =
          Finset.univ.filter fun z => twinClass T z = twinClass T x ∧ magnitude T z = ρ := by
        ext z; simp [twinClass_eq_iff]
      have sx' : (Finset.univ.filter fun z => RowsProportional T z x' ∧
          (magnitude T z : ℂ) = ρ) =
          Finset.univ.filter fun z => twinClass T z = twinClass T x' ∧ magnitude T z = ρ := by
        ext z; simp [twinClass_eq_iff]
      rw [sx, sx', e']
    · have e : ∀ w : Fin l, (Finset.univ.filter fun z => RowsProportional T z w ∧
          (magnitude T z : ℂ) = v) = ∅ := by
        intro w
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        exact fun _ hz => hv ⟨_, hz⟩
      rw [e x, e x']

end Aligned

end SymPlGH.Paper.Stages
