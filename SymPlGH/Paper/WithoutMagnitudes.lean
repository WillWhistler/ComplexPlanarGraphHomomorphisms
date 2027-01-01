module

public import SymPlGH.Paper.Formula.Moments
public import SymPlGH.Structure.Lift.Counts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Magnitudes, local factors and the block without magnitudes

Section 20, for a complex table `B : Fin l → Fin r → ℂ` read with two sides and
any multiplicities. The rows are described by the library's tests (`Structure.Lift.Tests`):
`rowLevel B x` is the squared norm of the row `x`, `rowRep B x` the representative of its twin
class, `rowPhase B x` its relative phase, and `rowProfile B x d` the profile of its class at
the degree `d`, with one component for each row level. The columns are the rows of
`transposeTable B`.

* `magnitude B x` is the norm of the row `x` divided by the least row norm, and
  `levelMagnitude B L` the magnitude belonging to the row level `L`.
* `Admissible B n` says that the multiplicities `n`, indexed by the magnitudes, are positive
  and that `∑_ρ n_ρ π_C(d)_ρ` is nonzero whenever the profile `π_C(d)` is nonzero.
* `localFactor B n d` is `∑_ρ p(d)_ρ ρ^d / ∑_ρ n_ρ p(d)_ρ` for the profile `p(d)` of a class
  that does not vanish at `d`, and zero if every class vanishes at `d`.
* `withoutMagnitudes B n n'` is the block without magnitudes: each row `x` is repeated
  `n (magnitude B x)` times, each column `y` is repeated `n' (magnitude (transposeTable B) y)`
  times, and the entry is `B x y / (ρ(x) ρ'(y))`. For a symmetric table with one list of
  multiplicities, `symmetricWithoutMagnitudes B n` is the same construction on one set of
  colours.

For a table without zero entry, every entry is `ρ(x) u_x ρ'(y) u'_y` times a number depending
only on the two twin classes (`entry_eq_core`), and under the profile law the class sums of
`(ρ u)^d` are `localFactor B n d` times the class sums of `n_ρ u^d` (`twinSum_localFactor`).
-/

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure
open scoped BigOperators

variable {l r : ℕ}

section Row

variable (B : Fin l → Fin r → ℂ)

/-- The least squared row norm of a table; zero if the table has no row. -/
def minRowLevel : ℝ :=
  if h : 0 < l then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (rowLevel B) else 0

/-- The magnitude belonging to a squared row norm `L`: `√L` divided by the least row norm. -/
def levelMagnitude (L : ℝ) : ℝ :=
  Real.sqrt L / Real.sqrt (minRowLevel B)

/-- **The magnitude of a row**: its norm divided by the least row norm of the table. -/
def magnitude (x : Fin l) : ℝ :=
  levelMagnitude B (rowLevel B x)

/-- **Admissible multiplicities** for the rows: a positive integer for each magnitude, such
that `∑_ρ n_ρ π_C(d)_ρ ≠ 0` for every twin class `C` and degree `d` with `π_C(d) ≠ 0`. The
profile has one component for each squared row norm `L`, which belongs to the magnitude
`levelMagnitude B L`. -/
def Admissible (n : ℝ → ℕ) : Prop :=
  (∀ x, 0 < n (magnitude B x)) ∧
    ∀ x d, rowProfile B x d ≠ 0 →
      ∑ L ∈ Finset.univ.image (rowLevel B), (n (levelMagnitude B L) : ℂ) * rowProfile B x d L ≠ 0

open Classical in
/-- **The local factor** at the degree `d`: `∑_ρ p(d)_ρ ρ^d / ∑_ρ n_ρ p(d)_ρ` for the profile
`p(d)` of a twin class that does not vanish at `d`, and zero if every class vanishes at `d`.
Under the profile law every class that does not vanish gives the same quotient
(`localFactor_eq_of_ne_zero`). -/
def localFactor (n : ℝ → ℕ) (d : ℕ) : ℂ :=
  if h : ∃ x, rowProfile B x d ≠ 0 then
    (∑ L ∈ Finset.univ.image (rowLevel B),
        rowProfile B (Classical.choose h) d L * (levelMagnitude B L : ℂ) ^ d) /
      ∑ L ∈ Finset.univ.image (rowLevel B),
        (n (levelMagnitude B L) : ℂ) * rowProfile B (Classical.choose h) d L
  else 0

/-- The colours of the block without magnitudes on the side of the rows: a row `x` with a
number below its multiplicity `n (magnitude B x)`. -/
abbrev Copies (n : ℝ → ℕ) : Type :=
  Σ x : Fin l, Fin (n (magnitude B x))

/-- The row of `B` of which a colour of the block without magnitudes is a copy, the colours
being numbered. -/
def copyRow (n : ℝ → ℕ) (i : Fin (Fintype.card (Copies B n))) : Fin l :=
  ((Fintype.equivFin (Copies B n)).symm i).1

end Row

/-- **The block without magnitudes** of a table read with two sides, for multiplicities `n`
on the rows and `n'` on the columns: every row `x` is repeated `n (magnitude B x)` times,
every column `y` is repeated `n' (magnitude (transposeTable B) y)` times, and the entry at
copies of `x` and `y` is `B x y / (ρ(x) ρ'(y))`. -/
def withoutMagnitudes (B : Fin l → Fin r → ℂ) (n n' : ℝ → ℕ) :
    Fin (Fintype.card (Copies B n)) → Fin (Fintype.card (Copies (transposeTable B) n')) → ℂ :=
  copyTable B (copyRow B n) (copyRow (transposeTable B) n')
    (fun x => (magnitude B x : ℂ)⁻¹) (fun y => (magnitude (transposeTable B) y : ℂ)⁻¹)

/-- **The block without magnitudes of a symmetric table**, with the same multiplicities on
both sides: one set of colours, every colour `x` repeated `n (magnitude B x)` times, and the
entry at copies of `x` and `x'` is `B x x' / (ρ(x) ρ(x'))`. -/
def symmetricWithoutMagnitudes (B : Fin l → Fin l → ℂ) (n : ℝ → ℕ) :
    Fin (Fintype.card (Copies B n)) → Fin (Fintype.card (Copies B n)) → ℂ :=
  copyTable B (copyRow B n) (copyRow B n) (fun x => (magnitude B x : ℂ)⁻¹)
    (fun x => (magnitude B x : ℂ)⁻¹)

section Copies

variable (B : Fin l → Fin r → ℂ) (n : ℝ → ℕ)

/-- A sum over the copies is a sum over the rows weighted by the multiplicities. -/
theorem sum_copyRow {M : Type} [AddCommMonoid M] (g : Fin l → M) :
    ∑ i, g (copyRow B n i) = ∑ x, n (magnitude B x) • g x := by
  unfold copyRow
  rw [Equiv.sum_comp (Fintype.equivFin (Copies B n)).symm (fun s => g s.1), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- With positive multiplicities every row has a copy. -/
theorem copyRow_surjective (pos : ∀ x, 0 < n (magnitude B x)) :
    Function.Surjective (copyRow B n) := fun x =>
  ⟨Fintype.equivFin (Copies B n) ⟨x, ⟨0, pos x⟩⟩, by simp [copyRow]⟩

end Copies

section Decomposition

variable (B : Fin l → Fin r → ℂ)

/-- Proportional rows: the squared norms are in the ratio of the squared modulus. -/
theorem rowLevel_of_ratio {x x' : Fin l} {μ : ℂ} (rows : ∀ y, B x y = μ * B x' y) :
    rowLevel B x = Complex.normSq μ * rowLevel B x' := by
  unfold rowLevel
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [rows y, map_mul]

/-- Proportional rows: the magnitudes are in the ratio of the modulus. -/
theorem magnitude_of_ratio {x x' : Fin l} {μ : ℂ} (rows : ∀ y, B x y = μ * B x' y) :
    magnitude B x = ‖μ‖ * magnitude B x' := by
  unfold magnitude levelMagnitude
  rw [rowLevel_of_ratio B rows, Real.sqrt_mul (Complex.normSq_nonneg μ),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), mul_div_assoc]

variable {B}

theorem minRowLevel_pos (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) :
    0 < minRowLevel B := by
  unfold minRowLevel
  simp only [hl, ↓reduceDIte]
  exact (Finset.lt_inf'_iff _).mpr fun x _ => rowLevel_pos live hr x

theorem magnitude_pos (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (x : Fin l) :
    0 < magnitude B x :=
  div_pos (Real.sqrt_pos.mpr (rowLevel_pos live hr x))
    (Real.sqrt_pos.mpr (minRowLevel_pos hl hr live))

/-- The relation between a row and the representative of its twin class:
`B x y = (ρ(x) / ρ(x_C)) u_x B x_C y`. -/
theorem row_eq_rep (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (x : Fin l) (y : Fin r) :
    B x y = (magnitude B x : ℂ) / (magnitude B (rowRep B x) : ℂ) * rowPhase B x *
      B (rowRep B x) y := by
  obtain ⟨μ, hμ, rows⟩ := rowsProportional_rowRep B x
  have lev := rowLevel_pos live hr (rowRep B x)
  have hm : (magnitude B (rowRep B x) : ℂ) ≠ 0 := by
    exact_mod_cast (magnitude_pos hl hr live (rowRep B x)).ne'
  have hn : (‖μ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hμ)
  rw [SymPlGH.Paper.Formula.rowPhase_eq_of_ratio B x rows lev, magnitude_of_ratio B rows, rows y]
  push_cast
  field_simp

/-- The number on which an entry depends besides the magnitudes and the relative phases: the
entry at the two representatives divided by their magnitudes. -/
def core (B : Fin l → Fin r → ℂ) (x : Fin l) (y : Fin r) : ℂ :=
  B x y / ((magnitude B x : ℂ) * (magnitude (transposeTable B) y : ℂ))

/-- **Summing over the twins.** For a table without zero entry,
`B x y = ρ(x) u_x ρ'(y) u'_y B̲(C, C')`, with `B̲` read at the representatives of the twin
classes. -/
theorem entry_eq_core (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (x : Fin l)
    (y : Fin r) :
    B x y = (magnitude B x : ℂ) * rowPhase B x *
      ((magnitude (transposeTable B) y : ℂ) * rowPhase (transposeTable B) y) *
        core B (rowRep B x) (rowRep (transposeTable B) y) := by
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  have col := row_eq_rep (B := transposeTable B) hr hl live' y (rowRep B x)
  simp only [transposeTable] at col
  rw [row_eq_rep hl hr live x y, col]
  unfold core
  have hm : (magnitude B (rowRep B x) : ℂ) ≠ 0 := by
    exact_mod_cast (magnitude_pos hl hr live (rowRep B x)).ne'
  have hm' : (magnitude (transposeTable B) (rowRep (transposeTable B) y) : ℂ) ≠ 0 := by
    exact_mod_cast (magnitude_pos hr hl live' _).ne'
  field_simp

/-- The entries of the block without magnitudes: `u_x u'_y B̲(C, C')`. -/
theorem withoutMagnitudes_apply (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0)
    (n n' : ℝ → ℕ) (i : Fin (Fintype.card (Copies B n)))
    (j : Fin (Fintype.card (Copies (transposeTable B) n'))) :
    withoutMagnitudes B n n' i j =
      rowPhase B (copyRow B n i) * rowPhase (transposeTable B) (copyRow (transposeTable B) n' j) *
        core B (rowRep B (copyRow B n i)) (rowRep (transposeTable B) (copyRow (transposeTable B) n' j)) := by
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  have hm : (magnitude B (copyRow B n i) : ℂ) ≠ 0 := by
    exact_mod_cast (magnitude_pos hl hr live _).ne'
  have hm' : (magnitude (transposeTable B) (copyRow (transposeTable B) n' j) : ℂ) ≠ 0 := by
    exact_mod_cast (magnitude_pos hr hl live' _).ne'
  unfold withoutMagnitudes copyTable
  rw [entry_eq_core hl hr live]
  field_simp

end Decomposition

section ClassSums

variable {B : Fin l → Fin r → ℂ} {n : ℝ → ℕ}

open Classical in
/-- Under the profile law, the level sum of a profile against `ρ^d` is the local factor times
the level sum against the multiplicities, for every class. -/
theorem levelSum_localFactor (law : RowProfileLaw B) (adm : Admissible B n) (d : ℕ)
    (o : Fin l) :
    (∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * (levelMagnitude B L : ℂ) ^ d) =
      localFactor B n d *
        ∑ L ∈ Finset.univ.image (rowLevel B), (n (levelMagnitude B L) : ℂ) * rowProfile B o d L := by
  set S := Finset.univ.image (rowLevel B)
  unfold localFactor
  split_ifs with h
  · set o₀ := Classical.choose h
    have act₀ : rowProfile B o₀ d ≠ 0 := Classical.choose_spec h
    have hD₀ := adm.2 o₀ d act₀
    rcases law d with zero | ⟨cv, _, hω⟩
    · exact absurd (zero o₀) act₀
    · choose ω _ hprof using hω
      have split : ∀ o (g : ℝ → ℂ), (∑ L ∈ S, rowProfile B o d L * g L) =
          ω o * ∑ L ∈ S, cv L * g L := by
        intro o g
        rw [hprof o, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have split' : ∀ o (g : ℝ → ℂ), (∑ L ∈ S, g L * rowProfile B o d L) =
          ω o * ∑ L ∈ S, cv L * g L := by
        intro o g
        rw [← split o g]
        exact Finset.sum_congr rfl fun L _ => mul_comm _ _
      rw [split' o₀] at hD₀
      rw [split o, split o₀, split' o, split' o₀]
      have hω₀ : ω o₀ ≠ 0 := left_ne_zero_of_mul hD₀
      have hcv : (∑ L ∈ S, cv L * (n (levelMagnitude B L) : ℂ)) ≠ 0 := right_ne_zero_of_mul hD₀
      field_simp
  · have hz : rowProfile B o d = 0 := by
      by_contra hne
      exact h ⟨o, hne⟩
    simp [hz]

/-- **The sums over one twin class.** Under the profile law, for admissible multiplicities,
the sum of `(ρ(x) u_x)^d` over a twin class is the local factor at `d` times the sum of
`n_ρ(x) u_x^d`. A number that represents no class gives two empty sums. -/
theorem twinSum_localFactor (law : RowProfileLaw B) (adm : Admissible B n) (c : Fin l)
    (d : ℕ) :
    (∑ x, if rowRep B x = c then ((magnitude B x : ℂ) * rowPhase B x) ^ d else 0) =
      localFactor B n d *
        ∑ x, (n (magnitude B x) : ℂ) * (if rowRep B x = c then rowPhase B x ^ d else 0) := by
  classical
  by_cases hc : ∃ x₀, rowRep B x₀ = c
  · obtain ⟨x₀, rfl⟩ := hc
    have cond : ∀ x, rowRep B x = rowRep B x₀ ↔ RowsProportional B x x₀ := fun x =>
      (rowsProportional_iff_rowRep_eq B x x₀).symm
    have e1 := SymPlGH.Paper.Formula.classSum_eq_levelSum B x₀ d
      (fun L => (levelMagnitude B L : ℂ) ^ d)
    have e2 := SymPlGH.Paper.Formula.classSum_eq_levelSum B x₀ d
      (fun L => (n (levelMagnitude B L) : ℂ))
    have lhs : (∑ x, if rowRep B x = rowRep B x₀ then
        ((magnitude B x : ℂ) * rowPhase B x) ^ d else 0) =
        ∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B x₀ d L * (levelMagnitude B L : ℂ) ^ d := by
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e1
      simp only [cond x, magnitude]
      split_ifs <;> ring
    have rhs : (∑ x, (n (magnitude B x) : ℂ) *
        (if rowRep B x = rowRep B x₀ then rowPhase B x ^ d else 0)) =
        ∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B x₀ d L * (n (levelMagnitude B L) : ℂ) := by
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e2
      simp only [cond x, magnitude]
      split_ifs <;> ring
    rw [lhs, rhs, levelSum_localFactor law adm d x₀]
    congr 1
    exact Finset.sum_congr rfl fun L _ => mul_comm _ _
  · simp only [not_exists] at hc
    simp [hc]

/-- Every twin class that does not vanish at `d` gives the local factor. -/
theorem localFactor_eq_of_ne_zero (law : RowProfileLaw B) (adm : Admissible B n) {o : Fin l}
    {d : ℕ} (active : rowProfile B o d ≠ 0) :
    localFactor B n d =
      (∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * (levelMagnitude B L : ℂ) ^ d) /
        ∑ L ∈ Finset.univ.image (rowLevel B), (n (levelMagnitude B L) : ℂ) * rowProfile B o d L := by
  rw [levelSum_localFactor law adm d o, mul_div_cancel_right₀ _ (adm.2 o d active)]

end ClassSums

end SymPlGH.Paper.Magnitudes

end
