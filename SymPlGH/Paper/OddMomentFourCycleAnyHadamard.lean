module

public import SymPlGH.Evaluation.Ordinary.ClassWordCable
public import SymPlGH.Evaluation.Ordinary.ClassStateExpectation
public import SymPlGH.Evaluation.Ordinary.ClassCodeRays
public import SymPlGH.Hardness.Ordinary.Channel.WordBridge
public import SymPlGH.Paper.CommutingSlicesDual
public import SymPlGH.Paper.OddMomentPassages

/-!
# The four-cycle of any symmetric Hadamard matrix is a passage (Lemma 17.3)

Let `H` be any symmetric complex Hadamard matrix of order `n`; neither the unit diagonal nor
finite type is assumed. Its four-cycle is
`P((a₃, a₄), (a₁, a₂)) = H(a₃, a₄) H(a₁, a₂) H̄(a₃, a₁) H̄(a₄, a₂) / n` (`fourCycleOf`).

* `fourCycleOf_unitary`: `P` is unitary.
* The passage of the colour wire through the colour wire, in each of its two variables: the
  copying tensor passes (`fourCycleOf_copy_right`, `fourCycleOf_copy_left`), the all-ones vector
  is carried across (`fourCycleOf_unit_right`, `fourCycleOf_unit_left`), and the sums of the
  inverse passage (`fourCycleOf_sum_out`, `fourCycleOf_sum_out₂`).
* `fourCycleOf_star_reverse`: reversing a wire conjugates `P`; `fourCycleOf_swap`: `P` is
  unchanged when both inputs and both outputs are exchanged.
* In the structural alphabet: the four-cycle of `H` is that of the unit-diagonal matrix
  `normalized H` (`fourCycle_normalized`), the matrix `g_a g_b H(a, b)` for unimodular `g_a`
  with `g_a² H(a, a) = 1`; the four-cycle is unchanged by such a gauge (`fourCycleOf_gauge`).
  So the alphabet forms of the passage and the laws of the cable over every word hold for the
  four-cycle of `H` (`normalized_copy_passageNatural`, ..., `normalized_wordCable_laws`).

The unit-diagonal statements are the case `H = D.H` (`fourCycle_unitary'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel SymPlGH.Paper.DualAnyChoice
open Matrix
open scoped Matrix

section Gauge

variable {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)

/-- The four-cycle of a matrix:
`P((a₃, a₄), (a₁, a₂)) = H(a₃, a₄) H(a₁, a₂) H̄(a₃, a₁) H̄(a₄, a₂) / n`. -/
def fourCycleOf : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun de ab => H de.1 de.2 * H ab.1 ab.2 * star (H de.1 ab.1) * star (H de.2 ab.2) / n

theorem fourCycle_eq_fourCycleOf (D : TriangleData n) : fourCycle D = fourCycleOf D.H := rfl

/-- **The four-cycle is unchanged by a unimodular gauge** `H(a, b) ↦ g_a g_b H(a, b)`. -/
theorem fourCycleOf_gauge {g : Fin n → ℂ} (hg : ∀ a, star (g a) * g a = 1) :
    fourCycleOf (Channel.gauge 1 g H) = fourCycleOf H := by
  ext ⟨d, e⟩ ⟨a, b⟩
  simp only [fourCycleOf, Channel.gauge, Matrix.of_apply, one_mul, star_mul']
  congr 1
  calc g d * H d e * g e * (g a * H a b * g b) * (star (g d) * star (H d a) * star (g a)) *
        (star (g e) * star (H e b) * star (g b))
      = (star (g d) * g d) * (star (g e) * g e) * (star (g a) * g a) * (star (g b) * g b) *
          (H d e * H a b * star (H d a) * star (H e b)) := by ring
    _ = H d e * H a b * star (H d a) * star (H e b) := by rw [hg, hg, hg, hg]; ring

/-- Reversing a wire conjugates the four-cycle (no hypothesis on `H`). -/
theorem fourCycleOf_star_reverse (a₁ a₂ a₃ a₄ : Fin n) :
    star (fourCycleOf H (a₃, a₄) (a₁, a₂)) = fourCycleOf H (a₃, a₁) (a₄, a₂) := by
  simp only [fourCycleOf, star_div₀, star_mul', star_star, star_natCast]
  ring

/-- For symmetric `H` the four-cycle is unchanged when both inputs and both outputs are
exchanged. -/
theorem fourCycleOf_swap (hsym : ∀ i j, H i j = H j i) (d u a c : Fin n) :
    fourCycleOf H (d, u) (a, c) = fourCycleOf H (u, d) (c, a) := by
  simp only [fourCycleOf]
  rw [hsym u d, hsym c a]
  ring

end Gauge

section Normalized

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

/-- The gauge of the diagonal: unimodular `g_a` with `g_a² H(a, a) = 1`. -/
def diagRoot (hH : H.IsHadamard) : Fin n → ℂ := (exists_diag_root hH).choose

theorem diagRoot_unit (hH : H.IsHadamard) (a : Fin n) : star (diagRoot hH a) * diagRoot hH a = 1 :=
  (exists_diag_root hH).choose_spec.1 a

theorem diagRoot_diag (hH : H.IsHadamard) (a : Fin n) :
    diagRoot hH a * diagRoot hH a * H a a = 1 :=
  (exists_diag_root hH).choose_spec.2 a

/-- **The unit-diagonal choice of a symmetric Hadamard matrix**: `g_a g_b H(a, b)`, as triangle
data. -/
def normalized (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) (hn : 0 < n) : TriangleData n :=
  triangleDataOf (isHadamard_gauge hH (diagRoot_unit hH))
    (fun i j => by simp only [Channel.gauge, Matrix.of_apply, hsym i j]; ring)
    (fun i => by
      simp only [Channel.gauge, Matrix.of_apply, one_mul]
      linear_combination diagRoot_diag hH i)
    (Equiv.refl (Fin n)) hn

/-- The four-cycle of the unit-diagonal choice is the four-cycle of `H`. -/
theorem fourCycle_normalized (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) (hn : 0 < n) :
    fourCycle (normalized hH hsym hn) = fourCycleOf H :=
  fourCycleOf_gauge H (diagRoot_unit hH)

variable (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
include hH hsym

/-- **The four-cycle is unitary** (Lemma 17.3), for every symmetric Hadamard matrix. -/
theorem fourCycleOf_unitary : (fourCycleOf H)ᴴ * fourCycleOf H = 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    ext ⟨a, _⟩
    exact a.elim0
  · rw [← fourCycle_normalized hH hsym hn]
    exact fourCycle_unitary _

/-- The copying tensor passes the four-cycle, second variable. -/
theorem fourCycleOf_copy_right (y₁ y₂ e' e x : Fin n) :
    ∑ q, fourCycleOf H (y₁, q) (e, x) * fourCycleOf H (y₂, e') (q, x) =
      if y₁ = y₂ then fourCycleOf H (y₁, e') (e, x) else 0 := by
  have hn : 0 < n := Fin.pos y₁
  rw [← fourCycle_normalized hH hsym hn]
  exact fourCycle_copy_right _ y₁ y₂ e' e x

/-- The all-ones vector is carried across the four-cycle, second variable. -/
theorem fourCycleOf_unit_right (y e' e : Fin n) :
    ∑ y', fourCycleOf H (y, e') (e, y') = if e' = e then 1 else 0 := by
  have hn : 0 < n := Fin.pos y
  rw [← fourCycle_normalized hH hsym hn]
  exact fourCycle_unit_right _ y e' e

/-- The copying tensor passes the four-cycle, first variable. -/
theorem fourCycleOf_copy_left (z a b x₀ z₀ : Fin n) :
    ∑ m, fourCycleOf H (z, a) (x₀, m) * fourCycleOf H (m, b) (x₀, z₀) =
      if a = b then fourCycleOf H (z, a) (x₀, z₀) else 0 := by
  have hn : 0 < n := Fin.pos z
  rw [← fourCycle_normalized hH hsym hn]
  exact fourCycle_copy_left _ z a b x₀ z₀

/-- The all-ones vector is carried across the four-cycle, first variable. -/
theorem fourCycleOf_unit_left (z x' z₀ : Fin n) :
    ∑ x, fourCycleOf H (z, x') (x, z₀) = if z = z₀ then 1 else 0 := by
  have hn : 0 < n := Fin.pos z
  rw [← fourCycle_normalized hH hsym hn]
  exact fourCycle_unit_left _ z x' z₀

/-- The inverse of the four-cycle carries the all-ones vector across, first output. -/
theorem fourCycleOf_sum_out (e' a b : Fin n) :
    ∑ d, fourCycleOf H (d, e') (a, b) = if e' = a then 1 else 0 := by
  have hn : 0 < n := Fin.pos a
  rw [← fourCycle_normalized hH hsym hn]
  exact four_sum_out _ e' a b

/-- The inverse of the four-cycle carries the all-ones vector across, second output. -/
theorem fourCycleOf_sum_out₂ (d a b : Fin n) :
    ∑ e', fourCycleOf H (d, e') (a, b) = if d = b then 1 else 0 := by
  have hn : 0 < n := Fin.pos a
  rw [← fourCycle_normalized hH hsym hn]
  exact four_sum_out₂ _ d a b

variable (hn : 0 < n)

/-- The structural cross of the unit-diagonal choice is the four-cycle of `H`. -/
theorem structuralCross_normalized (ℓ ℓ' : Unit) :
    structuralCross (normalized hH hsym hn) ℓ ℓ' = fourCycleOf H :=
  fourCycle_normalized hH hsym hn

/-- The copying tensor passes the four-cycle of `H` in the second variable (alphabet form). -/
theorem normalized_copy_passageNatural (ℓ : Unit) :
    PassageNatural (structuralAlphabet (normalized hH hsym hn))
      ((structuralAlphabet (normalized hH hsym hn)).dim ℓ)
      (fun ℓ' => structuralCross (normalized hH hsym hn) ℓ ℓ')
      ((structuralAlphabet (normalized hH hsym hn)).read StructuralGen.copy) :=
  copy_passageNatural _ ℓ

/-- The all-ones vector is carried across the four-cycle of `H`, second variable (alphabet
form). -/
theorem normalized_unit_passageNatural (ℓ : Unit) :
    PassageNatural (structuralAlphabet (normalized hH hsym hn))
      ((structuralAlphabet (normalized hH hsym hn)).dim ℓ)
      (fun ℓ' => structuralCross (normalized hH hsym hn) ℓ ℓ')
      ((structuralAlphabet (normalized hH hsym hn)).read StructuralGen.unit) :=
  unit_passageNatural _ ℓ

/-- The copying tensor passes the four-cycle of `H` in the first variable (alphabet form). -/
theorem normalized_copy_naturalLeft (ℓ : Unit) :
    NaturalLeft (structuralAlphabet (normalized hH hsym hn)) (structuralCross (normalized hH hsym hn))
      ((structuralAlphabet (normalized hH hsym hn)).read StructuralGen.copy) (.letter ℓ) :=
  copy_naturalLeft _ ℓ

/-- The all-ones vector is carried across the four-cycle of `H`, first variable (alphabet
form). -/
theorem normalized_unit_naturalLeft (ℓ : Unit) :
    NaturalLeft (structuralAlphabet (normalized hH hsym hn)) (structuralCross (normalized hH hsym hn))
      ((structuralAlphabet (normalized hH hsym hn)).read StructuralGen.unit) (.letter ℓ) :=
  unit_naturalLeft _ ℓ

/-- The cable of the colour wire past every word, built from the four-cycle of `H`, satisfies
the laws of a passage. -/
theorem normalized_wordCable_laws (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Z : Word Unit) :
    CableLaws (wordCable (normalized hH hsym hn) PK Z) :=
  wordCable_laws _ PK Z

end Normalized

section UnitDiagonal

variable {n : ℕ} (D : TriangleData n)

/-- The matrix of triangle data is a Hadamard matrix. -/
theorem isHadamard_of_triangleData : D.H.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j => mem_unitary_of ?_) ?_ ?_
  · rw [mul_comm]; exact D.entry_unit i j
  · rw [Fintype.card_fin]; exact D.row_hadamard
  · rw [Fintype.card_fin]; exact IsRegular.of_ne_zero D.n_ne_zero

/-- The unit-diagonal case of `fourCycleOf_unitary`. -/
theorem fourCycle_unitary' : (fourCycle D)ᴴ * fourCycle D = 1 :=
  fourCycleOf_unitary (isHadamard_of_triangleData D) D.symmetric

/-- The unit-diagonal case of `fourCycleOf_star_reverse`. -/
theorem fourCycle_star_reverse' (a₁ a₂ a₃ a₄ : Fin n) :
    star (fourCycle D (a₃, a₄) (a₁, a₂)) = fourCycle D (a₃, a₁) (a₄, a₂) :=
  fourCycleOf_star_reverse D.H a₁ a₂ a₃ a₄

/-- The unit-diagonal case of `fourCycleOf_swap`. -/
theorem fourCycle_swap' (d u a c : Fin n) :
    fourCycle D (d, u) (a, c) = fourCycle D (u, d) (c, a) :=
  fourCycleOf_swap D.H D.symmetric d u a c

end UnitDiagonal

end SymPlGH.Paper.OddMoment

end
