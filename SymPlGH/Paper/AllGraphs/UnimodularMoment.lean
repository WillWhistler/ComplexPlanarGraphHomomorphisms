module

public import Mathlib

@[expose] public section

attribute [local simp] Function.swap

/-!
# The four-row moment of a complex Hadamard matrix with unimodular entries

Let `h` be a complex matrix of order `m` with entries of absolute value `1`
whose rows are orthogonal: `Σ_c h(a,c) conj h(b,c) = m [a = b]`. Its columns are
then orthogonal too. For rows `a`, `b`, `x`, `y` put

  `T(a,b,x,y) = Σ_c h(a,c) conj h(b,c) h(x,c) conj h(y,c)`,
  `F(a,b) = Σ_{x,y} |T(a,b,x,y)|⁴`.

Then `F(a,a) = m⁵` and `F(a,b) > 0`. By the Parseval identity
`Σ_y |T(a,b,x,y)|² = m²` and the bound `|T| ≤ m`, with equality only when all the
terms of `T` are equal, `F(a,b) < m⁵` as soon as for some `x` the vector
`h_a ∘ conj h_b ∘ h_x` is not a multiple of a row.
-/

namespace SymPlGH.Paper.AllGraphs

open scoped BigOperators ComplexConjugate

section Unimodular

variable {ι : Type*} [Fintype ι]

/-- For `m` unimodular complex numbers `ζ_c` with sum `S`,
`Σ_c |m ζ_c - S|² = m³ - m |S|²`. -/
theorem sum_normSq_sub_sum (ζ : ι → ℂ) (hζ : ∀ c, ζ c * conj (ζ c) = 1) :
    ∑ c, Complex.normSq ((Fintype.card ι : ℂ) * ζ c - ∑ c', ζ c') =
      (Fintype.card ι : ℝ) ^ 3 - Fintype.card ι * Complex.normSq (∑ c, ζ c) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj]
  set S := ∑ c', ζ c'
  set n : ℂ := (Fintype.card ι : ℂ)
  have hS : conj S = ∑ c, conj (ζ c) := map_sum _ _ _
  have expand : ∀ c, (n * ζ c - S) * conj (n * ζ c - S) =
      n ^ 2 * (ζ c * conj (ζ c)) - n * conj S * ζ c - n * S * conj (ζ c) + S * conj S := by
    intro c
    simp only [map_sub, map_mul, Complex.conj_natCast, n]
    ring
  simp only [expand, hζ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hS]
  ring

/-- `|Σ_c ζ_c|² ≤ m²` for `m` unimodular terms. -/
theorem normSq_sum_le (ζ : ι → ℂ) (hζ : ∀ c, ζ c * conj (ζ c) = 1) :
    Complex.normSq (∑ c, ζ c) ≤ (Fintype.card ι : ℝ) ^ 2 := by
  have h := sum_normSq_sub_sum ζ hζ
  have hnn : 0 ≤ ∑ c, Complex.normSq ((Fintype.card ι : ℂ) * ζ c - ∑ c', ζ c') :=
    Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hpos' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
    nlinarith [Complex.normSq_nonneg (∑ c, ζ c)]

/-- Equality `|Σ_c ζ_c|² = m²` for `m` unimodular terms holds only if all the
terms are equal. -/
theorem eq_const_of_normSq_sum_eq (ζ : ι → ℂ) (hζ : ∀ c, ζ c * conj (ζ c) = 1)
    (h : Complex.normSq (∑ c, ζ c) = (Fintype.card ι : ℝ) ^ 2) :
    ∃ l : ℂ, ∀ c, ζ c = l := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    exact ⟨0, fun c => isEmptyElim c⟩
  have hpos' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
  have hsum := sum_normSq_sub_sum ζ hζ
  rw [h] at hsum
  have hzero : ∑ c, Complex.normSq ((Fintype.card ι : ℂ) * ζ c - ∑ c', ζ c') = 0 := by
    rw [hsum]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg _).mp hzero
  refine ⟨(∑ c', ζ c') / (Fintype.card ι : ℂ), fun c => ?_⟩
  have hc := Complex.normSq_eq_zero.mp (hall c (Finset.mem_univ c))
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp
  linear_combination hc

end Unimodular

section Moment

variable {ι : Type*} [Fintype ι]

/-- `T(a,b,x,y) = Σ_c h(a,c) conj h(b,c) h(x,c) conj h(y,c)`. -/
def fourTerm (h : ι → ι → ℂ) (a b x y : ι) : ℂ :=
  ∑ c, h a c * conj (h b c) * h x c * conj (h y c)

/-- The four-row moment `F(a,b) = Σ_{x,y} |T(a,b,x,y)|⁴`. -/
noncomputable def fourMoment (h : ι → ι → ℂ) (a b : ι) : ℝ :=
  ∑ x, ∑ y, Complex.normSq (fourTerm h a b x y) ^ 2

theorem fourMoment_nonneg (h : ι → ι → ℂ) (a b : ι) : 0 ≤ fourMoment h a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- Renumbering the colours renumbers the moment. -/
theorem fourMoment_equiv {κ : Type*} [Fintype κ] (h : ι → ι → ℂ) (e : κ ≃ ι) (a b : κ) :
    fourMoment (fun i j => h (e i) (e j)) a b = fourMoment h (e a) (e b) := by
  unfold fourMoment fourTerm
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  congr 2
  exact Fintype.sum_equiv e _ _ fun c => rfl

/-- `T` with the roles of the two pairs exchanged is the conjugate. -/
theorem fourTerm_swap (h : ι → ι → ℂ) (a b x y : ι) :
    fourTerm h b a y x = conj (fourTerm h a b x y) := by
  unfold fourTerm
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_mul, Complex.conj_conj]
  ring

theorem fourMoment_comm (h : ι → ι → ℂ) (a b : ι) : fourMoment h a b = fourMoment h b a := by
  unfold fourMoment
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [fourTerm_swap h a b x y, Complex.normSq_conj]

variable [DecidableEq ι] {h : ι → ι → ℂ}

/-- The hypotheses: unimodular entries and orthogonal rows and columns. -/
structure IsUnimodularHadamard (h : ι → ι → ℂ) : Prop where
  unit : ∀ a c, h a c * conj (h a c) = 1
  row : ∀ a b, ∑ c, h a c * conj (h b c) = if a = b then (Fintype.card ι : ℂ) else 0
  col : ∀ a b, ∑ c, h c a * conj (h c b) = if a = b then (Fintype.card ι : ℂ) else 0

/-- The transpose of a unimodular Hadamard matrix is one. -/
theorem IsUnimodularHadamard.transpose (hh : IsUnimodularHadamard h) :
    IsUnimodularHadamard (fun a b => h b a) where
  unit a c := by
    have := hh.unit c a
    exact this
  row := hh.col
  col := hh.row

/-- Orthogonal rows give orthogonal columns. -/
theorem col_of_row {m : ℕ} {h : Fin m → Fin m → ℂ}
    (hrow : ∀ a b, ∑ c, h a c * conj (h b c) = if a = b then (m : ℂ) else 0) :
    ∀ a b, ∑ c, h c a * conj (h c b) = if a = b then (m : ℂ) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro a; exact Fin.elim0 a
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of h
  have hAA : A * ((m : ℂ)⁻¹ • A.conjTranspose) = 1 := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, A, Matrix.of_apply, smul_eq_mul, Complex.star_def]
    rw [show (∑ j, h a j * ((m : ℂ)⁻¹ * conj (h b j))) =
        (m : ℂ)⁻¹ * ∑ c, h a c * conj (h b c) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring, hrow a b]
    split_ifs <;> simp [hm']
  have hAA' : ((m : ℂ)⁻¹ • A.conjTranspose) * A = 1 := mul_eq_one_comm.mp hAA
  intro a b
  have := congrFun (congrFun hAA' b) a
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, A, Matrix.of_apply, smul_eq_mul, Complex.star_def] at this
  have key : (m : ℂ)⁻¹ * ∑ c, h c a * conj (h c b) = if b = a then 1 else 0 := by
    rw [Finset.mul_sum, ← this]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hsum : ∑ c, h c a * conj (h c b) = (m : ℂ) * ((m : ℂ)⁻¹ * ∑ c, h c a * conj (h c b)) := by
    field_simp
  rw [hsum, key]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

variable (hh : IsUnimodularHadamard h)
include hh

theorem fourTerm_self (a x y : ι) :
    fourTerm h a a x y = if x = y then (Fintype.card ι : ℂ) else 0 := by
  unfold fourTerm
  rw [← hh.row x y]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show h a c * conj (h a c) * h x c * conj (h y c) =
    (h a c * conj (h a c)) * (h x c * conj (h y c)) by ring, hh.unit, one_mul]

theorem fourMoment_self (a : ι) : fourMoment h a a = (Fintype.card ι : ℝ) ^ 5 := by
  unfold fourMoment
  have : ∀ x y, Complex.normSq (fourTerm h a a x y) ^ 2 =
      if x = y then (Fintype.card ι : ℝ) ^ 4 else 0 := by
    intro x y
    rw [fourTerm_self hh]
    split_ifs
    · rw [Complex.normSq_natCast]; ring
    · simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- The Parseval identity `Σ_y |T(a,b,x,y)|² = m²`. -/
theorem sum_normSq_fourTerm (a b x : ι) :
    ∑ y, Complex.normSq (fourTerm h a b x y) = (Fintype.card ι : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj]
  set w : ι → ℂ := fun c => h a c * conj (h b c) * h x c
  have hw : ∀ c, w c * conj (w c) = 1 := fun c => by
    simp only [w, map_mul, Complex.conj_conj]
    rw [show h a c * conj (h b c) * h x c * (conj (h a c) * h b c * conj (h x c)) =
      (h a c * conj (h a c)) * (h b c * conj (h b c)) * (h x c * conj (h x c)) by ring]
    simp [hh.unit]
  have hT : ∀ y, fourTerm h a b x y = ∑ c, w c * conj (h y c) := fun y => rfl
  calc ∑ y, fourTerm h a b x y * conj (fourTerm h a b x y)
      = ∑ y, ∑ c, ∑ c', w c * conj (w c') * (h y c' * conj (h y c)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hT, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        simp only [map_mul, Complex.conj_conj]
        ring
    _ = ∑ c, ∑ c', w c * conj (w c') * ∑ y, h y c' * conj (h y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ _c : ι, (Fintype.card ι : ℂ) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [hh.col, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [hw, one_mul]
    _ = (Fintype.card ι : ℂ) ^ 2 := by simp; ring

theorem normSq_fourTerm_le (a b x y : ι) :
    Complex.normSq (fourTerm h a b x y) ≤ (Fintype.card ι : ℝ) ^ 2 := by
  apply normSq_sum_le
  intro c
  simp only [map_mul, Complex.conj_conj]
  rw [show h a c * conj (h b c) * h x c * conj (h y c) *
      (conj (h a c) * h b c * conj (h x c) * h y c) =
    (h a c * conj (h a c)) * (h b c * conj (h b c)) * (h x c * conj (h x c)) *
      (h y c * conj (h y c)) by ring]
  simp [hh.unit]

theorem normSq_fourTerm_lt (a b x y : ι)
    (hw : ∀ l : ℂ, ¬ ∀ c, h a c * conj (h b c) * h x c = l * h y c) :
    Complex.normSq (fourTerm h a b x y) < (Fintype.card ι : ℝ) ^ 2 := by
  refine lt_of_le_of_ne (normSq_fourTerm_le hh a b x y) fun heq => ?_
  obtain ⟨l, hl⟩ := eq_const_of_normSq_sum_eq
    (fun c => h a c * conj (h b c) * h x c * conj (h y c)) (fun c => by
      simp only [map_mul, Complex.conj_conj]
      rw [show h a c * conj (h b c) * h x c * conj (h y c) *
          (conj (h a c) * h b c * conj (h x c) * h y c) =
        (h a c * conj (h a c)) * (h b c * conj (h b c)) * (h x c * conj (h x c)) *
          (h y c * conj (h y c)) by ring]
      simp [hh.unit]) heq
  apply hw l
  intro c
  have hc := hl c
  have hy : conj (h y c) * h y c = 1 := by rw [mul_comm]; exact hh.unit y c
  calc h a c * conj (h b c) * h x c
      = h a c * conj (h b c) * h x c * (conj (h y c) * h y c) := by rw [hy, mul_one]
    _ = l * h y c := by rw [← mul_assoc, hc]

theorem fourMoment_pos (a b : ι) : 0 < fourMoment h a b := by
  have hT : fourTerm h a b b a = (Fintype.card ι : ℂ) := by
    unfold fourTerm
    rw [show (Fintype.card ι : ℂ) = ∑ _c : ι, (1 : ℂ) by simp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show h a c * conj (h b c) * h b c * conj (h a c) =
      (h a c * conj (h a c)) * (h b c * conj (h b c)) by ring, hh.unit, hh.unit, one_mul]
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have hnn : ∀ x' y', 0 ≤ Complex.normSq (fourTerm h a b x' y') ^ 2 := fun _ _ => by positivity
  unfold fourMoment
  calc (0 : ℝ) < Complex.normSq (fourTerm h a b b a) ^ 2 := by
        rw [hT, Complex.normSq_natCast]; positivity
    _ ≤ ∑ y, Complex.normSq (fourTerm h a b b y) ^ 2 :=
        Finset.single_le_sum (f := fun y => Complex.normSq (fourTerm h a b b y) ^ 2)
          (fun y _ => hnn b y) (Finset.mem_univ a)
    _ ≤ ∑ x', ∑ y, Complex.normSq (fourTerm h a b x' y) ^ 2 :=
        Finset.single_le_sum (f := fun x' => ∑ y, Complex.normSq (fourTerm h a b x' y) ^ 2)
          (fun x' _ => Finset.sum_nonneg fun y _ => hnn x' y) (Finset.mem_univ b)

/-- **The moment lies strictly below the diagonal value.** If for some `x` the
vector `h_a ∘ conj h_b ∘ h_x` is not a multiple of any row, then `F(a,b) < m⁵`. -/
theorem fourMoment_lt (a b x : ι)
    (hw : ∀ (y : ι) (l : ℂ), ¬ ∀ c, h a c * conj (h b c) * h x c = l * h y c) :
    fourMoment h a b < (Fintype.card ι : ℝ) ^ 5 := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hnn : ∀ x' y, 0 ≤ Complex.normSq (fourTerm h a b x' y) := fun _ _ =>
    Complex.normSq_nonneg _
  have hle : ∀ x', ∑ y, Complex.normSq (fourTerm h a b x' y) ^ 2 ≤ n ^ 4 := by
    intro x'
    calc ∑ y, Complex.normSq (fourTerm h a b x' y) ^ 2
        ≤ ∑ y, n ^ 2 * Complex.normSq (fourTerm h a b x' y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (normSq_fourTerm_le hh a b x' y) (hnn x' y)
      _ = n ^ 4 := by rw [← Finset.mul_sum, sum_normSq_fourTerm hh]; ring
  have hlt : ∑ y, Complex.normSq (fourTerm h a b x y) ^ 2 < n ^ 4 := by
    have hsome : ∃ y, 0 < Complex.normSq (fourTerm h a b x y) := by
      by_contra hcon
      push Not at hcon
      have hs := sum_normSq_fourTerm hh a b x
      have hz : ∀ y, Complex.normSq (fourTerm h a b x y) = 0 := fun y =>
        le_antisymm (hcon y) (hnn x y)
      simp only [hz, Finset.sum_const_zero] at hs
      have : (0 : ℝ) < n ^ 2 := by
        have : (0 : ℝ) < n := by
          show (0 : ℝ) < (Fintype.card ι : ℝ)
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
        positivity
      linarith
    obtain ⟨y₀, hy₀⟩ := hsome
    calc ∑ y, Complex.normSq (fourTerm h a b x y) ^ 2
        < ∑ y, n ^ 2 * Complex.normSq (fourTerm h a b x y) := by
          apply Finset.sum_lt_sum
          · intro y _
            rw [sq]
            exact mul_le_mul_of_nonneg_right (normSq_fourTerm_le hh a b x y) (hnn x y)
          · refine ⟨y₀, Finset.mem_univ _, ?_⟩
            rw [sq]
            exact mul_lt_mul_of_pos_right (normSq_fourTerm_lt hh a b x y₀ (hw y₀)) hy₀
      _ = n ^ 4 := by rw [← Finset.mul_sum, sum_normSq_fourTerm hh]; ring
  unfold fourMoment
  calc ∑ x', ∑ y, Complex.normSq (fourTerm h a b x' y) ^ 2 < ∑ _x' : ι, n ^ 4 :=
        Finset.sum_lt_sum (fun x' _ => hle x') ⟨x, Finset.mem_univ _, hlt⟩
    _ = n ^ 5 := by simp [n]; ring

end Moment

end SymPlGH.Paper.AllGraphs
