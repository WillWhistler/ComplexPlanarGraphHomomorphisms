module

public import SymPlGH.Structure.Sheet.Cubic
public import SymPlGH.Structure.Sheet.Nontorsion
public import SymPlGH.Structure.Sheet.Normalize

@[expose] public section

attribute [local simp] Function.swap

/-!
# Rigidity of reduced presentations

Section 47 and Section 40. Let `D` be a zero-free table whose
proportional classes have one size on each shore, and let
`U = (D D^* D)/D` (entrywise quotient, `pathRatio`). Both tables are read
from `D` alone.

In a reduced presentation two rows carry the same word exactly when, for
every column `y`, both ratios `D(x, y)/D(x', y)` and `U(x, y)/U(x', y)` are
roots of unity (`sameWordRows_iff`). Indeed `U` is a product over the axes of
the factors `c_j` of Section 40, and comparing a column of word `s'` with
the column of the same core label and the bit `j` flipped multiplies the two
ratios by `κ_j²` and by `(c_j(1)/c_j(0))²`. These are not both roots of
unity: when `κ_j` is a root of unity the second is not, by the norm argument
of Section 40, which uses `κ_j ∉ {±1, ±i}`.

Hence two reduced presentations have the same word partition on each shore.
Restricted to the columns of one word class, rows are proportional exactly
when they carry the same core label, since the rows of the core are pairwise
nonproportional; so the core partitions agree too, and the two presentations
have equally many core labels and equally many axes.
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators ComplexConjugate Matrix

section ProductTables

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A table on words that is a product over the axes. -/
def prodTable (f : E → Bool → Bool → ℂ) (s u : E → Bool) : ℂ := ∏ j, f j (s j) (u j)

theorem prod_update_mul (F : E → Bool → ℂ) (u : E → Bool) (k : E) (w : Bool) :
    (∏ j, F j (Function.update u k w j)) * F k (u k) = (∏ j, F j (u j)) * F k w := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have rest : ∏ j ∈ Finset.univ.erase k, F j (Function.update u k w j) =
      ∏ j ∈ Finset.univ.erase k, F j (u j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [rest, Function.update_self]
  ring

theorem prodTable_update_right (f : E → Bool → Bool → ℂ) (s u : E → Bool) (k : E) (w : Bool) :
    prodTable f s (Function.update u k w) * f k (s k) (u k) = prodTable f s u * f k (s k) w :=
  prod_update_mul (fun j b => f j (s j) b) u k w

theorem prodTable_update_left (f : E → Bool → Bool → ℂ) (s u : E → Bool) (k : E) (w : Bool) :
    prodTable f (Function.update s k w) u * f k (s k) (u k) = prodTable f s u * f k w (u k) :=
  prod_update_mul (fun j b => f j b (u j)) s k w

omit [DecidableEq E] in
theorem prodTable_ne_zero {f : E → Bool → Bool → ℂ} (hf : ∀ j a b, f j a b ≠ 0)
    (s u : E → Bool) : prodTable f s u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => hf j _ _

/-- The cross ratio `g(a, b) g(ā, b̄) / (g(ā, b) g(a, b̄))` of one axis. -/
def bitCross (g : Bool → Bool → ℂ) (a b : Bool) : ℂ :=
  g a b * g (!a) (!b) / (g (!a) b * g a (!b))

/-- Two rows whose words differ in the bit `k` alone: their ratio is the
ratio of the factors of that axis. -/
theorem prodTable_div_update_left {f : E → Bool → Bool → ℂ} (hf : ∀ j a b, f j a b ≠ 0)
    (s u : E → Bool) (k : E) :
    prodTable f s u / prodTable f (Function.update s k (!s k)) u =
      f k (s k) (u k) / f k (!s k) (u k) := by
  have h := prodTable_update_left f s u k (!s k)
  rw [div_eq_div_iff (prodTable_ne_zero hf _ _) (hf _ _ _)]
  linear_combination -h

/-- The cross ratio of a product table at two rows differing in the bit `k`
and two columns differing in the bit `k` alone. -/
theorem prodTable_cross_right {f : E → Bool → Bool → ℂ} (hf : ∀ j a b, f j a b ≠ 0)
    (s s' u : E → Bool) (k : E) (hk : s' k = !s k) :
    prodTable f s u * prodTable f s' (Function.update u k (!u k)) /
        (prodTable f s' u * prodTable f s (Function.update u k (!u k))) =
      bitCross (f k) (s k) (u k) := by
  have h1 := prodTable_update_right f s u k (!u k)
  have h2 := prodTable_update_right f s' u k (!u k)
  rw [hk] at h2
  unfold bitCross
  rw [div_eq_div_iff (mul_ne_zero (prodTable_ne_zero hf _ _) (prodTable_ne_zero hf _ _))
    (mul_ne_zero (hf _ _ _) (hf _ _ _))]
  linear_combination (prodTable f s u * f k (s k) (!u k)) * h2 -
    (prodTable f s' u * f k (!s k) (!u k)) * h1

/-- A factor of one axis depending only on whether the two bits agree. -/
def symBit (p q : ℂ) (a b : Bool) : ℂ := if a = b then p else q

theorem bitCross_symBit (p q : ℂ) (a b : Bool) :
    bitCross (symBit p q) a b = if a = b then p * p / (q * q) else q * q / (p * p) := by
  cases a <;> cases b <;> rfl

theorem isOfFinOrder_bitCross_symBit_iff {p q : ℂ} (a b : Bool) :
    IsOfFinOrder (bitCross (symBit p q) a b) ↔ IsOfFinOrder ((q / p) ^ 2) := by
  rw [bitCross_symBit]
  split_ifs
  · have e : p * p / (q * q) = ((q / p) ^ 2)⁻¹ := by rw [div_pow, inv_div]; ring
    rw [e]
    exact ⟨fun h => by simpa using tors_inv h, tors_inv⟩
  · have e : q * q / (p * p) = (q / p) ^ 2 := by ring
    rw [e]

omit [DecidableEq E] in
theorem wordFactor_eq_prodTable (κ : E → ℂ) (s u : E → Bool) :
    wordFactor κ s u = prodTable (fun j => symBit 1 (κ j)) s u := rfl

end ProductTables

section Axis

/-- The ratio `c(1)/c(0)` of the two factors of one axis in `U = (D D^* D)/D`
(Section 40). -/
def flipRatio (κ : ℂ) : ℂ := cubicFactor κ false true / cubicFactor κ false false

/-- Both factors of an axis have positive real part (Section 40). -/
theorem cubicFactor_ne_zero (κ : ℂ) (s u : Bool) : cubicFactor κ s u ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  unfold cubicFactor at hre
  split_ifs at hre
  · simp [Complex.normSq_apply, pow_two] at hre
    nlinarith [sq_nonneg κ.re, sq_nonneg κ.im]
  · have hb : -1 ≤ (conj κ / κ).re := by
      have h1 := Complex.abs_re_le_norm (conj κ / κ)
      rw [norm_div, Complex.norm_conj] at h1
      have h2 := div_self_le_one ‖κ‖
      have h3 := neg_abs_le (conj κ / κ).re
      linarith
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have two : (2 : ℂ).re = 2 := by norm_num
    rw [two] at hre
    have := Complex.normSq_nonneg κ
    linarith

/-- Section 40: at a parameter `κ ∉ {0, ±1, ±i}` no nonzero power of `κ`
and of `c(1)/c(0)` are both roots of unity. -/
theorem axis_visible {κ : ℂ} (h1 : κ ≠ 1) (hm1 : κ ≠ -1) (hi : κ ≠ Complex.I)
    (hmi : κ ≠ -Complex.I) {n : ℕ} (hn : n ≠ 0) :
    ¬ (IsOfFinOrder (κ ^ n) ∧ IsOfFinOrder (flipRatio κ ^ n)) := by
  rintro ⟨ha, hb⟩
  have ka := ha.of_pow hn
  have kb := hb.of_pow hn
  have hz : IsOfFinOrder (κ ^ 2) := ka.pow
  have z1 : κ ^ 2 ≠ 1 := by
    intro h
    have : (κ - 1) * (κ + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (sub_eq_zero.mp h')
    · exact hm1 (eq_neg_of_add_eq_zero_left h')
  have z2 : κ ^ 2 ≠ -1 := by
    intro h
    have : (κ - Complex.I) * (κ + Complex.I) = 0 := by
      linear_combination h - Complex.I_sq
    rcases mul_eq_zero.mp this with h' | h'
    · exact hi (sub_eq_zero.mp h')
    · exact hmi (eq_neg_of_add_eq_zero_left h')
  have hN : Complex.normSq κ = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_tors ka, one_pow]
  have hconj : conj κ = κ⁻¹ := eq_inv_of_mul_eq_one_right (mul_conj_tors ka)
  have read : flipRatio κ = (3 + (κ ^ 2)⁻¹) / (3 + κ ^ 2) := by
    change (2 + (Complex.normSq κ : ℂ) + conj κ / κ) /
      (1 + 2 * (Complex.normSq κ : ℂ) + κ ^ 2) = _
    rw [hN, hconj, Complex.ofReal_one]
    have e1 : (2 + 1 + κ⁻¹ / κ : ℂ) = 3 + (κ ^ 2)⁻¹ := by ring
    have e2 : (1 + 2 * 1 + κ ^ 2 : ℂ) = 3 + κ ^ 2 := by ring
    rw [e1, e2]
  rw [read] at kb
  exact not_isOfFinOrder_threeRatio hz z1 z2 kb

end Axis

section Tables

variable {l r : ℕ}

/-- The path of length three with conjugate middle edge, `D D^* D`. -/
def pathTable (A : Fin l → Fin r → ℂ) (x : Fin l) (y : Fin r) : ℂ :=
  ∑ y', ∑ x', A x y' * conj (A x' y') * A x' y

/-- The table `U = (D D^* D)/D` of Section 40, an entrywise quotient. -/
def pathRatio (A : Fin l → Fin r → ℂ) (x : Fin l) (y : Fin r) : ℂ :=
  pathTable A x y / A x y

/-- The criterion of Section 47, read from the table alone: for every
column, the ratios of the two rows in `D` and in `U = (D D^* D)/D` are roots of
unity. -/
def SameWordRows (A : Fin l → Fin r → ℂ) (x x' : Fin l) : Prop :=
  ∀ y, IsOfFinOrder (A x y / A x' y) ∧ IsOfFinOrder (pathRatio A x y / pathRatio A x' y)

/-- The proportional classes have one size on each shore. -/
def UniformClasses (A : Fin l → Fin r → ℂ) : Prop :=
  (∀ x x', rowClassSize A x = rowClassSize A x') ∧
    ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y'

theorem UniformClasses.transpose {A : Fin l → Fin r → ℂ} (h : UniformClasses A) :
    UniformClasses (transposeTable A) :=
  ⟨h.2, h.1⟩

end Tables

end SymPlGH.Paper.Choices

namespace SymPlGH.Structure.GridPresentation

open SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)

include G in
theorem table_ne_zero (x : Fin l) (y : Fin r) : A x y ≠ 0 := by
  rw [G.entry]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero G.scale_ne_zero
    ((G.leftPhase_torsion x).isUnit.ne_zero))
    ((G.rightPhase_torsion y).isUnit.ne_zero)) (G.core_ne_zero _ _))
    (wordFactor_ne_zero G.axis_ne_zero _ _)

/-- The ratio of two rows at one column: a root of unity times the ratio of
the word factors. -/
theorem row_div (x x' : Fin l) (y : Fin r) :
    A x y / A x' y =
      G.leftPhase x * G.core (G.leftCore x) (G.rightCore y) /
          (G.leftPhase x' * G.core (G.leftCore x') (G.rightCore y)) *
        (wordFactor G.axis (G.leftWord x) (G.rightWord y) /
          wordFactor G.axis (G.leftWord x') (G.rightWord y)) := by
  have s := G.scale_ne_zero
  have p := (G.rightPhase_torsion y).isUnit.ne_zero
  have q := (G.leftPhase_torsion x').isUnit.ne_zero
  have c := G.core_ne_zero (G.leftCore x') (G.rightCore y)
  have w := wordFactor_ne_zero G.axis_ne_zero (G.leftWord x') (G.rightWord y)
  rw [G.entry x y, G.entry x' y]
  field_simp

theorem row_div_torsion (x x' : Fin l) (y : Fin r) :
    IsOfFinOrder (G.leftPhase x * G.core (G.leftCore x) (G.rightCore y) /
      (G.leftPhase x' * G.core (G.leftCore x') (G.rightCore y))) :=
  tors_div ((G.leftPhase_torsion x).mul (G.core_torsion _ _))
    ((G.leftPhase_torsion x').mul (G.core_torsion _ _))

/-- At two columns of one core label the ratio of the row ratios is the cross
ratio of the word factors. -/
theorem row_div_div {x x' : Fin l} {y y' : Fin r} (hc : G.rightCore y = G.rightCore y') :
    A x y / A x' y / (A x y' / A x' y') =
      wordFactor G.axis (G.leftWord x) (G.rightWord y) *
          wordFactor G.axis (G.leftWord x') (G.rightWord y') /
        (wordFactor G.axis (G.leftWord x') (G.rightWord y) *
          wordFactor G.axis (G.leftWord x) (G.rightWord y')) := by
  have τ : G.leftPhase x * G.core (G.leftCore x) (G.rightCore y') /
      (G.leftPhase x' * G.core (G.leftCore x') (G.rightCore y')) ≠ 0 :=
    (G.row_div_torsion x x' y').isUnit.ne_zero
  rw [G.row_div x x' y, G.row_div x x' y', hc, mul_div_mul_left _ _ τ, div_div_div_eq]

/-- The normalizing scalar `m t_L t_R |λ|²` of Section 40. -/
def pathScalar (tL tR : ℕ) : ℂ :=
  (Fintype.card G.Core : ℂ) * tL * tR * Complex.normSq G.scale

/-- The product of the axis factors of `U`. -/
def pathWord : (G.Axis → Bool) → (G.Axis → Bool) → ℂ :=
  prodTable fun j => cubicFactor (G.axis j)

theorem pathWord_ne_zero (s u : G.Axis → Bool) : G.pathWord s u ≠ 0 :=
  prodTable_ne_zero (fun j => cubicFactor_ne_zero (G.axis j)) s u

/-- Section 40: `U(x, y) = m t_L t_R |λ|² ∏_j c_j(s_j, u_j)`. -/
theorem pathRatio_eq {tL tR : ℕ}
    (left_fibre : ∀ a s, (Finset.univ.filter fun x => G.leftCore x = a ∧ G.leftWord x = s).card = tL)
    (rightFibre : ∀ b u, (Finset.univ.filter fun y => G.rightCore y = b ∧
      G.rightWord y = u).card = tR)
    (x : Fin l) (y : Fin r) :
    pathRatio A x y = G.pathScalar tL tR * G.pathWord (G.leftWord x) (G.rightWord y) := by
  unfold pathRatio pathTable
  rw [cubic_entry G tL tR left_fibre rightFibre x y, mul_assoc, mul_comm, mul_div_assoc,
    div_self (G.table_ne_zero x y), mul_one]
  rfl

theorem pathScalar_ne_zero {tL tR : ℕ}
    (left_fibre : ∀ a s, (Finset.univ.filter fun x => G.leftCore x = a ∧ G.leftWord x = s).card = tL)
    (rightFibre : ∀ b u, (Finset.univ.filter fun y => G.rightCore y = b ∧
      G.rightWord y = u).card = tR)
    (x : Fin l) (y : Fin r) : G.pathScalar tL tR ≠ 0 := by
  have : Nonempty G.Core := ⟨G.leftCore x⟩
  have card : (Fintype.card G.Core : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL : (tL : ℂ) ≠ 0 := by
    rw [← left_fibre (G.leftCore x) (G.leftWord x)]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x, by simp⟩).ne'
  have hR : (tR : ℂ) ≠ 0 := by
    rw [← rightFibre (G.rightCore y) (G.rightWord y)]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y, by simp⟩).ne'
  have hs : (Complex.normSq G.scale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt Complex.normSq_eq_zero.mp G.scale_ne_zero)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero card hL) hR) hs

/-- The fibres of the labels of a presentation of a table with uniform
classes, with their common sizes. -/
theorem fibres_of_uniform (hU : UniformClasses A) (x : Fin l) (y : Fin r) :
    (∀ a s, (Finset.univ.filter fun x' => G.leftCore x' = a ∧ G.leftWord x' = s).card =
        rowClassSize A x) ∧
      ∀ b u, (Finset.univ.filter fun y' => G.rightCore y' = b ∧ G.rightWord y' = u).card =
        rowClassSize (transposeTable A) y :=
  ⟨leftFibre_card G hU.1 x, rightFibre_card G hU.2 y⟩

/-- The ratio of two rows of `U` at one column is the ratio of the axis
products. -/
theorem pathRatio_div (hU : UniformClasses A) (x x' : Fin l) (y : Fin r) :
    pathRatio A x y / pathRatio A x' y =
      G.pathWord (G.leftWord x) (G.rightWord y) / G.pathWord (G.leftWord x') (G.rightWord y) := by
  obtain ⟨lf, rf⟩ := G.fibres_of_uniform hU x y
  rw [G.pathRatio_eq lf rf x y, G.pathRatio_eq lf rf x' y,
    mul_div_mul_left _ _ (G.pathScalar_ne_zero lf rf x y)]

theorem pathRatio_div_div (hU : UniformClasses A) (x x' : Fin l) (y y' : Fin r) :
    pathRatio A x y / pathRatio A x' y / (pathRatio A x y' / pathRatio A x' y') =
      G.pathWord (G.leftWord x) (G.rightWord y) * G.pathWord (G.leftWord x') (G.rightWord y') /
        (G.pathWord (G.leftWord x') (G.rightWord y) * G.pathWord (G.leftWord x)
          (G.rightWord y')) := by
  rw [G.pathRatio_div hU, G.pathRatio_div hU, div_div_div_eq]

theorem symBit_one_ne_zero {κ : ℂ} (hκ : κ ≠ 0) (a b : Bool) : symBit 1 κ a b ≠ 0 := by
  unfold symBit
  split_ifs
  · exact one_ne_zero
  · exact hκ

theorem bitCross_cubicFactor (κ : ℂ) (a b : Bool) :
    bitCross (cubicFactor κ) a b =
      bitCross (symBit (cubicFactor κ false false) (cubicFactor κ false true)) a b := by
  cases a <;> cases b <;> rfl

/-- Rows differing in the bit `j`, compared at two columns of one core label
whose words differ in the bit `j` alone: the ratios of the row ratios are the
cross ratios of the axis `j` in `D` and in `U`. -/
theorem flip_column_eq (hU : UniformClasses A) {x x' : Fin l} {y y' : Fin r} {j : G.Axis}
    (hj : G.leftWord x' j = !G.leftWord x j) (hc : G.rightCore y = G.rightCore y')
    (hu : G.rightWord y' = Function.update (G.rightWord y) j (!G.rightWord y j)) :
    A x y / A x' y / (A x y' / A x' y') =
        bitCross (symBit 1 (G.axis j)) (G.leftWord x j) (G.rightWord y j) ∧
      pathRatio A x y / pathRatio A x' y / (pathRatio A x y' / pathRatio A x' y') =
        bitCross (cubicFactor (G.axis j)) (G.leftWord x j) (G.rightWord y j) := by
  constructor
  · rw [G.row_div_div hc, hu, wordFactor_eq_prodTable, wordFactor_eq_prodTable,
      wordFactor_eq_prodTable, wordFactor_eq_prodTable,
      prodTable_cross_right (fun j => symBit_one_ne_zero (G.axis_ne_zero j)) _ _ _ j hj]
  · rw [G.pathRatio_div_div hU, hu]
    exact prodTable_cross_right (fun j => cubicFactor_ne_zero (G.axis j)) _ _ _ j hj

/-- The cross ratio of an axis in `D` is a root of unity exactly when `κ_j²`
is, and in `U` exactly when `(c_j(1)/c_j(0))²` is. -/
theorem bitCross_torsion_iff (κ : ℂ) (a b : Bool) :
    (IsOfFinOrder (bitCross (symBit 1 κ) a b) ↔ IsOfFinOrder (κ ^ 2)) ∧
      (IsOfFinOrder (bitCross (cubicFactor κ) a b) ↔ IsOfFinOrder (flipRatio κ ^ 2)) := by
  constructor
  · rw [isOfFinOrder_bitCross_symBit_iff, div_one]
  · rw [bitCross_cubicFactor, isOfFinOrder_bitCross_symBit_iff]
    rfl

theorem flip_column_torsion (hU : UniformClasses A) {x x' : Fin l} {y y' : Fin r} {j : G.Axis}
    (hj : G.leftWord x' j = !G.leftWord x j) (hc : G.rightCore y = G.rightCore y')
    (hu : G.rightWord y' = Function.update (G.rightWord y) j (!G.rightWord y j)) :
    (IsOfFinOrder (A x y / A x' y / (A x y' / A x' y')) ↔ IsOfFinOrder (G.axis j ^ 2)) ∧
      (IsOfFinOrder (pathRatio A x y / pathRatio A x' y / (pathRatio A x y' / pathRatio A x' y'))
        ↔ IsOfFinOrder (flipRatio (G.axis j) ^ 2)) := by
  obtain ⟨e1, e2⟩ := G.flip_column_eq hU hj hc hu
  rw [e1, e2]
  exact bitCross_torsion_iff _ _ _

/-- **Rigidity of the word partition** (Section 47). In a reduced
presentation of a table with uniform classes, two rows carry the same word
exactly when, for every column, their ratios in `D` and in `U = (D D^* D)/D`
are roots of unity. -/
theorem sameWordRows_iff (red : G.Reduced) (hU : UniformClasses A) (x x' : Fin l) :
    SameWordRows A x x' ↔ G.leftWord x = G.leftWord x' := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hj' : G.leftWord x' j = !G.leftWord x j := by
      cases h1 : G.leftWord x j <;> cases h2 : G.leftWord x' j <;> simp_all
    obtain ⟨y, hb, hu⟩ := G.right_onto (G.leftCore x) (G.leftWord x')
    obtain ⟨y', hb', hu'⟩ := G.right_onto (G.leftCore x)
      (Function.update (G.leftWord x') j (!G.leftWord x' j))
    have hc : G.rightCore y = G.rightCore y' := hb.trans hb'.symm
    have hw : G.rightWord y' = Function.update (G.rightWord y) j (!G.rightWord y j) := by
      rw [hu, hu']
    obtain ⟨eD, eU⟩ := G.flip_column_torsion hU hj' hc hw
    have tD := eD.mp (tors_div (h y).1 (h y').1)
    have tU := eU.mp (tors_div (h y).2 (h y').2)
    exact axis_visible (G.axis_ne_one j) (G.axis_ne_neg_one j) (red j).1 (red j).2
      two_ne_zero ⟨tD, tU⟩
  · intro hw y
    constructor
    · rw [G.row_div, hw, div_self (wordFactor_ne_zero G.axis_ne_zero _ _), mul_one]
      exact G.row_div_torsion x x' y
    · rw [G.pathRatio_div hU, hw, div_self (G.pathWord_ne_zero _ _)]
      exact IsOfFinOrder.one

/-- The column form: two columns carry the same word exactly when the
criterion holds for them in the transposed table. -/
theorem sameWordCols_iff (red : G.Reduced) (hU : UniformClasses A) (y y' : Fin r) :
    SameWordRows (transposeTable A) y y' ↔ G.rightWord y = G.rightWord y' :=
  G.transpose.sameWordRows_iff red hU.transpose y y'

/-- Rows of distinct core labels are not proportional. -/
theorem core_eq_of_proportional {a a' : G.Core} {d : ℂ} (h : ∀ b, G.core a b = d * G.core a' b) :
    a = a' := by
  by_contra ha
  have off := congrFun (congrFun G.hadamard a) a'
  have diag := congrFun (congrFun G.hadamard a') a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, ha, ↓reduceIte, mul_zero, mul_one] at off diag
  simp only [h, mul_assoc, ← Finset.mul_sum, diag] at off
  have : Nonempty G.Core := ⟨a⟩
  have card : (Fintype.card G.Core : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : d ≠ 0 := by
    rintro rfl
    exact G.core_ne_zero a a' (by rw [h a', zero_mul])
  exact mul_ne_zero hd card off

end SymPlGH.Structure.GridPresentation

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ}

/-- Rows proportional on the columns of the word class of `y₀`, the word
classes of columns being read by the criterion `SameWordRows` of the
transposed table. -/
def SameCoreRows (A : Fin l → Fin r → ℂ) (y₀ : Fin r) (x x' : Fin l) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ y, SameWordRows (transposeTable A) y y₀ → A x y = c * A x' y

end SymPlGH.Paper.Choices

namespace SymPlGH.Structure.GridPresentation

open SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)

/-- **Rigidity of the core partition** (Section 47 and Section 40). In a
reduced presentation of a table with uniform classes, two rows carry the same
core label exactly when they are proportional on the columns of one word
class. -/
theorem sameCoreRows_iff (red : G.Reduced) (hU : UniformClasses A) (y₀ : Fin r) (x x' : Fin l) :
    SameCoreRows A y₀ x x' ↔ G.leftCore x = G.leftCore x' := by
  have θ := fun z => (G.leftPhase_torsion z).isUnit.ne_zero
  have θ' := fun z => (G.rightPhase_torsion z).isUnit.ne_zero
  have W := wordFactor_ne_zero G.axis_ne_zero
  constructor
  · rintro ⟨c, hc, h⟩
    set u₀ := G.rightWord y₀
    apply G.core_eq_of_proportional (d := c * G.leftPhase x' * wordFactor G.axis
      (G.leftWord x') u₀ /
      (G.leftPhase x * wordFactor G.axis (G.leftWord x) u₀))
    intro b
    obtain ⟨y, hb, hu⟩ := G.right_onto b u₀
    have e := h y ((G.sameWordCols_iff red hU y y₀).mpr hu)
    rw [G.entry, G.entry, hb, hu] at e
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (θ x) (W _ _))]
    apply mul_left_cancel₀ (mul_ne_zero G.scale_ne_zero (θ' y))
    linear_combination e
  · intro ha
    refine ⟨G.leftPhase x * wordFactor G.axis (G.leftWord x) (G.rightWord y₀) /
      (G.leftPhase x' * wordFactor G.axis (G.leftWord x') (G.rightWord y₀)),
      div_ne_zero (mul_ne_zero (θ x) (W _ _)) (mul_ne_zero (θ x') (W _ _)), fun y hy => ?_⟩
    have hu := (G.sameWordCols_iff red hU y y₀).mp hy
    have := W (G.leftWord x') (G.rightWord y₀)
    have := θ x'
    rw [G.entry, G.entry, hu, ha]
    field_simp

end SymPlGH.Structure.GridPresentation

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators ComplexConjugate Matrix

section Comparison

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- Two surjections inducing the same partition identify their codomains. -/
def equivOfSamePartition {X α β : Type} (f : X → α) (g : X → β)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') : α ≃ β where
  toFun a := g (Function.surjInv hf a)
  invFun b := f (Function.surjInv hg b)
  left_inv a := ((h _ _).mpr (Function.surjInv_eq hg _)).trans (Function.surjInv_eq hf a)
  right_inv b := ((h _ _).mp (Function.surjInv_eq hf _)).trans (Function.surjInv_eq hg b)

theorem equivOfSamePartition_apply {X α β : Type} (f : X → α) (g : X → β)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') (x : X) :
    equivOfSamePartition f g hf hg h (f x) = g x :=
  (h _ _).mp (Function.surjInv_eq hf (f x))

/-- Two surjections inducing the same partition have codomains of one size. -/
theorem card_eq_of_same_partition {X α β : Type} [Fintype α] [Fintype β] (f : X → α) (g : X → β)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') : Fintype.card α = Fintype.card β :=
  Fintype.card_congr (equivOfSamePartition f g hf hg h)

/-- The words of a presentation with a row label all occur on the rows. -/
theorem _root_.SymPlGH.Structure.GridPresentation.leftWord_surjective
    (G : GridPresentation A) (x₀ : Fin l) :
    Function.Surjective G.leftWord :=
  fun s => let ⟨x, _, hx⟩ := G.left_onto (G.leftCore x₀) s; ⟨x, hx⟩

/-- The words of a presentation with a row label all occur on the columns. -/
theorem _root_.SymPlGH.Structure.GridPresentation.rightWord_surjective
    (G : GridPresentation A) (x₀ : Fin l) :
    Function.Surjective G.rightWord :=
  fun u => let ⟨y, _, hy⟩ := G.right_onto (G.leftCore x₀) u; ⟨y, hy⟩

/-- **Section 47.** Two reduced presentations of a table with uniform
classes have the same word partition on the rows. -/
theorem leftWord_eq_iff (G G' : GridPresentation A) (red : G.Reduced) (red' : G'.Reduced)
    (hU : UniformClasses A) (x x' : Fin l) :
    G.leftWord x = G.leftWord x' ↔ G'.leftWord x = G'.leftWord x' :=
  (G.sameWordRows_iff red hU x x').symm.trans (G'.sameWordRows_iff red' hU x x')

/-- The same on the columns. -/
theorem rightWord_eq_iff (G G' : GridPresentation A) (red : G.Reduced) (red' : G'.Reduced)
    (hU : UniformClasses A) (y y' : Fin r) :
    G.rightWord y = G.rightWord y' ↔ G'.rightWord y = G'.rightWord y' :=
  (G.sameWordCols_iff red hU y y').symm.trans (G'.sameWordCols_iff red' hU y y')

/-- **Section 47.** Two reduced presentations of a table with uniform
classes have the same core partition on the rows. -/
theorem leftCore_eq_iff (G G' : GridPresentation A) (red : G.Reduced) (red' : G'.Reduced)
    (hU : UniformClasses A) (x x' : Fin l) :
    G.leftCore x = G.leftCore x' ↔ G'.leftCore x = G'.leftCore x' := by
  obtain ⟨y₀, -, -⟩ := G.right_onto (G.leftCore x) (fun _ => false)
  exact (G.sameCoreRows_iff red hU y₀ x x').symm.trans (G'.sameCoreRows_iff red' hU y₀ x x')

/-- The same on the columns. -/
theorem rightCore_eq_iff (G G' : GridPresentation A) (red : G.Reduced) (red' : G'.Reduced)
    (hU : UniformClasses A) (y y' : Fin r) :
    G.rightCore y = G.rightCore y' ↔ G'.rightCore y = G'.rightCore y' :=
  leftCore_eq_iff G.transpose G'.transpose red red' hU.transpose y y'

/-- **Section 47.** Two reduced presentations of a nonempty table with
uniform classes have equally many core labels and equally many axes: the core
order and the reduced dimension are fixed. -/
theorem card_core_eq_and_card_axis_eq (G G' : GridPresentation A) (red : G.Reduced)
    (red' : G'.Reduced) (hU : UniformClasses A) (x₀ : Fin l) :
    Fintype.card G.Core = Fintype.card G'.Core ∧ Fintype.card G.Axis = Fintype.card G'.Axis := by
  constructor
  · exact card_eq_of_same_partition G.leftCore G'.leftCore
      (fun a => let ⟨x, hx, _⟩ := G.left_onto a (fun _ => false); ⟨x, hx⟩)
      (fun a => let ⟨x, hx, _⟩ := G'.left_onto a (fun _ => false); ⟨x, hx⟩)
      (leftCore_eq_iff G G' red red' hU)
  · have h := card_eq_of_same_partition G.leftWord G'.leftWord
      (G.leftWord_surjective x₀) (G'.leftWord_surjective x₀)
      (leftWord_eq_iff G G' red red' hU)
    simp only [Fintype.card_fun, Fintype.card_bool] at h
    exact Nat.pow_right_injective (le_refl 2) h

/-- The word partitions on the rows agree. -/
theorem leftWord_iff (G G' : GridPresentation A) (hG : G.Reduced) (hG' : G'.Reduced)
    (rows : ∀ x x', rowClassSize A x = rowClassSize A x')
    (cols : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (x x' : Fin l) : G.leftWord x = G.leftWord x' ↔ G'.leftWord x = G'.leftWord x' :=
  leftWord_eq_iff G G' hG hG' ⟨rows, cols⟩ x x'

/-- The word partitions on the columns agree. -/
theorem rightWord_iff (G G' : GridPresentation A) (hG : G.Reduced) (hG' : G'.Reduced)
    (rows : ∀ x x', rowClassSize A x = rowClassSize A x')
    (cols : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (y y' : Fin r) : G.rightWord y = G.rightWord y' ↔ G'.rightWord y = G'.rightWord y' :=
  rightWord_eq_iff G G' hG hG' ⟨rows, cols⟩ y y'

/-- The core partitions on the rows agree. -/
theorem leftCore_iff (G G' : GridPresentation A) (hG : G.Reduced) (hG' : G'.Reduced)
    (rows : ∀ x x', rowClassSize A x = rowClassSize A x')
    (cols : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (x x' : Fin l) : G.leftCore x = G.leftCore x' ↔ G'.leftCore x = G'.leftCore x' :=
  leftCore_eq_iff G G' hG hG' ⟨rows, cols⟩ x x'

/-- The core partitions on the columns agree. -/
theorem rightCore_iff (G G' : GridPresentation A) (hG : G.Reduced) (hG' : G'.Reduced)
    (rows : ∀ x x', rowClassSize A x = rowClassSize A x')
    (cols : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (y y' : Fin r) : G.rightCore y = G.rightCore y' ↔ G'.rightCore y = G'.rightCore y' :=
  rightCore_eq_iff G G' hG hG' ⟨rows, cols⟩ y y'

/-- The core order is fixed. -/
theorem card_core_eq (G G' : GridPresentation A) (hG : G.Reduced) (hG' : G'.Reduced)
    (rows : ∀ x x', rowClassSize A x = rowClassSize A x')
    (cols : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y') :
    Fintype.card G.Core = Fintype.card G'.Core :=
  card_eq_of_same_partition G.leftCore G'.leftCore
    (fun a => let ⟨x, hx, _⟩ := G.left_onto a (fun _ => false); ⟨x, hx⟩)
    (fun a => let ⟨x, hx, _⟩ := G'.left_onto a (fun _ => false); ⟨x, hx⟩)
    (leftCore_eq_iff G G' hG hG' ⟨rows, cols⟩)

/-- The reduced dimension is fixed, for a table with a row. -/
theorem card_axis_eq (G G' : GridPresentation A) (hG : G.Reduced) (hG' : G'.Reduced)
    (rows : ∀ x x', rowClassSize A x = rowClassSize A x')
    (cols : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (x₀ : Fin l) : Fintype.card G.Axis = Fintype.card G'.Axis :=
  (card_core_eq_and_card_axis_eq G G' hG hG' ⟨rows, cols⟩ x₀).2

end Comparison

end SymPlGH.Paper.Choices

end
