module

public import SymPlGH.Paper.Section14LeafF8Carrier
public import SymPlGH.Even.Direct.Typed.TypedCodeProbes

/-!
# The passages of the square classes through the colour wires, for `F₈`

Section 14 (the paragraph on `F₈` in the subsection on the label wires, and "A leaf with two lists"): for the Fourier
matrix `F₈` the wire `D` of the square classes passes the left colour wire by `c_u`,

  `c_u(χ_m ⊗ e_x) = e_{x - 2mu} ⊗ χ_m`,

and the right colour wire by the exchange, `G_{wy} = [w = y] · 1`. This file proves both for the formal passages
of the class code through the two strands, at every choice of the route data:

* `codeStrandR_classCode_F8`: the passage `g⁻¹` of the class code through the right strand is the exchange: every
  label passes every right colour unchanged;
* `codeStrandL_classCode_F8`: the passage of the class code through the left strand at the source `t` (the copy
  `D_{c_t}`): the label `J` goes to `J'` past the colour `x`, coming out at the colour `f`, with the coefficient
  `¼ [x ≡ f (mod 2)] ζ^{t (J' - J)(x - f)}`; equivalently (`codeStrandL_classCode_block`) its block is
  `c_{J'J} = ¼ ∑_d i^{t d (J' - J)} R_d`, with `R_d` the translation of the left colours by `2d`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Record.Direct
open scoped Matrix Kronecker

/-! ## Facts on `ζ` -/

theorem zeta8_sq : zeta8 ^ 2 = Complex.I := by
  calc zeta8 ^ 2 = Complex.exp (Real.pi / 2 * Complex.I) := by
        rw [zeta8, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ = Complex.I := Complex.exp_pi_div_two_mul_I

theorem e_two_mul (n : ℕ) : e (2 * n) = Complex.I ^ n := by
  rw [show (2 * n : ZMod 8) = ((2 * n : ℕ) : ZMod 8) by push_cast; ring, e_natCast, pow_mul, zeta8_sq]

theorem e_four : e 4 = -1 := by
  have := e_two_mul 2
  rw [show (2 * (2 : ℕ) : ZMod 8) = 4 by norm_num] at this
  rw [this, Complex.I_sq]

theorem e_four_mul (n : ZMod 8) : e (4 * n) = if n.val % 2 = 0 then 1 else -1 := by
  have h : ∀ m : ℕ, e (4 * (m : ZMod 8)) = (-1) ^ m := by
    intro m
    induction m with
    | zero => simp [e_zero]
    | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, e_add, ih, e_four, pow_succ]
  rw [← ZMod.natCast_zmod_val n, h, ZMod.val_natCast, Nat.mod_eq_of_lt n.val_lt]
  rcases Nat.even_or_odd n.val with he | ho
  · rw [he.neg_one_pow, if_pos (Nat.even_iff.mp he)]
  · rw [ho.neg_one_pow, if_neg (by have := Nat.odd_iff.mp ho; omega)]

/-- The sum over the two colours of a square class. -/
theorem sum_class (m : ZMod 4) (g : Fin 8 → ℂ) :
    ∑ a : Fin 8, (if (a.val : ZMod 4) = m then g a else 0) =
      g ⟨m.val, by have := m.val_lt; omega⟩ + g ⟨m.val + 4, by have := m.val_lt; omega⟩ := by
  fin_cases m <;> simp (config := {decide := true}) [Fin.sum_univ_eight] <;> rfl

/-- The entries of a restricted passage. -/
theorem restrictProbePassage_apply' {X Y Q : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (V : Matrix X Y ℂ) (R : Matrix (X × Q) (Q × X) ℂ) (y y' : Y) (o i : Q) :
    restrictProbePassage V R (y, o) (i, y') = ∑ b, ∑ a, star (V a y) * R (a, o) (i, b) * V b y' := by
  simp only [restrictProbePassage, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock,
    Finset.sum_mul]

theorem parity_mul_odd (t d : ZMod 8) (ht : t.val % 2 = 1) : (t * d).val % 2 = d.val % 2 := by
  revert t d; decide

theorem parity_neg (d : ZMod 8) : (-d).val % 2 = d.val % 2 := by
  revert d; decide

/-- The two colours of each of two classes: `∑_{α, β} e(4 t (α - β) d) = 4 [d even]` for odd `t`. -/
theorem pair_sum (t d : ZMod 8) (ht : t.val % 2 = 1) :
    2 + e (4 * (t * d)) + e (4 * -(t * d)) = if d.val % 2 = 0 then 4 else 0 := by
  rw [e_four_mul, e_four_mul, parity_neg, parity_mul_odd t d ht]
  split_ifs <;> norm_num

/-- The checkerboard crossing of the adjoint of `(ζ^{t i j})`: `⅛ ζ^{t (a - b)(x - f)}`. -/
theorem crossing_apply (t : ZMod 8) (H : Matrix (Fin 8) (Fin 8) ℂ) (hH : ∀ i j, H i j = e (t * i.val * j.val))
    (a x f b : Fin 8) :
    checkerboardSourceCrossing Hᴴ (a, x) (f, b) =
      (1 / 8 : ℂ) * e (t * ((a.val : ZMod 8) - b.val) * ((x.val : ZMod 8) - f.val)) := by
  simp only [checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply,
    Matrix.conjTranspose_apply, hH, star_e, star_mul', star_star, Fintype.card_fin]
  rw [show ((8 : ℕ) : ℂ)⁻¹ = 1 / 8 by norm_num]
  simp only [mul_assoc, ← e_add]
  congr 2
  ring

/-- The sum over two square classes. -/
theorem sum_class₂ (m m' : ZMod 4) (g : Fin 8 → Fin 8 → ℂ) :
    ∑ b : Fin 8, ∑ a : Fin 8, (if (b.val : ZMod 4) = m' then (if (a.val : ZMod 4) = m then g a b else 0) else 0) =
      g ⟨m.val, by have := m.val_lt; omega⟩ ⟨m'.val, by have := m'.val_lt; omega⟩ +
      g ⟨m.val + 4, by have := m.val_lt; omega⟩ ⟨m'.val, by have := m'.val_lt; omega⟩ +
      (g ⟨m.val, by have := m.val_lt; omega⟩ ⟨m'.val + 4, by have := m'.val_lt; omega⟩ +
      g ⟨m.val + 4, by have := m.val_lt; omega⟩ ⟨m'.val + 4, by have := m'.val_lt; omega⟩) := by
  have h : ∀ b : Fin 8, (∑ a : Fin 8, (if (b.val : ZMod 4) = m' then (if (a.val : ZMod 4) = m then g a b else 0)
      else 0)) = if (b.val : ZMod 4) = m' then ∑ a : Fin 8, (if (a.val : ZMod 4) = m then g a b else 0) else 0 :=
    fun b => by split_ifs <;> simp
  simp only [h]
  rw [sum_class m' (fun b => ∑ a : Fin 8, (if (a.val : ZMod 4) = m then g a b else 0)), sum_class, sum_class]

theorem parity_sub (x f : Fin 8) : (((x.val : ZMod 8) - f.val).val % 2 = 0) ↔ ((x.val + f.val) % 2 = 0) := by
  revert x f; decide

theorem four_terms (e₀ A B : ℂ) :
    star ((↑√2 : ℂ)⁻¹) * (1 / 8 * e₀) * (↑√2)⁻¹ + star ((↑√2 : ℂ)⁻¹) * (1 / 8 * (e₀ * A)) * (↑√2)⁻¹ +
      (star ((↑√2 : ℂ)⁻¹) * (1 / 8 * (e₀ * B)) * (↑√2)⁻¹ + star ((↑√2 : ℂ)⁻¹) * (1 / 8 * e₀) * (↑√2)⁻¹) =
      (1 / 16) * e₀ * (2 + A + B) := by
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have h := sqrt_two_sq
  have hne := sqrt_two_ne
  have hinv : ((↑√2 : ℂ)⁻¹) * ((↑√2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, h]; norm_num
  linear_combination (1 / 8 * e₀ + 1 / 8 * (e₀ * A) + 1 / 8 * (e₀ * B) + 1 / 8 * e₀) * hinv

/-! ## Powers of `i` read in `ℤ/4` -/

/-- `i^n` for `n ∈ ℤ/4`. -/
def ii (n : ZMod 4) : ℂ := Complex.I ^ n.val

theorem I_pow_mod (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem ii_add (a b : ZMod 4) : ii (a + b) = ii a * ii b := by
  rw [ii, ii, ii, ← pow_add, I_pow_mod (a.val + b.val), ZMod.val_add]

theorem ii_zero : ii 0 = 1 := by simp [ii]

/-- **The character sums of `ℤ/4`**: `∑_d i^{n d} = 4 [n = 0]`. -/
theorem ii_eq_one_iff (n : ZMod 4) : ii n = 1 ↔ n = 0 := by
  fin_cases n <;> norm_num [ii, ZMod.val, pow_succ, Complex.ext_iff] <;> exact fun h => absurd (congrArg Fin.val h) (by norm_num)

theorem sum_ii (n : ZMod 4) : ∑ d : ZMod 4, ii (n * d) = if n = 0 then 4 else 0 := by
  split_ifs with hn
  · subst hn; simp [ii_zero]
  · have hw : ii n ≠ 1 := fun h => hn ((ii_eq_one_iff n).mp h)
    have hpow : ∀ x : ZMod 4, ii (n * x) = ii n ^ x.val := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      induction x.val with
      | zero => simp [ii_zero]
      | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, ii_add, ih, pow_succ]
    have h4 : ii n ^ 4 = 1 := by
      rw [ii, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
    simp_rw [hpow]
    rw [show ∑ x : ZMod 4, ii n ^ x.val = ∑ k ∈ Finset.range 4, ii n ^ k from
      Fin.sum_univ_eq_sum_range (fun k => ii n ^ k) 4]
    have := geom_sum_mul (ii n) 4
    rw [h4, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hw)

/-- The reduction `ℤ/8 → ℤ/4`. -/
abbrev red : ZMod 8 →+* ZMod 4 := ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)

theorem red_val (m : ZMod 8) : (red m).val = m.val % 4 := by
  revert m; decide

/-- `ζ^{2m} = i^m`. -/
theorem e_two_mul_eq_ii (m : ZMod 8) : e (2 * m) = ii (red m) := by
  rw [← ZMod.natCast_zmod_val m, e_two_mul, ZMod.natCast_zmod_val, ii, red_val, ← I_pow_mod]

/-- Half of an even difference of colours, in `ℤ/4`. -/
def half (x f : Fin 8) : ZMod 4 := ((((x.val : ZMod 8) - f.val).val / 2 : ℕ) : ZMod 4)

theorem shift_iff (x f : Fin 8) (d : ZMod 4) :
    (x.val : ZMod 8) = f.val + 2 * (d.val : ZMod 8) ↔ ((x.val + f.val) % 2 = 0 ∧ d = half x f) := by
  revert x f d; decide

theorem sub_eq_two_half (x f : Fin 8) (h : (x.val + f.val) % 2 = 0) :
    (x.val : ZMod 8) - f.val = 2 * ((half x f).val : ZMod 8) := by
  revert x f; decide

theorem red_half (x f : Fin 8) : red ((half x f).val : ZMod 8) = half x f := by
  revert x f; decide

theorem sum_shift (x f : Fin 8) (g : ZMod 4 → ℂ) :
    ∑ d : ZMod 4, (if (x.val : ZMod 8) = f.val + 2 * (d.val : ZMod 8) then g d else 0) =
      if (x.val + f.val) % 2 = 0 then g (half x f) else 0 := by
  simp only [shift_iff]
  by_cases h : (x.val + f.val) % 2 = 0
  · simp [h]
  · simp [h]

theorem odd_mul_eq_zero (τ n : ZMod 4) (h : τ.val % 2 = 1) : τ * n = 0 ↔ n = 0 := by
  revert τ n; decide

/-- The colour `u` translated by `2d`. -/
def sh (u : Fin 8) (d : ZMod 4) : Fin 8 := ⟨(u.val + 2 * d.val) % 8, Nat.mod_lt _ (by norm_num)⟩

theorem shift_iff_sh (x f : Fin 8) (d : ZMod 4) : (x.val : ZMod 8) = f.val + 2 * (d.val : ZMod 8) ↔ x = sh f d := by
  revert x f d; decide

theorem sh_iff_sh_neg (w b : Fin 8) (d : ZMod 4) : w = sh b d ↔ b = sh w (-d) := by
  revert w b d; decide

theorem sum_sh_left (u : Fin 8) (g : ZMod 4 → ℂ) (H : Fin 8 → ℂ) :
    ∑ a : Fin 8, (∑ d : ZMod 4, if a = sh u d then g d else 0) * H a = ∑ d : ZMod 4, g d * H (sh u d) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_ite_eq']
  simp

theorem sum_sh_right (w : Fin 8) (g : ZMod 4 → ℂ) (H : Fin 8 → ℂ) :
    ∑ b : Fin 8, (∑ d : ZMod 4, if w = sh b d then g d else 0) * H b = ∑ d : ZMod 4, g d * H (sh w (-d)) := by
  simp only [sh_iff_sh_neg w]
  exact sum_sh_left_neg w g H
where
  sum_sh_left_neg (w : Fin 8) (g : ZMod 4 → ℂ) (H : Fin 8 → ℂ) :
      ∑ b : Fin 8, (∑ d : ZMod 4, if b = sh w (-d) then g d else 0) * H b = ∑ d : ZMod 4, g d * H (sh w (-d)) := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite_eq']
    simp

/-! ## The matrix `T` of the weight and its two pieces -/

/-- `u = 3w` in `ℤ/8`. -/
def c0 (u w : Fin 8) : Prop := (u.val : ZMod 8) = 3 * w.val

/-- `u = 3w + 4` in `ℤ/8`. -/
def c4 (u w : Fin 8) : Prop := (u.val : ZMod 8) = 3 * w.val + 4

instance (u w : Fin 8) : Decidable (c0 u w) := by unfold c0; infer_instance
instance (u w : Fin 8) : Decidable (c4 u w) := by unfold c4; infer_instance

/-- **The matrix `T`**: the permutation matrix of `x ↦ 3x` on the left colours (the matrix `V_y` of the weight `1`
at the half-degree one, from Step 5 with `a = 3`, `b = 1`). -/
def matT : Matrix (Fin 8) (Fin 8) ℂ := fun u w => if c0 u w then 1 else 0

/-- The piece of `T` on which the induced passage keeps every label: `T (1 + X⁴)/2`. -/
def matTkeep : Matrix (Fin 8) (Fin 8) ℂ := fun u w => ((if c0 u w then 1 else 0) + (if c4 u w then 1 else 0)) / 2

/-- The piece of `T` on which the induced passage displaces every label by `2`: `T (1 - X⁴)/2`. -/
def matTshift : Matrix (Fin 8) (Fin 8) ℂ := fun u w => ((if c0 u w then 1 else 0) - (if c4 u w then 1 else 0)) / 2

theorem matT_eq : matT = matTkeep + matTshift := by
  funext u w
  simp only [matT, matTkeep, matTshift, Matrix.add_apply]
  ring

theorem sh_even (u w : Fin 8) (d : ZMod 4) (hd : d.val % 2 = 0) :
    (c0 (sh u d) (sh w d) ↔ c0 u w) ∧ (c4 (sh u d) (sh w d) ↔ c4 u w) := by
  revert u w d; unfold c0 c4; decide

theorem sh_odd (u w : Fin 8) (d : ZMod 4) (hd : d.val % 2 = 1) :
    (c0 (sh u d) (sh w d) ↔ c4 u w) ∧ (c4 (sh u d) (sh w d) ↔ c0 u w) := by
  revert u w d; unfold c0 c4; decide

theorem ii_two_mul (d : ZMod 4) : ii (2 * d) = if d.val % 2 = 0 then 1 else -1 := by
  fin_cases d <;> norm_num [ii, ZMod.val, pow_succ, Complex.I_sq] <;> rfl

theorem matTkeep_sh (u w : Fin 8) (d : ZMod 4) : matTkeep (sh u d) (sh w d) = matTkeep u w := by
  rcases Nat.mod_two_eq_zero_or_one d.val with h | h
  · obtain ⟨h0, h4⟩ := sh_even u w d h
    simp only [matTkeep, h0, h4]
  · obtain ⟨h0, h4⟩ := sh_odd u w d h
    simp only [matTkeep, h0, h4]
    ring

theorem matTshift_sh (u w : Fin 8) (d : ZMod 4) : matTshift (sh u d) (sh w d) = ii (2 * d) * matTshift u w := by
  rw [ii_two_mul]
  rcases Nat.mod_two_eq_zero_or_one d.val with h | h
  · obtain ⟨h0, h4⟩ := sh_even u w d h
    simp only [matTshift, h0, h4, h, ite_true, one_mul]
  · obtain ⟨h0, h4⟩ := sh_odd u w d h
    simp only [matTshift, h0, h4, h, show ¬ (1 = 0) from one_ne_zero, ite_false]
    ring

theorem odd_mul_add_two (τ n : ZMod 4) (h : τ.val % 2 = 1) : τ * n + 2 = 0 ↔ n = 2 := by
  revert τ n; decide

section Strands

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

include fourier in
/-- **The square classes pass the right colour wire by the exchange** (`G_{wy} = [w = y] · 1`): the passage `g⁻¹`
of the class code through the right strand carries every label past every right colour unchanged, at every
choice of the class chart and of the base path of the carriers. -/
theorem codeStrandR_classCode_F8 (t : NativeSourceUnit period phasePeriod) (u u₂ : Fin 8) (c c' : Fine) :
    codeStrandR D DL DR C t .classCode (u, c) (c', u₂) = if c = c' ∧ u = u₂ then 1 else 0 := by
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  simp only [codeStrandR, Matrix.conjTranspose_apply]
  rw [reverseEndFine_apply read conj DR.control.compatible fourier C.fine _ _
    (odd_of_coprime h8' C.baseStart.property) (odd_of_coprime h8' C.baseFinish.property)]
  by_cases h1 : c = c' <;> by_cases h2 : u = u₂ <;> simp [h1, h2, eq_comm]

include fourier in
/-- **The square classes pass the left colour wire by `c_t`**: the passage of the class code through the left strand
at the source `t` (the copy `D_{c_t}`) takes the label `J` past the colour `x` to the label `J'` at the colour `f`
with the coefficient `¼ [x ≡ f (mod 2)] ζ^{t (J' - J)(x - f)}`, the classes read as `0, …, 3`. At every choice of
the class chart. -/
theorem codeStrandL_classCode_F8 (t : NativeSourceUnit period phasePeriod) (f x : Fin 8) (J J' : Fine) :
    codeStrandL D DL DR C t .classCode (f, J') (J, x) =
      if (x.val + f.val) % 2 = 0 then
        (1 / 4 : ℂ) * e (t.val.val * (((classNum conj J').val : ZMod 8) - (classNum conj J).val) *
          ((x.val : ZMod 8) - f.val))
      else 0 := by
  have compatible := DR.control.compatible
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have ht : ((t.val.val : ℕ) : ZMod 8).val % 2 = 1 := natCast_val_mod_two (odd_of_coprime h8' t.property)
  have hw := chart_width_eq_two read conj compatible fourier C.fine
  have hV : (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
      C.fine).neutralChart = phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) := by
    show phasedClassChart (fieldReaderClass rows) C.fine.width (fun _ => (1 : ℂ)) = _
    rw [hw]
  have hH : ∀ i j : Fin 8, (C.source DL.control t).matrix i j = e ((t.val.val : ZMod 8) * i.val * j.val) := by
    intro i j
    show read (D.presentation.block i j ^ t.val.val) = _
    rw [map_pow, fourier, e_pow]
    congr 1; ring
  simp only [codeStrandL, Matrix.conjTranspose_apply]
  rw [hV, restrictProbePassage_apply']
  simp only [neutralWeight, crossing_apply _ _ hH]
  simp only [fieldReaderClass_eq_iff_classNum read conj compatible fourier]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_class₂]
  simp only [Fin.val_mk]
  set k := (classNum conj J) with hk
  set k' := (classNum conj J') with hk'
  set τ : ZMod 8 := ((t.val.val : ℕ) : ZMod 8) with hτ
  set d : ZMod 8 := (x.val : ZMod 8) - f.val with hd
  set e₀ := e (τ * ((k.val : ZMod 8) - k'.val) * d) with he₀
  have e1 : e (τ * (((k.val : ℕ) : ZMod 8) - ((k'.val : ℕ) : ZMod 8)) * d) = e₀ := rfl
  have e2 : e (τ * (((k.val + 4 : ℕ) : ZMod 8) - ((k'.val : ℕ) : ZMod 8)) * d) = e₀ * e (4 * (τ * d)) := by
    rw [he₀, ← e_add]; congr 1; push_cast; ring
  have e3 : e (τ * (((k.val : ℕ) : ZMod 8) - ((k'.val + 4 : ℕ) : ZMod 8)) * d) = e₀ * e (4 * -(τ * d)) := by
    rw [he₀, ← e_add]; congr 1; push_cast; ring
  have e4 : e (τ * (((k.val + 4 : ℕ) : ZMod 8) - ((k'.val + 4 : ℕ) : ZMod 8)) * d) = e₀ := by
    rw [he₀]; congr 1; push_cast; ring
  rw [e2, e3, e4]
  have hsum := four_terms e₀ (e (4 * (τ * d))) (e (4 * -(τ * d)))
  rw [hsum, pair_sum τ d ht]
  by_cases hp : (x.val + f.val) % 2 = 0
  · rw [if_pos ((parity_sub x f).mpr hp), if_pos hp, show (1 / 16 : ℂ) * e₀ * 4 = (1 / 4) * e₀ by ring, star_mul',
      he₀, star_e]
    congr 1
    · simp [Complex.star_def]
    · congr 1; ring
  · rw [if_neg (mt (parity_sub x f).mp hp), if_neg hp]
    simp

include fourier in
/-- **The passage `c_t` as a sum of translations**: `c_{J'J}(f, x) = ¼ ∑_d i^{t d (J' - J)} [x = f + 2d]`, the
block of the passage of the class code through the left strand at the source `t` being `¼ ∑_d i^{t d (J' - J)} R_d`
with `R_d` the translation by `2d`. -/
theorem codeStrandL_classCode_shifts (t : NativeSourceUnit period phasePeriod) (f x : Fin 8) (J J' : Fine) :
    codeStrandL D DL DR C t .classCode (f, J') (J, x) =
      (1 / 4 : ℂ) * ∑ d : ZMod 4, (if (x.val : ZMod 8) = f.val + 2 * (d.val : ZMod 8) then
        ii (((t.val.val : ℕ) : ZMod 4) * (classNum conj J' - classNum conj J) * d) else 0) := by
  rw [codeStrandL_classCode_F8 D DL DR C fourier, sum_shift]
  split_ifs with h
  · congr 1
    rw [sub_eq_two_half x f h, show ∀ a b c : ZMod 8, a * b * (2 * c) = 2 * (a * b * c) from
      fun a b c => by ring, e_two_mul_eq_ii]
    congr 1
    simp only [map_mul, map_sub, map_natCast, ZMod.natCast_zmod_val]
  · simp

/-- The passage of the copy `D_{c_t}` of the class code through the left strand, read on the square classes. -/
def leftClassPass (t : NativeSourceUnit period phasePeriod) : Matrix (Fin 8 × Fine) (Fine × Fin 8) ℂ :=
  codeStrandL D DL DR C t .classCode

include fourier in
/-- **The induced passage of `c_t` on the matrices of the left colour wire** (the passage of the copy `D_{c_t}` through
a displacement wire of the left side, before the restriction to the wire): from the label `J` to the label `J'` the
matrix `Z` goes to `¼ ∑_d i^{t d (J' - J)} R_d Z R_{-d}`, that is to
`(f, w) ↦ ¼ ∑_d i^{t d (J' - J)} Z(f + 2d, w + 2d)`. -/
theorem inducedPassage_F8 (t : NativeSourceUnit period phasePeriod) (Z : Matrix (Fin 8) (Fin 8) ℂ) (J J' : Fine)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t)
        ((u, w), J') (J, p) * Z p.1 p.2 =
      (1 / 4 : ℂ) * ∑ d : ZMod 4, ii (((t.val.val : ℕ) : ZMod 4) * (classNum conj J' - classNum conj J) * d) *
        Z (sh u d) (sh w d) := by
  have compatible := DR.control.compatible
  have hc : ∀ (f x : Fin 8) (K L : Fine), leftClassPass D DL DR C t (f, K) (L, x) =
      (1 / 4 : ℂ) * ∑ d : ZMod 4, (if x = sh f d then
        ii (((t.val.val : ℕ) : ZMod 4) * (classNum conj K - classNum conj L) * d) else 0) := by
    intro f x K L
    rw [leftClassPass, codeStrandL_classCode_shifts D DL DR C fourier]
    simp only [shift_iff_sh]
  set τ : ZMod 4 := ((t.val.val : ℕ) : ZMod 4) with hτ
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hodd : t.val.val % 2 = 1 := odd_of_coprime h8' t.property
  have hτv : τ.val % 2 = 1 := by rw [hτ, ZMod.val_natCast]; omega
  have hτu : ∀ n : ZMod 4, τ * n = 0 ↔ n = 0 := fun n => odd_mul_eq_zero τ n hτv
  rw [Fintype.sum_prod_type]
  simp only [mixedProbePassage_apply, passageBlock, hc]
  -- the sum over the labels is a sum over `ℤ/4`
  have hk : ∀ F : ZMod 4 → ℂ, ∑ k : Fine, F (classNum conj k) = ∑ m : ZMod 4, F m :=
    fun F => (classNum_bijective (P := D.presentation) read conj compatible fourier).sum_comp F
  set ci := classNum conj J
  set cj := classNum conj J'
  have step1 : ∀ a b : Fin 8, (∑ k : Fine, (1 / 4 * ∑ d : ZMod 4, if a = sh u d then
        ii (τ * (classNum conj k - ci) * d) else 0) *
      (1 / 4 * ∑ d : ZMod 4, if w = sh b d then ii (τ * (classNum conj k - cj) * d) else 0)) =
      ∑ m : ZMod 4, (1 / 4 * ∑ d : ZMod 4, if a = sh u d then ii (τ * (m - ci) * d) else 0) *
      (1 / 4 * ∑ d : ZMod 4, if w = sh b d then ii (τ * (m - cj) * d) else 0) :=
    fun a b => hk (fun m => (1 / 4 * ∑ d : ZMod 4, if a = sh u d then ii (τ * (m - ci) * d) else 0) *
      (1 / 4 * ∑ d : ZMod 4, if w = sh b d then ii (τ * (m - cj) * d) else 0))
  simp only [step1]
  -- the translations collapse the sums over the colours
  calc _ = ∑ a : Fin 8, ∑ m : ZMod 4, (1 / 4 * ∑ d : ZMod 4, if a = sh u d then ii (τ * (m - ci) * d) else 0) *
          ∑ b : Fin 8, (1 / 4 * ∑ d : ZMod 4, if w = sh b d then ii (τ * (m - cj) * d) else 0) * Z a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ m : ZMod 4, ∑ d : ZMod 4, ∑ d' : ZMod 4, (1 / 16 : ℂ) * (ii (τ * (m - ci) * d) * ii (τ * (m - cj) * d')) *
          Z (sh u d) (sh w (-d')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hb : ∀ a : Fin 8, ∑ b : Fin 8, (1 / 4 * ∑ d : ZMod 4, if w = sh b d then ii (τ * (m - cj) * d) else 0) *
            Z a b = 1 / 4 * ∑ d' : ZMod 4, ii (τ * (m - cj) * d') * Z a (sh w (-d')) := by
          intro a
          simp only [mul_assoc, ← Finset.mul_sum]
          congr 1
          exact sum_sh_right w _ (Z a)
        simp only [hb]
        have ha := sum_sh_left u (fun d => 1 / 4 * ii (τ * (m - ci) * d))
          (fun a => 1 / 4 * ∑ d' : ZMod 4, ii (τ * (m - cj) * d') * Z a (sh w (-d')))
        simp only [Finset.mul_sum, mul_ite, mul_zero] at ha ⊢
        rw [ha]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
        ring
    _ = ∑ d : ZMod 4, ∑ d' : ZMod 4, (1 / 16 : ℂ) * (ii (-(τ * ci * d) - τ * cj * d') *
          ∑ m : ZMod 4, ii ((τ * (d + d')) * m)) * Z (sh u d) (sh w (-d')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d' _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← ii_add, ← ii_add]
        congr 2
        ring
    _ = _ := by
        simp only [sum_ii, hτu]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single (-d)]
        · simp only [add_neg_cancel, ite_true, neg_neg]
          rw [show -(τ * ci * d) - τ * cj * -d = τ * (cj - ci) * d by ring]
          ring
        · intro d' _ hd'
          have : ¬ d + d' = 0 := fun h => hd' (by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h)
          simp [this]
        · simp

include fourier in
/-- **Through a displacement wire of the left side, a label of `D_{c_t}` is kept or displaced by `2`** (Section 14,
"A leaf with two lists"): the matrix `T` is the sum of `T (1 + X⁴)/2`, on which the induced passage of `c_t` keeps
every label, and `T (1 - X⁴)/2`, on which it displaces every label by `2`; each is mapped to a multiple of itself.
For every odd source `t`, at every choice of the route data. -/
theorem inducedPassage_pieces (t : NativeSourceUnit period phasePeriod) (J J' : Fine) (u w : Fin 8) :
    (∑ p : Fin 8 × Fin 8, mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t)
        ((u, w), J') (J, p) * matTkeep p.1 p.2 = (if J' = J then 1 else 0) * matTkeep u w) ∧
    (∑ p : Fin 8 × Fin 8, mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t)
        ((u, w), J') (J, p) * matTshift p.1 p.2 =
      (if classNum conj J' = classNum conj J + 2 then 1 else 0) * matTshift u w) := by
  have compatible := DR.control.compatible
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hodd : t.val.val % 2 = 1 := odd_of_coprime h8' t.property
  have hτv : (((t.val.val : ℕ) : ZMod 4)).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
  constructor
  · rw [inducedPassage_F8 D DL DR C fourier]
    simp only [matTkeep_sh]
    rw [← Finset.sum_mul, sum_ii, ← mul_assoc]
    congr 1
    by_cases h : J' = J
    · simp [h]
    · have : ¬ ((t.val.val : ℕ) : ZMod 4) * (classNum conj J' - classNum conj J) = 0 := by
        rw [odd_mul_eq_zero _ _ hτv, sub_eq_zero]
        exact fun e => h (classNum_injective read conj compatible fourier e)
      simp only [this, h, ite_false]
      norm_num
  · rw [inducedPassage_F8 D DL DR C fourier]
    have h1 : ∀ d : ZMod 4, ii (((t.val.val : ℕ) : ZMod 4) * (classNum conj J' - classNum conj J) * d) *
        matTshift (sh u d) (sh w d) =
        ii ((((t.val.val : ℕ) : ZMod 4) * (classNum conj J' - classNum conj J) + 2) * d) * matTshift u w := by
      intro d
      rw [matTshift_sh, ← mul_assoc, ← ii_add]
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun d _ => h1 d), ← Finset.sum_mul, sum_ii]
    simp only [odd_mul_add_two _ _ hτv]
    rw [← mul_assoc]
    congr 1
    by_cases h : classNum conj J' - classNum conj J = 2
    · have h' : classNum conj J' = classNum conj J + 2 := by rw [← h]; ring
      simp only [h, h', ite_true]
      norm_num
    · have h' : ¬ classNum conj J' = classNum conj J + 2 := fun e => h (by rw [e]; ring)
      simp only [h, h', ite_false]
      norm_num

end Strands

end SymPlGH.Paper.LeafF8
