module

public import SymPlGH.Structure.Edge
public import SymPlGH.Structure.Lift.Counts
public import SymPlGH.Structure.Lift.Power
public import SymPlGH.Structure.Lift.Copies
public import SymPlGH.Structure.Lift.OrdinaryForward

/-!
# The data of the ordinary lift

Lemma 18.4 in ordinary mode, at a specialized zero-free edge
that satisfies the profile law on both shores.

After specialization every entry is a root of unity times a positive
rational `ρ x y`. Proportional rows differ by a root of unity `ξ_x` times a
positive rational `β_x`, and the levels `L_x = ∑_y ρ_xy²` are rational with
`L_x = β_x² L_{o(x)}` for the class representative `o(x)`. Since every class
contains every level (profile law at `n = 0`), the ratio `β_x` splits as
`b_{L_x} u_{class}` with **rational** `b` and `u`: no square roots are needed.

This file builds these data; `OrdinaryLift.lean` assembles the lift.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.OrdinaryLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open scoped BigOperators ComplexConjugate

variable {q : ℕ}

/-- The hypotheses of the ordinary lift. -/
structure Input (q : ℕ) where
  P : Presentation q
  positive : 0 < q
  zeroFree : (EdgeProblem.ordinary P).ZeroFree
  specialized : (EdgeProblem.ordinary P).Specialized
  pass : (EdgeProblem.ordinary P).ProfileLaws
  /-- The power of Lemma 20.5. -/
  k : ℕ
  power : LiftPower (EdgeProblem.ordinary P).entry k

namespace Input

variable (I : Input q)

/-- The complex table. -/
abbrev A : Fin q → Fin q → ℂ := (EdgeProblem.ordinary I.P).entry

/-- The complex embedding of the coefficient field of the presentation. -/
abbrev ι : I.P.field.K →+* ℂ := I.P.field.complexEmbedding

/-- The interaction table of the presentation. -/
abbrev M := I.P.interaction

/-- The complex table is the embedding of the interaction table. -/
theorem a_apply (x y : Fin q) : I.A x y = I.ι (I.M.table x y) := rfl

/-- The complex table is symmetric. -/
theorem a_symm (x y : Fin q) : I.A x y = I.A y x := by
  rw [a_apply, a_apply, I.M.symmetric]

/-- The interaction has no zero entries. -/
theorem table_ne_zero (x y : Fin q) : I.M.table x y ≠ 0 := fun h =>
  I.zeroFree x y (by change I.ι _ = 0; rw [h, map_zero])

/-- The fixed column used to read ratios. -/
def y0 : Fin q := ⟨0, I.positive⟩

/-- The positive rational modulus of an entry. -/
def ρ (x y : Fin q) : ℚ := Classical.choose (Classical.choose_spec (I.specialized x y))

/-- The root-of-unity phase of an entry. -/
def φ (x y : Fin q) : ℂ := Classical.choose (I.specialized x y)

/-- The lift phases have finite order. -/
theorem φ_torsion (x y : Fin q) : IsOfFinOrder (I.φ x y) :=
  (Classical.choose_spec (Classical.choose_spec (I.specialized x y))).1

/-- The lift moduli are positive. -/
theorem ρ_pos (x y : Fin q) : 0 < I.ρ x y :=
  (Classical.choose_spec (Classical.choose_spec (I.specialized x y))).2.1

/-- Each table entry is its phase times its modulus. -/
theorem A_eq (x y : Fin q) : I.A x y = I.φ x y * (I.ρ x y : ℂ) :=
  (Classical.choose_spec (Classical.choose_spec (I.specialized x y))).2.2

/-- The lift phases have modulus one. -/
theorem norm_φ (x y : Fin q) : ‖I.φ x y‖ = 1 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.φ_torsion x y)
  exact Complex.norm_eq_one_of_pow_eq_one h hn.ne'

/-- The absolute value of each table entry is its modulus. -/
theorem norm_A (x y : Fin q) : ‖I.A x y‖ = (I.ρ x y : ℝ) := by
  have cast : ((I.ρ x y : ℚ) : ℂ) = ((I.ρ x y : ℝ) : ℂ) := by push_cast; rfl
  rw [A_eq, norm_mul, norm_φ, one_mul, cast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by exact_mod_cast I.ρ_pos x y)]

/-- The rational level `∑_y ρ_xy²`. -/
def L (x : Fin q) : ℚ := ∑ y, I.ρ x y ^ 2

/-- Every row level is positive. -/
theorem L_pos (x : Fin q) : 0 < I.L x :=
  Finset.sum_pos (fun y _ => pow_pos (I.ρ_pos x y) 2) ⟨I.y0, Finset.mem_univ _⟩

/-- The row level of the table at a colour is the stored level of that colour. -/
theorem rowLevel_eq (x : Fin q) : rowLevel I.A x = (I.L x : ℝ) := by
  unfold rowLevel L
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [Complex.normSq_eq_norm_sq, norm_A]

/-! ### Classes -/

/-- The class representative of `x` in the twin quotient. -/
def o (x : Fin q) : Fin q := twinRepresentative I.M (twinClassOf I.M x)

/-- The twin amplitude `λ_x`. -/
def lam (x : Fin q) : I.P.field.K := twinAmplitude I.M x

/-- Each row of the interaction is `λ x` times the row of its twin representative. -/
theorem table_eq_lam (x y : Fin q) : I.M.table x y = I.lam x * I.M.table (I.o x) y :=
  twinAmplitude_row I.M x y

/-- Each row of the table is its proportionality factor times the row of its class representative. -/
theorem A_eq_lam (x y : Fin q) : I.A x y = I.ι (I.lam x) * I.A (I.o x) y := by
  rw [a_apply, a_apply, table_eq_lam, map_mul]

/-- Two rows of the table are proportional exactly when the colours lie in the same twin class. -/
theorem rowsProportional_iff_class (x x' : Fin q) :
    RowsProportional I.A x x' ↔ twinClassOf I.M x = twinClassOf I.M x' := by
  constructor
  · rintro ⟨c, hc, hrow⟩
    apply Quotient.sound
    refine ⟨I.M.table x I.y0 / I.M.table x' I.y0,
      div_ne_zero (I.table_ne_zero _ _) (I.table_ne_zero _ _), fun y => ?_⟩
    apply I.ι.injective
    have h1 := hrow y
    have h2 := hrow I.y0
    simp only [a_apply] at h1 h2
    rw [map_mul, map_div₀, h1, h2]
    have : I.ι (I.M.table x' I.y0) ≠ 0 := (map_ne_zero _).mpr (I.table_ne_zero _ _)
    field_simp
  · intro h
    obtain ⟨s, hs, hrow⟩ : RowProportional I.M x x' := Quotient.exact h
    refine ⟨I.ι s, (map_ne_zero _).mpr hs, fun y => ?_⟩
    rw [a_apply, a_apply, hrow y, map_mul]

/-- Each colour has the twin class of its representative. -/
theorem o_spec (x : Fin q) : twinClassOf I.M (I.o x) = twinClassOf I.M x :=
  twinClassOf_representative _ _

/-- Colours in the same twin class have the same representative. -/
theorem o_eq_of_class {x x' : Fin q} (h : twinClassOf I.M x = twinClassOf I.M x') :
    I.o x = I.o x' := by
  unfold o
  rw [h]

/-- The representative of a representative is itself. -/
theorem o_o (x : Fin q) : I.o (I.o x) = I.o x := I.o_eq_of_class (I.o_spec x)

/-! ### Rational ratios and torsion phases of twins -/

/-- The positive rational ratio `β_x = |λ_x|`. -/
def β (x : Fin q) : ℚ := I.ρ x I.y0 / I.ρ (I.o x) I.y0

/-- The scale factors are positive. -/
theorem β_pos (x : Fin q) : 0 < I.β x := div_pos (I.ρ_pos _ _) (I.ρ_pos _ _)

/-- The twin scale `λ x` has modulus `β x`. -/
theorem norm_lam (x : Fin q) : ‖I.ι (I.lam x)‖ = (I.β x : ℝ) := by
  have h := congrArg norm (I.A_eq_lam x I.y0)
  rw [norm_mul, norm_A, norm_A] at h
  have pos : (0 : ℝ) < I.ρ (I.o x) I.y0 := by exact_mod_cast I.ρ_pos _ _
  unfold β
  push_cast
  field_simp
  linarith

/-- Each modulus is the scale factor times the modulus of the representative. -/
theorem ρ_eq (x y : Fin q) : I.ρ x y = I.β x * I.ρ (I.o x) y := by
  have h := congrArg norm (I.A_eq_lam x y)
  rw [norm_mul, norm_A, norm_A, norm_lam] at h
  exact_mod_cast h

/-- The level of a colour is the squared modulus factor times the level of its representative. -/
theorem L_eq (x : Fin q) : I.L x = I.β x ^ 2 * I.L (I.o x) := by
  unfold L
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [ρ_eq]
  ring

/-- The torsion part `ξ_x = λ_x / β_x`. -/
def ξ (x : Fin q) : I.P.field.K := I.lam x / (I.β x : I.P.field.K)

/-- The scale factors are nonzero in the field. -/
theorem β_cast_ne_zero (x : Fin q) : ((I.β x : ℚ) : I.P.field.K) ≠ 0 := by
  intro h
  have := congrArg I.ι h
  rw [map_ratCast, map_zero] at this
  exact (I.β_pos x).ne' (by exact_mod_cast this)

/-- The proportionality factor of a colour is its phase times its modulus factor. -/
theorem lam_eq (x : Fin q) : I.lam x = I.ξ x * (I.β x : I.P.field.K) := by
  unfold ξ
  rw [div_mul_cancel₀ _ (I.β_cast_ne_zero x)]

/-- The embedded phase ratio is the quotient of the phases at the base column. -/
theorem ι_ξ (x : Fin q) : I.ι (I.ξ x) = I.φ x I.y0 / I.φ (I.o x) I.y0 := by
  have h := I.A_eq_lam x I.y0
  rw [A_eq, A_eq, I.lam_eq, map_mul, map_ratCast, ρ_eq] at h
  have φne : I.φ (I.o x) I.y0 ≠ 0 := by
    intro h0
    have := I.norm_φ (I.o x) I.y0
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have ρne : ((I.ρ (I.o x) I.y0 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (I.ρ_pos _ _).ne'
  have βne : ((I.β x : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (I.β_pos _).ne'
  push_cast at h
  rw [eq_div_iff φne]
  apply mul_right_cancel₀ (mul_ne_zero βne ρne)
  linear_combination (-1 : ℂ) * h

/-- The phase ratios have finite order. -/
theorem ξ_torsion (x : Fin q) : IsOfFinOrder (I.ξ x) := by
  have h : IsOfFinOrder (I.ι (I.ξ x)) := by
    rw [ι_ξ, div_eq_mul_inv]
    refine (I.φ_torsion _ _).mul ?_
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.φ_torsion (I.o x) I.y0)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hp, inv_one]⟩
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, I.ι.injective (by rw [map_pow, hp, map_one])⟩

/-- A common period of all twin phases. -/
def h : ℕ := ∏ x, orderOf (I.ξ x)

/-- The phase period is positive. -/
theorem h_pos : 0 < I.h := Finset.prod_pos fun x _ => (I.ξ_torsion x).orderOf_pos

/-- The phase ratios are `h`-th roots of unity. -/
theorem ξ_pow_h (x : Fin q) : I.ξ x ^ I.h = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))

/-! ### Levels in every class -/

/-- Any two colours have the same number of entries at every level. -/
theorem levelCount_eq (x x' : Fin q) (v : ℝ) : levelCount I.A x v = levelCount I.A x' v :=
  levelCount_eq_of_profileLaw I.pass.1 x x' v

/-- Every class contains a row of every level. -/
theorem exists_level_in_class (x z : Fin q) :
    ∃ x', twinClassOf I.M x' = twinClassOf I.M x ∧ I.L x' = I.L z := by
  classical
  have pos : 0 < levelCount I.A z (rowLevel I.A z) := by
    unfold levelCount
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rowsProportional_refl _ z, rfl⟩⟩
  rw [I.levelCount_eq z x] at pos
  unfold levelCount at pos
  obtain ⟨x', hx'⟩ := Finset.card_pos.mp pos
  obtain ⟨_, hprop, hlev⟩ := Finset.mem_filter.mp hx'
  refine ⟨x', (I.rowsProportional_iff_class x' x).mp hprop, ?_⟩
  rw [rowLevel_eq, rowLevel_eq] at hlev
  exact_mod_cast hlev

/-- The reference colour: the first colour. -/
def ostar : Fin q := I.y0

/-- A row of the reference class at the level of `z`. -/
def atLevel (z : Fin q) : Fin q := Classical.choose (I.exists_level_in_class I.ostar z)

/-- The colour chosen at the level of `z` lies in the class of the distinguished representative. -/
theorem atLevel_class (z : Fin q) : twinClassOf I.M (I.atLevel z) = twinClassOf I.M I.ostar :=
  (Classical.choose_spec (I.exists_level_in_class I.ostar z)).1

/-- The colour chosen at the level of `z` has the same level as `z`. -/
theorem atLevel_L (z : Fin q) : I.L (I.atLevel z) = I.L z :=
  (Classical.choose_spec (I.exists_level_in_class I.ostar z)).2

/-- A row of the class of `x` at the reference level. -/
def atRef (x : Fin q) : Fin q := Classical.choose (I.exists_level_in_class x I.ostar)

/-- The reference row of a colour lies in its twin class. -/
theorem atRef_class (x : Fin q) : twinClassOf I.M (I.atRef x) = twinClassOf I.M x :=
  (Classical.choose_spec (I.exists_level_in_class x I.ostar)).1

/-- The reference row of a colour has the reference level. -/
theorem atRef_L (x : Fin q) : I.L (I.atRef x) = I.L I.ostar :=
  (Classical.choose_spec (I.exists_level_in_class x I.ostar)).2

/-- The rational base at the level of `z`: `b = √(L_z / L_{o*})`. -/
def base (z : Fin q) : ℚ := I.β (I.atLevel z) / I.β I.ostar

/-- The rational class factor `u = √(L_{o*} / L_{o(x)})`. -/
def unit (x : Fin q) : ℚ := I.β (I.atRef x)

/-- Every base value is positive. -/
theorem base_pos (z : Fin q) : 0 < I.base z := div_pos (I.β_pos _) (I.β_pos _)

/-- Every unit value is positive. -/
theorem unit_pos (x : Fin q) : 0 < I.unit x := I.β_pos _

/-- Lemma 18.4 with rational roots: `β_x = b_{L_x} u_{class}`. -/
theorem β_split (x : Fin q) : I.β x = I.base x * I.unit x := by
  have hL : ∀ z, 0 < I.L z := I.L_pos
  have e1 := I.L_eq x
  have e2 := I.L_eq (I.atLevel x)
  rw [I.atLevel_L, I.o_eq_of_class (I.atLevel_class x)] at e2
  have e3 := I.L_eq (I.atRef x)
  rw [I.atRef_L, I.o_eq_of_class (I.atRef_class x)] at e3
  have e4 := I.L_eq I.ostar
  have hβo := (I.β_pos I.ostar).ne'
  have sq : I.β x ^ 2 = (I.base x * I.unit x) ^ 2 := by
    unfold base unit
    rw [div_mul_eq_mul_div, div_pow, mul_pow, eq_div_iff (pow_ne_zero 2 hβo)]
    apply mul_right_cancel₀ (mul_ne_zero (hL (I.o x)).ne' (hL (I.o I.ostar)).ne')
    linear_combination (-(I.β I.ostar ^ 2 * I.L (I.o I.ostar))) * e1 - I.L x * e4 +
      (I.β (I.atRef x) ^ 2 * I.L (I.o x)) * e2 + I.L x * e3
  exact (pow_left_inj₀ (I.β_pos x).le
    (mul_pos (I.base_pos x) (I.unit_pos x)).le two_ne_zero).mp sq

end Input

end SymPlGH.Structure.OrdinaryLift

end
