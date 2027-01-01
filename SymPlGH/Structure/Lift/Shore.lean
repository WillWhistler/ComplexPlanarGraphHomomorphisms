module

public import SymPlGH.Structure.Lift.Counts
public import SymPlGH.Structure.Lift.Power
public import SymPlGH.Problem.OneShoreAmplitudeLiftValue

/-!
# One shore of the sorted lift

Lemma 18.4 on one shore of a specialized zero-free rectangular
edge `B` over an exact field, with the profile law on that shore. This
is the rectangular form of `OrdinaryData` and `OrdinaryProfile`, with the
classes read through the least proportional row `rowRep`.

Every entry is a root of unity times a positive rational `ρ`. A row is its
representative times `λ_x = ξ_x β_x` with `ξ_x` a root of unity and
`β_x = b_{L_x} u_{class}` with **rational** `b` and `u`. The class
coefficients of the twin phases are images of one vector at every degree;
the multiplicities `ν_a = (D L_a)^k` keep every active profile alive.

`Shore.chart e` is the one-shore chart (`LeftAmplitudeChart`)
with torsion `u^e ξ` and base `b^e`; `e = 1` reads `B`, and larger `e`
reads the edge with positive parts raised to the power `e`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators ComplexConjugate Classical

/-- One shore of a specialized zero-free rectangular edge with its profile
law. -/
structure Shore (l r : ℕ) where
  F : ExactFieldPresentation
  B : Fin l → Fin r → F.K
  posL : 0 < l
  posR : 0 < r
  zeroFree : ∀ x y, F.complexEmbedding (B x y) ≠ 0
  specialized : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧
    F.complexEmbedding (B x y) = φ * c
  law : RowProfileLaw (fun x y => F.complexEmbedding (B x y))

namespace Shore

variable {l r : ℕ} (S : Shore l r)

/-- The complex table of the shore: the matrix entries under the complex embedding. -/
abbrev A : Fin l → Fin r → ℂ := fun x y => S.F.complexEmbedding (S.B x y)

/-- The complex embedding of the shore's coefficient field. -/
abbrev ι : S.F.K →+* ℂ := S.F.complexEmbedding

/-- A rational number as an element of the shore's coefficient field. -/
abbrev alg (z : ℚ) : S.F.K := algebraMap ℚ S.F.K z

/-- The embedding of a rational is its complex value. -/
theorem ι_alg (z : ℚ) : S.ι (S.alg z) = (z : ℂ) := eq_ratCast (S.ι.comp (algebraMap ℚ _)) z

/-- The field image of a nonzero rational is nonzero. -/
theorem alg_ne_zero {z : ℚ} (h : z ≠ 0) : S.alg z ≠ 0 := (map_ne_zero _).mpr h

/-- The first column of the shore. -/
def y0 : Fin r := ⟨0, S.posR⟩

/-- The positive rational modulus of the entry at `(x, y)`, chosen from the specialization of the
    shore. -/
def ρ (x : Fin l) (y : Fin r) : ℚ := Classical.choose (Classical.choose_spec (S.specialized x y))

/-- The root-of-unity phase of the entry at `(x, y)`, chosen from the specialization of the shore. -/
def φ (x : Fin l) (y : Fin r) : ℂ := Classical.choose (S.specialized x y)

/-- The shore phases have finite order. -/
theorem φ_torsion (x y) : IsOfFinOrder (S.φ x y) :=
  (Classical.choose_spec (Classical.choose_spec (S.specialized x y))).1

/-- The shore moduli are positive. -/
theorem ρ_pos (x y) : 0 < S.ρ x y :=
  (Classical.choose_spec (Classical.choose_spec (S.specialized x y))).2.1

/-- Each table entry of the shore is its phase times its modulus. -/
theorem A_eq (x y) : S.A x y = S.φ x y * (S.ρ x y : ℂ) :=
  (Classical.choose_spec (Classical.choose_spec (S.specialized x y))).2.2

/-- The shore phases have modulus one. -/
theorem norm_φ (x y) : ‖S.φ x y‖ = 1 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp (S.φ_torsion x y)
  exact Complex.norm_eq_one_of_pow_eq_one h hn.ne'

/-- The absolute value of each table entry of the shore is its modulus. -/
theorem norm_A (x y) : ‖S.A x y‖ = (S.ρ x y : ℝ) := by
  have cast : ((S.ρ x y : ℚ) : ℂ) = ((S.ρ x y : ℝ) : ℂ) := by push_cast; rfl
  rw [A_eq, norm_mul, norm_φ, one_mul, cast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by exact_mod_cast S.ρ_pos x y)]

/-- The level of a row: the sum of the squares of its moduli. -/
def L (x : Fin l) : ℚ := ∑ y, S.ρ x y ^ 2

/-- Every row level of the shore is positive. -/
theorem L_pos (x) : 0 < S.L x :=
  Finset.sum_pos (fun y _ => pow_pos (S.ρ_pos x y) 2) ⟨S.y0, Finset.mem_univ _⟩

/-- The row level of the shore's table at a colour is the stored level of that colour. -/
theorem rowLevel_eq (x) : rowLevel S.A x = (S.L x : ℝ) := by
  unfold rowLevel L
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [Complex.normSq_eq_norm_sq, norm_A]

/-! ### Classes and twin ratios -/

/-- The class representative: the least proportional row. -/
def o (x : Fin l) : Fin l := rowRep S.A x

/-- Each row is proportional to its representative. -/
theorem prop_o (x) : RowsProportional S.A x (S.o x) := rowsProportional_rowRep _ x

/-- Two colours have the same representative exactly when their rows are proportional. -/
theorem o_eq_iff (x x') : S.o x = S.o x' ↔ RowsProportional S.A x x' :=
  (rowsProportional_iff_rowRep_eq _ x x').symm

/-- The representative of a representative is itself. -/
theorem o_o (x) : S.o (S.o x) = S.o x := (S.o_eq_iff _ _).mpr (rowsProportional_symm (S.prop_o x))

/-- The twin amplitude `λ_x`. -/
def lam (x : Fin l) : S.F.K := S.B x S.y0 / S.B (S.o x) S.y0

/-- Each row of the shore block is `λ x` times the row of its reference. -/
theorem b_eq_lam (x y) : S.B x y = S.lam x * S.B (S.o x) y := by
  obtain ⟨c, _, hrow⟩ := S.prop_o x
  have h0 := hrow S.y0
  have hy := hrow y
  apply S.ι.injective
  have ne : S.A (S.o x) S.y0 ≠ 0 := S.zeroFree _ _
  rw [map_mul, lam, map_div₀]
  change S.A x y = S.A x S.y0 / S.A (S.o x) S.y0 * S.A (S.o x) y
  rw [hy, h0]
  field_simp

/-- Each row of the shore's table is its proportionality factor times the row of its
    representative. -/
theorem A_eq_lam (x y) : S.A x y = S.ι (S.lam x) * S.A (S.o x) y := by
  simp only [A, S.b_eq_lam x y, map_mul]

/-- The ratio of the first-column modulus of a row to that of its class representative `o x`. -/
def β (x : Fin l) : ℚ := S.ρ x S.y0 / S.ρ (S.o x) S.y0

/-- The scale factors are positive. -/
theorem β_pos (x) : 0 < S.β x := div_pos (S.ρ_pos _ _) (S.ρ_pos _ _)

/-- The shore scale `λ x` has modulus `β x`. -/
theorem norm_lam (x) : ‖S.ι (S.lam x)‖ = (S.β x : ℝ) := by
  have h := congrArg norm (S.A_eq_lam x S.y0)
  rw [norm_mul, norm_A, norm_A] at h
  have pos : (0 : ℝ) < S.ρ (S.o x) S.y0 := by exact_mod_cast S.ρ_pos _ _
  unfold β
  push_cast
  field_simp
  linarith

/-- Each modulus is the scale factor times the modulus of the representative. -/
theorem ρ_eq (x y) : S.ρ x y = S.β x * S.ρ (S.o x) y := by
  have h := congrArg norm (S.A_eq_lam x y)
  rw [norm_mul, norm_A, norm_A, norm_lam] at h
  exact_mod_cast h

/-- The level of a colour is the squared modulus factor times the level of its representative. -/
theorem L_eq (x) : S.L x = S.β x ^ 2 * S.L (S.o x) := by
  unfold L
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [ρ_eq]
  ring

/-- The torsion part `ξ_x`. -/
def ξ (x : Fin l) : S.F.K := S.lam x / S.alg (S.β x)

/-- The proportionality factor of a colour is its phase times its modulus factor. -/
theorem lam_eq (x) : S.lam x = S.ξ x * S.alg (S.β x) := by
  unfold ξ
  rw [div_mul_cancel₀ _ (S.alg_ne_zero (S.β_pos x).ne')]

/-- The embedded phase ratio is the quotient of the phases at the base column. -/
theorem ι_ξ (x) : S.ι (S.ξ x) = S.φ x S.y0 / S.φ (S.o x) S.y0 := by
  have h := S.A_eq_lam x S.y0
  rw [A_eq, A_eq, S.lam_eq, map_mul, ι_alg, ρ_eq] at h
  have φne : S.φ (S.o x) S.y0 ≠ 0 := by
    intro h0
    have := S.norm_φ (S.o x) S.y0
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have ρne : ((S.ρ (S.o x) S.y0 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (S.ρ_pos _ _).ne'
  have βne : ((S.β x : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (S.β_pos _).ne'
  push_cast at h
  rw [eq_div_iff φne]
  apply mul_right_cancel₀ (mul_ne_zero βne ρne)
  linear_combination (-1 : ℂ) * h

/-- The embedded phase ratios have finite order. -/
theorem ι_ξ_torsion (x) : IsOfFinOrder (S.ι (S.ξ x)) := by
  rw [ι_ξ, div_eq_mul_inv]
  refine (S.φ_torsion _ _).mul ?_
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (S.φ_torsion (S.o x) S.y0)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hp, inv_one]⟩

/-- The phase ratios have finite order. -/
theorem ξ_torsion (x) : IsOfFinOrder (S.ξ x) := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (S.ι_ξ_torsion x)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, S.ι.injective (by rw [map_pow, hp, map_one])⟩

/-- The embedded phase ratios are nonzero. -/
theorem ι_ξ_ne (x) : S.ι (S.ξ x) ≠ 0 := fun h => by
  obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (S.ι_ξ_torsion x)
  rw [h, zero_pow hk.ne'] at hp
  exact zero_ne_one hp

/-- A period of all twin phases of the shore. -/
def period : ℕ := ∏ x, orderOf (S.ξ x)

/-- The phase period of the shore is positive. -/
theorem period_pos : 0 < S.period := Finset.prod_pos fun x _ => (S.ξ_torsion x).orderOf_pos

/-- The phase ratios are `H`-th roots of unity. -/
theorem ξ_pow_of_dvd {H : ℕ} (dvd : S.period ∣ H) (x) : S.ξ x ^ H = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_prod_of_mem _ (Finset.mem_univ x)).trans dvd)

/-! ### Rational bases -/

/-- Any two colours of the shore have the same number of entries at every level. -/
theorem levelCount_eq (x x' : Fin l) (v : ℝ) : levelCount S.A x v = levelCount S.A x' v :=
  levelCount_eq_of_profileLaw S.law x x' v

/-- Each row class contains a row at every level. -/
theorem exists_level_in_class (x z : Fin l) :
    ∃ x', RowsProportional S.A x' x ∧ S.L x' = S.L z := by
  have pos : 0 < levelCount S.A z (rowLevel S.A z) := by
    unfold levelCount
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rowsProportional_refl _ z, rfl⟩⟩
  rw [S.levelCount_eq z x] at pos
  unfold levelCount at pos
  obtain ⟨x', hx'⟩ := Finset.card_pos.mp pos
  obtain ⟨_, hprop, hlev⟩ := Finset.mem_filter.mp hx'
  refine ⟨x', hprop, ?_⟩
  rw [rowLevel_eq, rowLevel_eq] at hlev
  exact_mod_cast hlev

/-- The class representative of the first row. -/
def ostar : Fin l := S.o ⟨0, S.posL⟩

/-- A chosen row in the class of `ostar` with the same level as `z`. -/
def atLevel (z : Fin l) : Fin l := Classical.choose (S.exists_level_in_class S.ostar z)

/-- The level colours are proportional to the special representative. -/
theorem atLevel_prop (z) : RowsProportional S.A (S.atLevel z) S.ostar :=
  (Classical.choose_spec (S.exists_level_in_class S.ostar z)).1

/-- The colour chosen at the level of `z` has the same level as `z`. -/
theorem atLevel_L (z) : S.L (S.atLevel z) = S.L z :=
  (Classical.choose_spec (S.exists_level_in_class S.ostar z)).2

/-- A chosen row in the class of `x` with the same level as `ostar`. -/
def atRef (x : Fin l) : Fin l := Classical.choose (S.exists_level_in_class x S.ostar)

/-- Reference colours are proportional to their colour. -/
theorem atRef_prop (x) : RowsProportional S.A (S.atRef x) x :=
  (Classical.choose_spec (S.exists_level_in_class x S.ostar)).1

/-- The reference row of a colour has the reference level. -/
theorem atRef_L (x) : S.L (S.atRef x) = S.L S.ostar :=
  (Classical.choose_spec (S.exists_level_in_class x S.ostar)).2

/-- The ratio `β` at the row of the reference class with the level of `z`. -/
def base (z : Fin l) : ℚ := S.β (S.atLevel z)

/-- The ratio `β` at the row of the class of `x` with the reference level. -/
def unit (x : Fin l) : ℚ := S.β (S.atRef x)

/-- Every base value of the shore is positive. -/
theorem base_pos (z) : 0 < S.base z := S.β_pos _

/-- Every unit value of the shore is positive. -/
theorem unit_pos (x) : 0 < S.unit x := S.β_pos _

/-- The special representative is its own representative. -/
theorem o_ostar : S.o S.ostar = S.ostar := S.o_o _

/-- The reference of the row at a level is the global reference. -/
theorem o_atLevel (z) : S.o (S.atLevel z) = S.ostar := by
  rw [(S.o_eq_iff _ _).mpr (S.atLevel_prop z), S.o_ostar]

/-- Reference colours have the representative of their colour. -/
theorem o_atRef (x) : S.o (S.atRef x) = S.o x := (S.o_eq_iff _ _).mpr (S.atRef_prop x)

/-- The scale factor is the base times the unit factor. -/
theorem β_split (x) : S.β x = S.base x * S.unit x := by
  have hL : ∀ z, 0 < S.L z := S.L_pos
  have sq : S.β x ^ 2 = (S.base x * S.unit x) ^ 2 := by
    have e1 := S.L_eq x
    have e2 := S.L_eq (S.atLevel x)
    have e3 := S.L_eq (S.atRef x)
    rw [S.atLevel_L, S.o_atLevel] at e2
    rw [S.atRef_L, S.o_atRef] at e3
    have : S.β x ^ 2 * S.L (S.o x) = (S.base x * S.unit x) ^ 2 * S.L (S.o x) := by
      rw [← e1, e2, e3]
      unfold base unit
      ring
    exact mul_right_cancel₀ (hL _).ne' this
  exact (pow_left_inj₀ (S.β_pos x).le
    (mul_pos (S.base_pos x) (S.unit_pos x)).le two_ne_zero).mp sq

/-- The square of a scale factor is the ratio of the row lengths. -/
theorem β_sq (x) : S.β x ^ 2 = S.L x / S.L (S.o x) := by
  rw [S.L_eq x, mul_div_assoc, div_self (S.L_pos _).ne', mul_one]

/-- Colours with equal row lengths and representatives have equal scale factors. -/
theorem β_eq_of {x x' : Fin l} (hL : S.L x = S.L x') (ho : S.o x = S.o x') : S.β x = S.β x' :=
  (pow_left_inj₀ (S.β_pos x).le (S.β_pos x').le two_ne_zero).mp (by rw [β_sq, β_sq, hL, ho])

/-- Rows with the same level have the same base. -/
theorem base_eq_of {z z' : Fin l} (h : S.L z = S.L z') : S.base z = S.base z' :=
  S.β_eq_of (by rw [S.atLevel_L, S.atLevel_L, h]) (by rw [S.o_atLevel, S.o_atLevel])

/-- Colours with proportional rows have the same unit. -/
theorem unit_eq_of {x x' : Fin l} (h : RowsProportional S.A x x') : S.unit x = S.unit x' :=
  S.β_eq_of (by rw [S.atRef_L, S.atRef_L])
    (by rw [S.o_atRef, S.o_atRef]; exact (S.o_eq_iff _ _).mpr h)

/-! ### Level indices -/

/-- The finite set of the levels of the rows. -/
def levels : Finset ℚ := Finset.univ.image S.L

/-- The number of distinct row levels. -/
def n : ℕ := S.levels.card

/-- The index of the level of a row among the distinct levels. -/
def levIdx (x : Fin l) : Fin S.n :=
  S.levels.equivFin ⟨S.L x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩

/-- The level with a given index. -/
def value (a : Fin S.n) : ℚ := (S.levels.equivFin.symm a).1

/-- The level value at the level index of a colour is the level of that colour. -/
theorem value_levIdx (x) : S.value (S.levIdx x) = S.L x := by simp [value, levIdx]

/-- Distinct level indices have distinct level values. -/
theorem value_injective : Function.Injective S.value := fun _ _ h =>
  S.levels.equivFin.symm.injective (Subtype.ext h)

/-- Every level value is the level of some colour. -/
theorem exists_row (a : Fin S.n) : ∃ z, S.L z = S.value a := by
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (S.levels.equivFin.symm a).2
  exact ⟨z, hz⟩

/-- A chosen row with a given level. -/
def row (a : Fin S.n) : Fin l := Classical.choose (S.exists_row a)

/-- The level of the row of a level index is that level's value. -/
theorem L_row (a) : S.L (S.row a) = S.value a := Classical.choose_spec (S.exists_row a)

/-- Every level value is positive. -/
theorem value_pos (a) : 0 < S.value a := by
  rw [← S.L_row a]
  exact S.L_pos _

/-- The base ratio at the chosen row of a level. -/
def b (a : Fin S.n) : ℚ := S.base (S.row a)

/-- The base at the level index of a colour is the base of that colour. -/
theorem b_levIdx (x) : S.b (S.levIdx x) = S.base x :=
  S.base_eq_of (by rw [L_row, value_levIdx])

/-- Every base value at a level index is positive. -/
theorem b_pos (a) : 0 < S.b a := S.base_pos _

/-- The square of `b a` is the level value over the reference level. -/
theorem b_sq (a : Fin S.n) : S.b a ^ 2 = S.value a / S.L S.ostar := by
  unfold b base
  rw [S.β_sq, S.atLevel_L, S.L_row, S.o_atLevel]

/-- The level ratios `b` are distinct. -/
theorem b_injective : Function.Injective S.b := by
  intro a a' h
  apply S.value_injective
  have h2 := congrArg (· ^ 2) h
  simp only [b_sq] at h2
  have hL := (S.L_pos S.ostar).ne'
  field_simp at h2
  exact h2

/-! ### Class indices and fibres -/

/-- The finite set of class representatives. -/
def classes : Finset (Fin l) := Finset.univ.image S.o

/-- The number of row classes. -/
def c : ℕ := S.classes.card

/-- The index of the class of a row. -/
def classIdx (x : Fin l) : Fin S.c :=
  S.classes.equivFin ⟨S.o x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩

/-- Two rows have the same class index exactly when they are proportional. -/
theorem classIdx_eq_iff (x x') : S.classIdx x = S.classIdx x' ↔ RowsProportional S.A x x' := by
  rw [← S.o_eq_iff]
  constructor
  · intro h
    have := congrArg Subtype.val (S.classes.equivFin.injective h)
    exact this
  · intro h
    simp only [classIdx, h]
    rfl

/-- The representative of the class with a given index. -/
def mem (i : Fin S.c) : Fin l := (S.classes.equivFin.symm i).1

/-- The class index of the chosen member of a class is that class. -/
theorem classIdx_mem (i : Fin S.c) : S.classIdx (S.mem i) = i := by
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (S.classes.equivFin.symm i).2
  have : S.o (S.mem i) = S.mem i := by
    unfold mem
    rw [← hz, S.o_o]
  unfold classIdx
  have e : (⟨S.o (S.mem i), Finset.mem_image.mpr ⟨S.mem i, Finset.mem_univ _, rfl⟩⟩ :
      S.classes) = S.classes.equivFin.symm i := Subtype.ext this
  rw [e]
  exact Equiv.apply_symm_apply _ i

/-- The fibre of a class index. -/
abbrev Fibre (i : Fin S.c) : Type := {x : Fin l // S.classIdx x = i}

/-- The rows as pairs of a class index and a row in its fibre. -/
def colours : Fin l ≃ Σ i, S.Fibre i := (Equiv.sigmaFiberEquiv S.classIdx).symm

/-- The unit ratio at the representative of a class. -/
def u (i : Fin S.c) : ℚ := S.unit (S.mem i)

/-- The unit of the class of a colour is the unit of that colour. -/
theorem u_classIdx (x) : S.u (S.classIdx x) = S.unit x :=
  S.unit_eq_of ((S.classIdx_eq_iff _ _).mp (S.classIdx_mem _))

end Shore

end SymPlGH.Structure.SortedLift

end
