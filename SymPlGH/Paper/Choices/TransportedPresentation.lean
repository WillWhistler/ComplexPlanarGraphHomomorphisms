module

public import SymPlGH.Paper.Choices.TransportMoments

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transported presentation of a second lift

Section 47. Let `B` pass the class tests and let `D` be a lift
of `B` with a presentation `G`. Let `B'` be a second purification with a
comparison `J` from `B` (`RelationTransport`) and `D'` any lift of `B'`. Then
`D'` has a presentation with the same core labels, words and core `H` as
`G`, read on one copy of each colour, the parameters `J(κ_j)`, and the
gauges `θ_{ι x} / ε_x`, where `ε_x` is the phase of `J(w_x)` for the
normalized endpoint factor `w_x` (`TransportInput.presentation`):

* by the comparison of Section 47 every entry of `D'` is `λ' (θ_{ι x}/ε_x)(θ'_{ι' y}/ε'_y)
  H(a, b) ∏_j J(κ_j)^{s_j ⊕ u_j}`, since the endpoint factor of `D'` at `x`
  is a fixed multiple of `|J(w_x)|`;
* the moments of `D'` at a label are one number `ρ(d)` times the moments of
  `G` (`weightedMoment_eq`), so the moment laws of `G` hold with the same
  characters;
* a parameter with `|J(κ)| = 1` is `κ` itself, so a reduced presentation
  stays reduced, and an ordinary one stays ordinary.
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators ComplexConjugate

variable {l r : ℕ}

section Units

variable {B B' : Fin l → Fin r → ℂ} (T : RelationTransport B B')

/-- The phase of the image of an element of the group is a root of unity. -/
theorem RelationTransport.phase_isOfFinOrder {z : ℂ} (hz : IsPurified T.π z) :
    IsOfFinOrder (transport T.π T.γ z / (‖transport T.π T.γ z‖ : ℂ)) := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  rw [transport_eq T.injective T.positive hζ, norm_mul, IsOfFinOrder.norm_eq_one hζ, one_mul,
    mul_div_assoc]
  exact (Commute.all _ _).isOfFinOrder_mul hζ (T.phase_torsion u)

/-- An image under `J` differs from every complex number of modulus one that
the original element differs from. -/
theorem RelationTransport.transport_ne_of_norm_one {z c : ℂ} (hz : IsPurified T.π z)
    (hc : ‖c‖ = 1) (h : z ≠ c) : transport T.π T.γ z ≠ c := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  rw [transport_eq T.injective T.positive hζ]
  intro e
  have hn := congrArg norm e
  rw [norm_mul, IsOfFinOrder.norm_eq_one hζ, one_mul, hc] at hn
  have hu := T.norm_eq_one u hn
  subst hu
  apply h
  rw [← e]
  simp

include T in
/-- The second purification is zero-free. -/
theorem RelationTransport.ne_zero (x : Fin l) (y : Fin r) : B' x y ≠ 0 := by
  rw [← T.entry]
  exact transport_ne_zero T.injective T.positive (T.purified x y)

theorem norm_div_norm_ne_zero {z : ℂ} (hz : z ≠ 0) : z / (‖z‖ : ℂ) ≠ 0 :=
  div_ne_zero hz (by exact_mod_cast (norm_ne_zero_iff.mpr hz))

end Units

/-- The data of Section 47 in two-shore mode: a comparison from `B` to `B'`,
a lift of each, the class tests at `B` and a presentation of the lift of `B`. -/
structure TransportInput (B B' : Fin l → Fin r → ℂ) where
  T : RelationTransport B B'
  L : LiftData B
  L' : LiftData B'
  pass : M1Pass B
  live : ∀ x y, B x y ≠ 0
  hl : 0 < l
  hr : 0 < r
  G : GridPresentation L.table

namespace TransportInput

variable {B B' : Fin l → Fin r → ℂ} (I : TransportInput B B')

/-- The reference row. -/
def x₀ : Fin l := ⟨0, I.hl⟩

/-- The reference column. -/
def y₀ : Fin r := ⟨0, I.hr⟩

/-- The normalized row endpoint factor. -/
def w : Fin l → ℂ := normFactor I.L.t I.x₀

/-- The normalized column endpoint factor. -/
def w' : Fin r → ℂ := normFactor I.L.t' I.y₀

/-- The presentation of the lift with normalized endpoint factors. -/
def G₀ : GridPresentation (copyTable B I.L.E I.L.E' I.w I.w') :=
  I.G.rescale ((((I.L.t I.x₀ * I.L.t' I.y₀ : ℝ) : ℂ))⁻¹)
    (inv_ne_zero (by exact_mod_cast (mul_pos (I.L.t_pos _) (I.L.t'_pos _)).ne')) (by
      intro i j
      have h := copyTable_normFactor B I.L.E I.L.E' I.L.t I.L.t' I.L.t_pos I.L.t'_pos
        I.x₀ I.y₀ i j
      have hc : (((I.L.t I.x₀ * I.L.t' I.y₀ : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (mul_pos (I.L.t_pos _) (I.L.t'_pos _)).ne'
      change copyTable B I.L.E I.L.E' I.w I.w' i j =
        _ * copyTable B I.L.E I.L.E' (fun x => (I.L.t x : ℂ)) (fun y => (I.L.t' y : ℂ)) i j
      rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rfl)

/-- The map `J`. -/
abbrev J : ℂ → ℂ := transport I.T.π I.T.γ

theorem hw (x : Fin l) : IsPurified I.T.π (I.w x) :=
  isPurified_normFactor I.T.positive I.T.purified I.live I.hr I.pass.2.1 I.L.t_pos I.L.t_norm
    I.x₀ x

theorem hw' (y : Fin r) : IsPurified I.T.π (I.w' y) :=
  isPurified_normFactor (B := transposeTable B) I.T.positive (fun y x => I.T.purified x y)
    (fun y x => I.live x y) I.hl I.pass.2.2 I.L.t'_pos I.L.t'_norm I.y₀ y

theorem w_ne_zero (x : Fin l) : I.w x ≠ 0 := normFactor_ne_zero I.L.t_pos _ _

theorem w'_ne_zero (y : Fin r) : I.w' y ≠ 0 := normFactor_ne_zero I.L.t'_pos _ _

theorem w_eq (x : Fin l) : I.w x = ((Real.sqrt (rowLevel B I.x₀ / rowLevel B x) : ℝ) : ℂ) := by
  unfold w normFactor
  rw [endpoint_ratio I.live I.hr I.L.t I.L.t_pos I.L.t_norm x I.x₀]

theorem w'_eq (y : Fin r) : I.w' y =
    ((Real.sqrt (rowLevel (transposeTable B) I.y₀ / rowLevel (transposeTable B) y) : ℝ) : ℂ) := by
  unfold w' normFactor
  rw [endpoint_ratio (A := transposeTable B) (fun y x => I.live x y) I.hl I.L.t' I.L.t'_pos
    I.L.t'_norm y I.y₀]

theorem w_level {x x' : Fin l} (h : rowLevel B x = rowLevel B x') : I.w x = I.w x' := by
  rw [I.w_eq, I.w_eq, h]

theorem w'_level {y y' : Fin r} (h : rowLevel (transposeTable B) y =
      rowLevel (transposeTable B) y') :
    I.w' y = I.w' y' := by
  rw [I.w'_eq, I.w'_eq, h]

theorem hn : 0 < I.L.n := by
  obtain ⟨j, -⟩ := I.L.onto' I.y₀
  exact Fin.pos j

theorem hm : 0 < I.L.m := by
  obtain ⟨i, -⟩ := I.L.onto I.x₀
  exact Fin.pos i

/-- The transposed presentation of the normalized lift. -/
def G₀t : GridPresentation (copyTable (transposeTable B) I.L.E' I.L.E I.w' I.w) :=
  presentationOfEq (copyTable_transpose B I.L.E I.L.E' I.w I.w') I.G₀.transpose

/-- Section 47 on the rows. -/
theorem rowLevel_mul (x x' : Fin l) :
    rowLevel B' x * ‖I.J (I.w x)‖ ^ 2 = rowLevel B' x' * ‖I.J (I.w x')‖ ^ 2 :=
  transportedLevel_mul_eq I.T I.L.onto I.L.onto' I.G₀ I.hw I.hw' I.w_ne_zero I.w'_ne_zero
    I.pass.2.2 (fun _ _ h => I.w'_level h) x x'

/-- Section 47 on the columns. -/
theorem colLevel_mul (y y' : Fin r) :
    rowLevel (transposeTable B') y * ‖I.J (I.w' y)‖ ^ 2 =
      rowLevel (transposeTable B') y' * ‖I.J (I.w' y')‖ ^ 2 :=
  transportedLevel_mul_eq I.T.transpose I.L.onto' I.L.onto I.G₀t I.hw' I.hw I.w'_ne_zero
    I.w_ne_zero I.pass.2.1 (fun _ _ h => I.w_level h) y y'

/-- The positive ratio `t'_x / |J(w_x)|`, the same for all rows. -/
def α : ℝ := I.L'.t I.x₀ / ‖I.J (I.w I.x₀)‖

/-- The positive ratio `t''_y / |J(w'_y)|`, the same for all columns. -/
def α' : ℝ := I.L'.t' I.y₀ / ‖I.J (I.w' I.y₀)‖

theorem norm_J_w_pos (x : Fin l) : 0 < ‖I.J (I.w x)‖ :=
  norm_pos_iff.mpr (transport_ne_zero I.T.injective I.T.positive (I.hw x))

theorem norm_J_w'_pos (y : Fin r) : 0 < ‖I.J (I.w' y)‖ :=
  norm_pos_iff.mpr (transport_ne_zero I.T.injective I.T.positive (I.hw' y))

theorem ratio_const_of {t : Fin l → ℝ} (pos : ∀ x, 0 < t x) {ℓ b : Fin l → ℝ}
    (hℓ : ∀ x, 0 < ℓ x) (hb : ∀ x, 0 < b x) (norm : ∀ x x', t x ^ 2 * ℓ x = t x' ^ 2 * ℓ x')
    (lev : ∀ x x', ℓ x * b x ^ 2 = ℓ x' * b x' ^ 2) (x x' : Fin l) :
    t x / b x = t x' / b x' := by
  have sq : (t x / b x) ^ 2 = (t x' / b x') ^ 2 := by
    have h1 := norm x x'
    have h2 := lev x x'
    have := hℓ x; have := hℓ x'; have := hb x; have := hb x'
    rw [div_pow, div_pow, div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [h1, h2]
  have p1 : 0 ≤ t x / b x := (div_pos (pos x) (hb x)).le
  have p2 : 0 ≤ t x' / b x' := (div_pos (pos x') (hb x')).le
  nlinarith [sq_nonneg (t x / b x - t x' / b x'), sq_nonneg (t x / b x + t x' / b x')]

theorem t_div (x : Fin l) : I.L'.t x / ‖I.J (I.w x)‖ = I.α :=
  ratio_const_of I.L'.t_pos (rowLevel_pos I.T.ne_zero I.hr) I.norm_J_w_pos I.L'.t_norm
    I.rowLevel_mul x I.x₀

theorem t'_div (y : Fin r) : I.L'.t' y / ‖I.J (I.w' y)‖ = I.α' :=
  ratio_const_of I.L'.t'_pos (rowLevel_pos (A := transposeTable B') (fun y x => I.T.ne_zero x y)
    I.hl) I.norm_J_w'_pos I.L'.t'_norm I.colLevel_mul y I.y₀

theorem α_pos : 0 < I.α := div_pos (I.L'.t_pos _) (I.norm_J_w_pos _)

theorem α'_pos : 0 < I.α' := div_pos (I.L'.t'_pos _) (I.norm_J_w'_pos _)

/-- The phase `ε_x` of `J(w_x)`. -/
def ε (x : Fin l) : ℂ := I.J (I.w x) / (‖I.J (I.w x)‖ : ℂ)

/-- The phase `ε'_y` of `J(w'_y)`. -/
def ε' (y : Fin r) : ℂ := I.J (I.w' y) / (‖I.J (I.w' y)‖ : ℂ)

theorem ε_torsion (x : Fin l) : IsOfFinOrder (I.ε x) := I.T.phase_isOfFinOrder (I.hw x)

theorem ε'_torsion (y : Fin r) : IsOfFinOrder (I.ε' y) := I.T.phase_isOfFinOrder (I.hw' y)

/-- The copy of a row colour. -/
abbrev ι : Fin l → Fin I.L.m := Function.surjInv I.L.onto

/-- The copy of a column colour. -/
abbrev ι' : Fin r → Fin I.L.n := Function.surjInv I.L.onto'

/-- The endpoint factor of the second lift against the image of the first. -/
theorem t_eq (x : Fin l) : (I.L'.t x : ℂ) / I.J (I.w x) = (I.α : ℂ) / I.ε x := by
  have hb := I.norm_J_w_pos x
  have hJ : I.J (I.w x) ≠ 0 := transport_ne_zero I.T.injective I.T.positive (I.hw x)
  have h := I.t_div x
  unfold ε
  rw [← h]
  have hb' : (‖I.J (I.w x)‖ : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp

theorem t'_eq (y : Fin r) : (I.L'.t' y : ℂ) / I.J (I.w' y) = (I.α' : ℂ) / I.ε' y := by
  have hb := I.norm_J_w'_pos y
  have hJ : I.J (I.w' y) ≠ 0 := transport_ne_zero I.T.injective I.T.positive (I.hw' y)
  have h := I.t'_div y
  unfold ε'
  rw [← h]
  have hb' : (‖I.J (I.w' y)‖ : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp

/-! ### Labels, scale, parameters -/

theorem copy_core (i : Fin I.L.m) : I.G₀.leftCore (I.ι (I.L.E i)) = I.G₀.leftCore i ∧
    I.G₀.leftWord (I.ι (I.L.E i)) = I.G₀.leftWord i :=
  let h := copy_labels B I.L.E I.L.E' I.w I.w' I.G₀ I.hn (i := I.ι (I.L.E i)) (i' := i)
    (Function.surjInv_eq I.L.onto _)
  ⟨h.1, h.2.1⟩

theorem copy_core' (j : Fin I.L.n) : I.G₀.rightCore (I.ι' (I.L.E' j)) = I.G₀.rightCore j ∧
    I.G₀.rightWord (I.ι' (I.L.E' j)) = I.G₀.rightWord j :=
  let h := copy_labels (transposeTable B) I.L.E' I.L.E I.w' I.w I.G₀t I.hm
    (i := I.ι' (I.L.E' j)) (i' := j) (Function.surjInv_eq I.L.onto' _)
  ⟨h.1, h.2.1⟩

theorem left_onto (a : I.G₀.Core) (s : I.G₀.Axis → Bool) :
    ∃ i, I.G₀.leftCore (I.ι (I.L'.E i)) = a ∧ I.G₀.leftWord (I.ι (I.L'.E i)) = s := by
  obtain ⟨i₀, h1, h2⟩ := I.G₀.left_onto a s
  obtain ⟨i, hi⟩ := I.L'.onto (I.L.E i₀)
  refine ⟨i, ?_, ?_⟩
  · rw [hi, (I.copy_core i₀).1, h1]
  · rw [hi, (I.copy_core i₀).2, h2]

theorem right_onto (b : I.G₀.Core) (u : I.G₀.Axis → Bool) :
    ∃ j, I.G₀.rightCore (I.ι' (I.L'.E' j)) = b ∧ I.G₀.rightWord (I.ι' (I.L'.E' j)) = u := by
  obtain ⟨j₀, h1, h2⟩ := I.G₀.right_onto b u
  obtain ⟨j, hj⟩ := I.L'.onto' (I.L.E' j₀)
  refine ⟨j, ?_, ?_⟩
  · rw [hj, (I.copy_core' j₀).1, h1]
  · rw [hj, (I.copy_core' j₀).2, h2]

theorem hD (i : Fin I.L.m) (j : Fin I.L.n) :
    IsPurified I.T.π (copyTable B I.L.E I.L.E' I.w I.w' i j) :=
  isPurified_copyTable B I.L.E I.L.E' I.w I.w' I.T.purified I.hw I.hw' i j

theorem scale_purified : IsPurified I.T.π I.G₀.scale :=
  isPurified_scale B I.L.E I.L.E' I.w I.w' I.G₀ I.T.positive I.hm I.hD

theorem axis_purified (ν : I.G₀.Axis) : IsPurified I.T.π (I.G₀.axis ν) :=
  isPurified_axis B I.L.E I.L.E' I.w I.w' I.G₀ I.T.positive I.hm I.hD ν

/-- The scale of the transported presentation. -/
def scale : ℂ := I.J I.G₀.scale * I.α * I.α'

theorem scale_ne_zero : I.scale ≠ 0 :=
  mul_ne_zero (mul_ne_zero (transport_ne_zero I.T.injective I.T.positive I.scale_purified)
    (by exact_mod_cast I.α_pos.ne')) (by exact_mod_cast I.α'_pos.ne')

theorem ε_ne_zero (x : Fin l) : I.ε x ≠ 0 :=
  norm_div_norm_ne_zero (transport_ne_zero I.T.injective I.T.positive (I.hw x))

theorem ε'_ne_zero (y : Fin r) : I.ε' y ≠ 0 :=
  norm_div_norm_ne_zero (transport_ne_zero I.T.injective I.T.positive (I.hw' y))

theorem div_torsion {a b : ℂ} (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) :
    IsOfFinOrder (a / b) := by
  have hb' : IsOfFinOrder b⁻¹ := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hpow, inv_one]⟩
  rw [div_eq_mul_inv]
  exact (Commute.all _ _).isOfFinOrder_mul ha hb'

/-- Section 47: the entries of the second lift in presentation
form. -/
theorem entry (i : Fin I.L'.m) (j : Fin I.L'.n) :
    I.L'.table i j = I.scale * (I.G₀.leftPhase (I.ι (I.L'.E i)) / I.ε (I.L'.E i)) *
      (I.G₀.rightPhase (I.ι' (I.L'.E' j)) / I.ε' (I.L'.E' j)) *
      I.G₀.core (I.G₀.leftCore (I.ι (I.L'.E i))) (I.G₀.rightCore (I.ι' (I.L'.E' j))) *
      wordFactor (fun ν => I.J (I.G₀.axis ν)) (I.G₀.leftWord (I.ι (I.L'.E i)))
        (I.G₀.rightWord (I.ι' (I.L'.E' j))) := by
  set x := I.L'.E i
  set y := I.L'.E' j
  have e := transport_entry (γ := I.T.γ) B I.L.E I.L.E' I.w I.w' I.G₀ I.T.injective
    I.T.positive I.L.onto I.L.onto' I.T.purified I.hw I.hw' x y
  rw [I.T.entry] at e
  have hJ : I.J (I.w x) ≠ 0 := transport_ne_zero I.T.injective I.T.positive (I.hw x)
  have hJ' : I.J (I.w' y) ≠ 0 := transport_ne_zero I.T.injective I.T.positive (I.hw' y)
  have ht : (I.L'.t x : ℂ) = I.α / I.ε x * I.J (I.w x) := by
    rw [← I.t_eq x, div_mul_cancel₀ _ hJ]
  have ht' : (I.L'.t' y : ℂ) = I.α' / I.ε' y * I.J (I.w' y) := by
    rw [← I.t'_eq y, div_mul_cancel₀ _ hJ']
  have h1 := I.ε_ne_zero x
  have h2 := I.ε'_ne_zero y
  change B' x y * (I.L'.t x : ℂ) * (I.L'.t' y : ℂ) = _
  rw [e, ht, ht']
  unfold scale
  field_simp

/-! ### Moments -/

open Classical in
/-- Moments of labels pulled back along a copy map: each colour counts with
the number of its copies. -/
theorem labelMoment_comp {m' : ℕ} {C Ax : Type} [DecidableEq C] [Fintype Ax] [DecidableEq Ax]
    (E : Fin m' → Fin l) (lab : Fin l → C) (wd : Fin l → Ax → Bool) (θ : Fin l → ℂ)
    (a : C) (s : Ax → Bool) (d : ℕ) :
    labelMoment (fun i => lab (E i)) (fun i => wd (E i)) (fun i => θ (E i)) a s d =
      ∑ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) *
        (if lab x = a ∧ wd x = s then θ x ^ d else 0) := by
  unfold labelMoment
  beta_reduce
  rw [← Finset.sum_fiberwise_of_maps_to (g := E) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul]
  congr

include I in
theorem level'_of_level {x x' : Fin l} (h : rowLevel B x = rowLevel B x') :
    rowLevel B' x = rowLevel B' x' := by
  have e := I.rowLevel_mul x x'
  rw [I.w_level h] at e
  have hb := I.norm_J_w_pos x'
  exact mul_right_cancel₀ (pow_ne_zero 2 hb.ne') e

include I in
theorem colLevel'_of_level {y y' : Fin r}
    (h : rowLevel (transposeTable B) y = rowLevel (transposeTable B) y') :
    rowLevel (transposeTable B') y = rowLevel (transposeTable B') y' := by
  have e := I.colLevel_mul y y'
  rw [I.w'_level h] at e
  have hb := I.norm_J_w'_pos y'
  exact mul_right_cancel₀ (pow_ne_zero 2 hb.ne') e

/-- The row weight `(c' l'_x)^{k'} ε_x^{-d}` as a function of the level of `B`. -/
def rowWeight (d : ℕ) : ℝ → ℂ :=
  levelFn B (fun x => ((I.L'.c * rowLevel B' x : ℝ) : ℂ) ^ I.L'.k * (I.ε x)⁻¹ ^ d)

/-- The column weight as a function of the column level of `B`. -/
def colWeight (d : ℕ) : ℝ → ℂ :=
  levelFn (transposeTable B)
    (fun y => ((I.L'.c' * rowLevel (transposeTable B') y : ℝ) : ℂ) ^ I.L'.k * (I.ε' y)⁻¹ ^ d)

theorem rowWeight_eq (d : ℕ) (x : Fin l) : I.rowWeight d (rowLevel B x) =
    ((I.L'.c * rowLevel B' x : ℝ) : ℂ) ^ I.L'.k * (I.ε x)⁻¹ ^ d :=
  levelFn_eq (fun x x' h => by
    simp only [I.level'_of_level h, ε, I.w_level h]) x

theorem colWeight_eq (d : ℕ) (y : Fin r) : I.colWeight d (rowLevel (transposeTable B) y) =
    ((I.L'.c' * rowLevel (transposeTable B') y : ℝ) : ℂ) ^ I.L'.k * (I.ε' y)⁻¹ ^ d :=
  levelFn_eq (fun y y' h => by
    simp only [I.colLevel'_of_level h, ε', I.w'_level h]) y

/-- The factor `ρ(d)` of the row moments. -/
def rowFactor (d : ℕ) : ℂ :=
  Classical.choose (exists_weightedRatio B I.pass.2.1 I.L.k I.L.power.2.1 I.L.c I.L.c_pos
    (I.rowWeight d) d)

/-- The factor `ρ'(d)` of the column moments. -/
def colFactor (d : ℕ) : ℂ :=
  Classical.choose (exists_weightedRatio (transposeTable B) I.pass.2.2 I.L.k I.L.power.2.2
    I.L.c' I.L.c'_pos (I.colWeight d) d)

/-- The row moments of the transported presentation are `ρ(d)` times those
of the given one. -/
theorem leftMoment_eq (a : I.G₀.Core) (s : I.G₀.Axis → Bool) (d : ℕ) :
    labelMoment (fun i => I.G₀.leftCore (I.ι (I.L'.E i))) (fun i => I.G₀.leftWord (I.ι (I.L'.E i)))
        (fun i => I.G₀.leftPhase (I.ι (I.L'.E i)) / I.ε (I.L'.E i)) a s d =
      I.rowFactor d * labelMoment I.G₀.leftCore I.G₀.leftWord I.G₀.leftPhase a s d := by
  classical
  have ratio := Classical.choose_spec (exists_weightedRatio B I.pass.2.1 I.L.k I.L.power.2.1
    I.L.c I.L.c_pos (I.rowWeight d) d)
  have h := weightedMoment_eq B I.L.E I.L.E' I.w I.w' I.G₀ I.hr I.hn I.live I.L.onto I.L.onto'
    (fun x => I.L.t x / I.L.t I.x₀) (fun x => div_pos (I.L.t_pos x) (I.L.t_pos _))
    (fun _ => rfl) I.L.k I.L.c I.L.mult (I.rowWeight d) d (I.rowFactor d) ratio a s
  rw [labelMoment_comp I.L'.E (fun x => I.G₀.leftCore (I.ι x)) (fun x => I.G₀.leftWord (I.ι x))
    (fun x => I.G₀.leftPhase (I.ι x) / I.ε x), ← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [I.L'.mult x, I.rowWeight_eq d x]
  split_ifs
  · rw [div_pow, div_eq_mul_inv, inv_pow]; ring
  · ring

/-- The column moments of the transported presentation are `ρ'(d)` times
those of the given one. -/
theorem rightMoment_eq (b : I.G₀.Core) (u : I.G₀.Axis → Bool) (d : ℕ) :
    labelMoment (fun j => I.G₀.rightCore (I.ι' (I.L'.E' j)))
        (fun j => I.G₀.rightWord (I.ι' (I.L'.E' j)))
        (fun j => I.G₀.rightPhase (I.ι' (I.L'.E' j)) / I.ε' (I.L'.E' j)) b u d =
      I.colFactor d * labelMoment I.G₀.rightCore I.G₀.rightWord I.G₀.rightPhase b u d := by
  classical
  have ratio := Classical.choose_spec (exists_weightedRatio (transposeTable B) I.pass.2.2 I.L.k
    I.L.power.2.2 I.L.c' I.L.c'_pos (I.colWeight d) d)
  have h := weightedMoment_eq (transposeTable B) I.L.E' I.L.E I.w' I.w I.G₀t I.hl I.hm
    (fun y x => I.live x y) I.L.onto' I.L.onto
    (fun y => I.L.t' y / I.L.t' I.y₀) (fun y => div_pos (I.L.t'_pos y) (I.L.t'_pos _))
    (fun _ => rfl) I.L.k I.L.c' I.L.mult' (I.colWeight d) d (I.colFactor d) ratio b u
  rw [labelMoment_comp I.L'.E' (fun y => I.G₀.rightCore (I.ι' y))
    (fun y => I.G₀.rightWord (I.ι' y)) (fun y => I.G₀.rightPhase (I.ι' y) / I.ε' y)]
  have h' : (∑ y, if I.G₀.rightCore (I.ι' y) = b ∧ I.G₀.rightWord (I.ι' y) = u then
      I.G₀.rightPhase (I.ι' y) ^ d * I.colWeight d (rowLevel (transposeTable B) y) else 0) =
      I.colFactor d * labelMoment I.G₀.rightCore I.G₀.rightWord I.G₀.rightPhase b u d := h
  rw [← h']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [I.L'.mult' y, I.colWeight_eq d y]
  split_ifs
  · rw [div_pow, div_eq_mul_inv, inv_pow]; ring
  · ring

theorem momentLaw_of_ratio {n' : ℕ} {C Ax : Type} [Fintype Ax] (core : Fin n' → C)
    (word : Fin n' → Ax → Bool) (θ : Fin n' → ℂ) {n'' : ℕ}
    {core'' : Fin n'' → C} {word'' : Fin n'' → Ax → Bool} {θ'' : Fin n'' → ℂ} (ρ : ℕ → ℂ)
    (law : MomentLaw core word θ)
    (h : ∀ a s d, labelMoment core'' word'' θ'' a s d = ρ d * labelMoment core word θ a s d) :
    MomentLaw core'' word'' θ'' := by
  intro d
  obtain ⟨b, hb⟩ := law d
  refine ⟨b, fun a s => ?_⟩
  rw [h, h, hb]
  ring

/-! ### The presentation -/

/-- **The transported presentation** of the second lift (Section 47). -/
def presentation : GridPresentation I.L'.table where
  Core := I.G₀.Core
  Axis := I.G₀.Axis
  leftCore := fun i => I.G₀.leftCore (I.ι (I.L'.E i))
  leftWord := fun i => I.G₀.leftWord (I.ι (I.L'.E i))
  rightCore := fun j => I.G₀.rightCore (I.ι' (I.L'.E' j))
  rightWord := fun j => I.G₀.rightWord (I.ι' (I.L'.E' j))
  left_onto := I.left_onto
  right_onto := I.right_onto
  scale := I.scale
  scale_ne_zero := I.scale_ne_zero
  leftPhase := fun i => I.G₀.leftPhase (I.ι (I.L'.E i)) / I.ε (I.L'.E i)
  rightPhase := fun j => I.G₀.rightPhase (I.ι' (I.L'.E' j)) / I.ε' (I.L'.E' j)
  leftPhase_torsion := fun i => div_torsion (I.G₀.leftPhase_torsion _) (I.ε_torsion _)
  rightPhase_torsion := fun j => div_torsion (I.G₀.rightPhase_torsion _) (I.ε'_torsion _)
  core := I.G₀.core
  core_torsion := I.G₀.core_torsion
  hadamard := I.G₀.hadamard
  axis := fun ν => I.J (I.G₀.axis ν)
  axis_ne_zero := fun ν => transport_ne_zero I.T.injective I.T.positive (I.axis_purified ν)
  axis_ne_one := fun ν => I.T.transport_ne_of_norm_one (I.axis_purified ν) (by simp)
    (I.G₀.axis_ne_one ν)
  axis_ne_neg_one := fun ν => I.T.transport_ne_of_norm_one (I.axis_purified ν) (by simp)
    (I.G₀.axis_ne_neg_one ν)
  entry := I.entry
  leftMoment := momentLaw_of_ratio _ _ _ I.rowFactor I.G₀.leftMoment
    I.leftMoment_eq
  rightMoment := momentLaw_of_ratio _ _ _ I.colFactor
    I.G₀.rightMoment I.rightMoment_eq

theorem presentation_reduced (h : I.G.Reduced) : I.presentation.Reduced := fun ν =>
  ⟨I.T.transport_ne_of_norm_one (I.axis_purified ν) (by simp) (h ν).1,
    I.T.transport_ne_of_norm_one (I.axis_purified ν) (by simp) (h ν).2⟩


end TransportInput

end SymPlGH.Paper.Choices
