module

public import SymPlGH.Evaluation.Odd.Selection.LoopComparison

/-!
# Block units and loops from a loop algebra (Lemma 15.17)

`Z` is an actual even code with orthonormal points `p_i / √d_B`; the `p_i` are the block units of squared norm
`d_B`, acting on `S` as orthogonal projections; `z` is the block unit `p_(σ_g i)` of `Z` for a permutation `σ_g` of
`I`; `L_g` is the grade `g` and `L_(ig) = p_i L_g p_i` its diagonal cut in the opening, `L_i` their sum over `g`; on a
live diagonal `ν := √d_B μ` gives unitary maps `L_(ig) ⊗_(L_(i0)) L_(ih) → L_(i,g+h)`; the range `L` is a unital
adjoint-closed graded algebra, and the projection onto `L` is actual before any individual cut (Lemma 15.17).

Two constructors for a matching cut algebra `A`, the algebra `C` of the cut acting on `S`:

* `CentralBlocks.ofBlockUnits`: the family of block units of nonzero orthogonal self-adjoint
  idempotents `p_a` of the centre of the vacuum, summing to `1`, whose span is kept by the moves
  `θ_g` (Lemma 15.17).
* `LoopSystem.ofLoopAlgebra`: the loops `L_{ag} = p_a (L ∩ C_g) p_a` (`LoopSystem.loopSpace`) of a
  star subalgebra `L` of the matrices on `S` (the range of the loop projection of Lemma 15.17) that
  contains the block units and whose vacuum part lies in their span (`L ∩ C_0 ⊆ Z`). Then the
  coefficient algebras are `L_{a0} = ℂ p_a` (`loopSpace_zero_eq`), every nonzero loop is a positive
  multiple of a unitary of `p_a S` (`loopSpace_gram`, `loopUnit_spec`) and spans its `L_{ag}`
  (`loopSpace_eq_smul`); with a live set common to the blocks (Lemma 15.17) and the commutation
  scalars of Lemma 15.17 as inputs, the loops are a system of loops.

The ungraded loops are an instance: the commutant of the vacuum (`vacuumCommutant`) is a loop
algebra over the block units (`MatchingCutAlgebra.ungradedBlockUnits`), and its loops are those of
`Loops.lean` (`MatchingCutAlgebra.loopSpace_ungraded`, `MatchingCutAlgebra.ungradedLoopAlgebra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators ComplexOrder

namespace CentralBlocks

variable {A : MatchingCutAlgebra}
/-- The conjugation `θ` of a split sends zero to zero. -/
theorem theta_zero_of {g : A.G} (s : A.grading.Split g) : s.theta 0 = 0 := by
  simp only [Grading.Split.theta, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]

/-- The conjugation `θ` of a split is linear in scalars. -/
theorem theta_smul_of {g : A.G} (s : A.grading.Split g) (t : ℂ) (b : Matrix A.ι A.ι ℂ) :
    s.theta (t • b) = t • s.theta b := by
  simp only [Grading.Split.theta, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- **The block units of orthogonal central idempotents** (Lemma 15.17): nonzero orthogonal
self-adjoint idempotents of the centre of the vacuum, summing to `1`, whose span `Z` is kept by the
moves `θ_g`. -/
def ofBlockUnits {r : ℕ} (p : Fin r → Matrix A.ι A.ι ℂ) (central : ∀ a, A.grading.Central (p a))
    (herm : ∀ a, (p a)ᴴ = p a) (mul : ∀ a b, p a * p b = if a = b then p a else 0)
    (ne_zero : ∀ a, p a ≠ 0) (sum : ∑ a, p a = 1)
    (theta : ∀ g a, (A.split g).theta (p a) ∈ Submodule.span ℂ (Set.range p)) :
    CentralBlocks A where
  S := Submodule.span ℂ (Set.range p)
  S_central x hx := by
    change x ∈ Submodule.span ℂ (Set.range p) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact central a
    | zero => exact ⟨(A.part 0).zero_mem, fun c _ => by rw [Matrix.zero_mul, Matrix.mul_zero]⟩
    | add x y _ _ hx hy =>
      exact ⟨(A.part 0).add_mem hx.1 hy.1, fun c hc => by
        rw [Matrix.add_mul, Matrix.mul_add, hx.2 c hc, hy.2 c hc]⟩
    | smul t x _ hx =>
      exact ⟨(A.part 0).smul_mem t hx.1, fun c hc => by
        rw [Matrix.smul_mul, Matrix.mul_smul, hx.2 c hc]⟩
  theta_mem g x hx := by
    change x ∈ Submodule.span ℂ (Set.range p) at hx
    change (A.split g).theta x ∈ Submodule.span ℂ (Set.range p)
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact theta g a
    | zero => rw [theta_zero_of]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Grading.Split.theta_add]; exact Submodule.add_mem _ hx hy
    | smul t x _ hx => rw [theta_smul_of]; exact Submodule.smul_mem _ t hx
  r := r
  p := p
  p_mem a := Submodule.subset_span ⟨a, rfl⟩
  herm := herm
  mul := mul
  ne_zero := ne_zero
  sum := sum
  span x hx := by
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    exact ⟨t, ht.symm⟩


end CentralBlocks

namespace LoopSystem

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))

/-- **The loops of a loop algebra** `L`: `L_{ag} = p_a (L ∩ C_g) p_a`. -/
def loopSpace (a : Fin Z.r) (g : A.G) : Submodule ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {x | x ∈ A.part g ∧ x ∈ L ∧ Z.p a * x = x ∧ x * Z.p a = x}
  add_mem' {x y} hx hy := ⟨(A.part g).add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1,
    by rw [Matrix.mul_add, hx.2.2.1, hy.2.2.1], by rw [Matrix.add_mul, hx.2.2.2, hy.2.2.2]⟩
  zero_mem' := ⟨(A.part g).zero_mem, zero_mem L, Matrix.mul_zero _, Matrix.zero_mul _⟩
  smul_mem' t x hx := ⟨(A.part g).smul_mem t hx.1, L.smul_mem hx.2.1 t,
    by rw [Matrix.mul_smul, hx.2.2.1], by rw [Matrix.smul_mul, hx.2.2.2]⟩

variable {Z L}

/-- The product of loops of grades `g` and `h` at a block is a loop of grade `g + h`. -/
theorem loopSpace_mul_mem {a : Fin Z.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ loopSpace Z L a g) (hy : y ∈ loopSpace Z L a h) : x * y ∈ loopSpace Z L a (g + h) :=
  ⟨A.mul_mem hx.1 hy.1, MulMemClass.mul_mem hx.2.1 hy.2.1, by rw [← Matrix.mul_assoc, hx.2.2.1],
    by rw [Matrix.mul_assoc, hy.2.2.2]⟩

/-- The adjoint of a loop of grade `g` is a loop of grade `-g`. -/
theorem loopSpace_star_mem {a : Fin Z.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ loopSpace Z L a g) : xᴴ ∈ loopSpace Z L a (-g) := by
  refine ⟨A.star_mem hx.1, StarMemClass.star_mem hx.2.1, ?_, ?_⟩
  · calc Z.p a * xᴴ = (x * Z.p a)ᴴ := by rw [conjTranspose_mul, Z.herm]
      _ = xᴴ := by rw [hx.2.2.2]
  · calc xᴴ * Z.p a = (Z.p a * x)ᴴ := by rw [conjTranspose_mul, Z.herm]
      _ = xᴴ := by rw [hx.2.2.1]

/-- Each block unit is a loop of grade zero at its own block. -/
theorem block_mem_loopSpace (hblock : ∀ a, Z.p a ∈ L) (a : Fin Z.r) :
    Z.p a ∈ loopSpace Z L a 0 :=
  ⟨(Z.central a).1, hblock a, Z.idem a, Z.idem a⟩

/-- **(Lemma 15.17).** `L_{a0} = ℂ p_a` when the vacuum part of `L` lies in the span of the block
units. -/
theorem loopSpace_zero_eq (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) {a : Fin Z.r}
    {x : Matrix A.ι A.ι ℂ} (hx : x ∈ loopSpace Z L a 0) : ∃ t : ℂ, x = t • Z.p a := by
  obtain ⟨t, ht⟩ := Z.span x (hzero x hx.2.1 hx.1)
  refine ⟨t a, ?_⟩
  rw [← hx.2.2.1, ht, Finset.mul_sum, Finset.sum_eq_single a]
  · rw [Matrix.mul_smul, Z.idem]
  · intro b _ hb
    rw [Matrix.mul_smul, Z.orth (Ne.symm hb), smul_zero]
  · simp

/-- **(Lemma 15.17).** On a loop, `xᴴ x = x xᴴ = t p_a`, with `t > 0` for `x ≠ 0`. -/
theorem loopSpace_gram (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) {a : Fin Z.r} {g : A.G}
    {x : Matrix A.ι A.ι ℂ} (hx : x ∈ loopSpace Z L a g) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ xᴴ * x = (t : ℂ) • Z.p a ∧ x * xᴴ = (t : ℂ) • Z.p a := by
  have h1 : xᴴ * x ∈ loopSpace Z L a 0 := by
    have := loopSpace_mul_mem (loopSpace_star_mem hx) hx; rwa [neg_add_cancel] at this
  have h2 : x * xᴴ ∈ loopSpace Z L a 0 := by
    have := loopSpace_mul_mem hx (loopSpace_star_mem hx); rwa [add_neg_cancel] at this
  obtain ⟨t, ht⟩ := loopSpace_zero_eq hzero h1
  obtain ⟨t', ht'⟩ := loopSpace_zero_eq hzero h2
  have tz := Z.trace_pos a
  have tz0 : (Z.p a).trace ≠ 0 := tz.ne'
  have ett : t = t' := by
    have e : (xᴴ * x).trace = (x * xᴴ).trace := trace_mul_comm _ _
    rw [ht, ht', trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at e
    exact mul_right_cancel₀ tz0 e
  obtain ⟨hnn, him0⟩ := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self x).trace_nonneg
  have hre : (xᴴ * x).trace = (((xᴴ * x).trace).re : ℂ) := Complex.ext rfl (by simp [← him0])
  obtain ⟨tzre, tzim⟩ := Complex.pos_iff.mp tz
  have tval : t = (((xᴴ * x).trace).re / (Z.p a).trace.re : ℝ) := by
    have e : (xᴴ * x).trace = t * (Z.p a).trace := by rw [ht, trace_smul, smul_eq_mul]
    have hz : (Z.p a).trace = ((Z.p a).trace.re : ℂ) := Complex.ext rfl (by simp [← tzim])
    rw [hre, hz] at e
    push_cast
    rw [eq_div_iff (by exact_mod_cast tzre.ne' : ((Z.p a).trace.re : ℂ) ≠ 0), ← e]
  refine ⟨((xᴴ * x).trace).re / (Z.p a).trace.re, ?_, ?_, ?_⟩
  · refine div_pos (lt_of_le_of_ne hnn (Ne.symm ?_)) tzre
    intro h0
    apply hx0
    apply (trace_conjTranspose_mul_self_eq_zero_iff (A := x)).mp
    rw [hre, h0, Complex.ofReal_zero]
  · exact ht.trans (by rw [tval])
  · exact ht'.trans (by rw [← ett, tval])

/-- **(Lemma 15.17).** Every loop is a multiple of a nonzero loop of the same block and grade. -/
theorem loopSpace_eq_smul (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) {a : Fin Z.r} {g : A.G}
    {w x : Matrix A.ι A.ι ℂ} (hw : w ∈ loopSpace Z L a g) (hw0 : w ≠ 0)
    (hx : x ∈ loopSpace Z L a g) : ∃ s : ℂ, x = s • w := by
  obtain ⟨t, tpos, _, h2⟩ := loopSpace_gram hzero hw hw0
  have hwx : wᴴ * x ∈ loopSpace Z L a 0 := by
    have := loopSpace_mul_mem (loopSpace_star_mem hw) hx; rwa [neg_add_cancel] at this
  obtain ⟨s, hs⟩ := loopSpace_zero_eq hzero hwx
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast tpos.ne'
  refine ⟨s / t, ?_⟩
  have e : (t : ℂ) • x = s • w := by
    calc (t : ℂ) • x = ((t : ℂ) • Z.p a) * x := by rw [Matrix.smul_mul, hx.2.2.1]
      _ = w * (wᴴ * x) := by rw [← h2, Matrix.mul_assoc]
      _ = s • w := by rw [hs, Matrix.mul_smul, hw.2.2.2]
  calc x = (t : ℂ)⁻¹ • ((t : ℂ) • x) := by rw [smul_smul, inv_mul_cancel₀ t0, one_smul]
    _ = (s / t) • w := by rw [e, smul_smul, div_eq_inv_mul]

variable (Z L)

open Classical in
/-- The unitary loop `u_{ag}` of a loop algebra: a nonzero loop divided by the square root of its
Gram scalar, `0` if `L_{ag} = 0`. -/
def loopUnit (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) (a : Fin Z.r) (g : A.G) :
    Matrix A.ι A.ι ℂ :=
  if h : ∃ x ∈ loopSpace Z L a g, x ≠ 0 then
    (((Real.sqrt (Classical.choose
      (loopSpace_gram hzero h.choose_spec.1 h.choose_spec.2)))⁻¹ : ℝ) : ℂ) • h.choose
  else 0

variable {Z L}

/-- The loop unit of a block at grade `g` lies in the loop space. -/
theorem loopUnit_mem (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) (a : Fin Z.r) (g : A.G) :
    loopUnit Z L hzero a g ∈ loopSpace Z L a g := by
  by_cases h : ∃ x ∈ loopSpace Z L a g, x ≠ 0
  · simp only [loopUnit, h, ↓reduceDIte]
    exact Submodule.smul_mem _ _ h.choose_spec.1
  · simp only [loopUnit, h, ↓reduceDIte]
    exact Submodule.zero_mem _

/-- **(Lemma 15.17).** Where `L_{ag} ≠ 0`, `u_{ag}` is a unitary of `p_a S`. -/
theorem loopUnit_spec (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) {a : Fin Z.r} {g : A.G}
    (hne : loopSpace Z L a g ≠ ⊥) :
    (loopUnit Z L hzero a g)ᴴ * loopUnit Z L hzero a g = Z.p a ∧
      loopUnit Z L hzero a g * (loopUnit Z L hzero a g)ᴴ = Z.p a := by
  have h : ∃ x ∈ loopSpace Z L a g, x ≠ 0 := (Submodule.ne_bot_iff _).mp hne
  have ht := Classical.choose_spec (loopSpace_gram hzero h.choose_spec.1 h.choose_spec.2)
  set x := h.choose
  set t := Classical.choose (loopSpace_gram hzero h.choose_spec.1 h.choose_spec.2)
  have e : loopUnit Z L hzero a g = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • x := by
    simp only [loopUnit, h, ↓reduceDIte]; rfl
  have st : (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
    have : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt ht.1.le, inv_mul_cancel₀ ht.1.ne']
    exact_mod_cast this
  have star_c : star ((((Real.sqrt t)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  refine ⟨?_, ?_⟩
  · rw [e, conjTranspose_smul, star_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.2.1,
      smul_smul, st, one_smul]
  · rw [e, conjTranspose_smul, star_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht.2.2,
      smul_smul, st, one_smul]

/-- Every loop of a given block and grade is a scalar multiple of the loop unit there. -/
theorem loopSpace_eq_smul_loopUnit (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S) {a : Fin Z.r}
    {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ loopSpace Z L a g) :
    ∃ s : ℂ, x = s • loopUnit Z L hzero a g := by
  by_cases h : loopSpace Z L a g = ⊥
  · rw [h] at hx
    exact ⟨0, by rw [zero_smul]; exact (Submodule.mem_bot ℂ).mp hx⟩
  · have hu0 : loopUnit Z L hzero a g ≠ 0 := by
      intro h0
      have := (loopUnit_spec hzero h).1
      rw [h0, conjTranspose_zero, Matrix.zero_mul] at this
      exact Z.ne_zero a this.symm
    exact loopSpace_eq_smul hzero (loopUnit_mem hzero a g) hu0 hx

variable (Z L)

/-- **The loops of a loop algebra as a system of loops** (Lemma 15.17): `L` a star
subalgebra containing the block units with `L ∩ C_0` in their span, the live set
`{g : L_{ag} ≠ 0}` common to the blocks, and the commutation scalars of the loops. -/
def ofLoopAlgebra (hblock : ∀ a, Z.p a ∈ L) (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S)
    (hlive : ∀ a b g, loopSpace Z L a g ≠ ⊥ → loopSpace Z L b g ≠ ⊥)
    (hcomm : ∀ {a b : Fin Z.r} {g h : A.G} {x y x' y' : Matrix A.ι A.ι ℂ},
      x ∈ loopSpace Z L a g → y ∈ loopSpace Z L a h → x' ∈ loopSpace Z L b (-g) →
      y' ∈ loopSpace Z L b (-h) → x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 →
      ∃ β β' : ℂ, x * y = β • (y * x) ∧ y' * x' = β' • (x' * y') ∧ β * β' = 1) :
    LoopSystem Z where
  loop := loopSpace Z L
  left hx := hx.2.2.1
  right hx := hx.2.2.2
  part hx := hx.1
  mul_mem hx hy := loopSpace_mul_mem hx hy
  star_mem hx := loopSpace_star_mem hx
  unit_mem a := block_mem_loopSpace hblock a
  unit := loopUnit Z L hzero
  unit_in := loopUnit_mem hzero
  unit_spec h := loopUnit_spec hzero h
  eq_smul hx := loopSpace_eq_smul_loopUnit hzero hx
  live_iff a b g := ⟨hlive a b g, hlive b a g⟩
  commutation hx hy hx' hy' h1 h2 h3 h4 := hcomm hx hy hx' hy' h1 h2 h3 h4

end LoopSystem

/-! ### The ungraded loops from the commutant of the vacuum -/

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
