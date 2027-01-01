module

public import SymPlGH.Evaluation.Odd.Selection.LoopComparison
public import SymPlGH.Algebra.Super.Blocks
public import SymPlGH.Algebra.Super.Split

/-!
# The loops of the graded blocks (Lemma 15.17)

See Lemma 15.17.

In `ω` the passage of the vacuum through `C_g` is the super symmetry, so the crossed commutant of
`z_a C_g z_a` is its graded commutant of the vacuum `B` (`Algebra/Super`, `gradedCommutant` for
the parity of `S`): `gloop a g`, for the graded blocks `z_a` of `SuperBlocks.lean`. Then:

* `vacuumSub`: the vacuum as a graded `*`-subalgebra; the supercentral elements of `B` are its even
  central ones (`Blocks.mem_supercentre_iff`), the span of the graded blocks;
* `gloop_mul_mem`, `gloop_star_mem`, `gloop_unit_mem`: products, adjoints, `z_a ∈ L_{a0}`;
* `gloop_zero_eq`: `L_{a0} = ℂ z_a`;
* `gloop_gram`, `gloop_gram_pos`: `xᴴ x = x xᴴ = t z_a`, with `t > 0` for `x ≠ 0`;
* `gloop_eq_smul`: every `L_{ag}` is spanned by any of its nonzero elements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators ComplexOrder

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- The vacuum as a graded `*`-subalgebra for the parity of `S`. -/
def vacuumSub : GradedStarSub A.par where
  carrier := A.vacuum.toSubalgebra
  star_mem _ hx := by have := A.star_mem hx; rwa [neg_zero] at this
  graded_mem _ hx := A.part_γ hx

/-- The graded commutant of the vacuum. -/
abbrev gComm : Set (Matrix A.ι A.ι ℂ) := gradedCommutant A.par (A.vacuumSub.carrier : Set _)

variable {A}

/-- The vacuum subalgebra is the grade zero part. -/
theorem mem_vacuumSub {x : Matrix A.ι A.ι ℂ} : x ∈ A.vacuumSub.carrier ↔ x ∈ A.part 0 := Iff.rfl

/-- An element of grade zero in the graded commutant is even central. -/
theorem evenCentral_of_gComm {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part 0) (hc : x ∈ A.gComm) :
    A.EvenCentral x := by
  obtain ⟨-, he, hcomm⟩ := (mem_supercentre_iff (A := A.vacuumSub)).mp ⟨hx, hc⟩
  exact ⟨⟨hx, fun c hc => hcomm c hc⟩, he⟩

/-- Even central elements lie in the graded commutant. -/
theorem gComm_of_evenCentral {x : Matrix A.ι A.ι ℂ} (hx : A.EvenCentral x) : x ∈ A.gComm :=
  ((mem_supercentre_iff (A := A.vacuumSub)).mpr ⟨hx.1.1, hx.2, fun y hy => hx.1.2 y hy⟩).2

/-- The block unit `z_a` of a graded block. -/
abbrev z (a : Fin A.superBlocks.r) : Matrix A.ι A.ι ℂ := A.superBlocks.p a

variable (A)

/-- **The loops of a graded block**: the elements of `z_a C_g z_a` in the graded commutant of the
vacuum. -/
def gloop (a : Fin A.superBlocks.r) (g : A.G) : Submodule ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {x | x ∈ A.part g ∧ A.z a * x * A.z a = x ∧ x ∈ A.gComm}
  add_mem' {x y} hx hy := ⟨(A.part g).add_mem hx.1 hy.1, by rw [mul_add, add_mul, hx.2.1, hy.2.1],
    gC_add hx.2.2 hy.2.2⟩
  zero_mem' := ⟨(A.part g).zero_mem, by simp, by simpa using gC_smul (S := A.vacuumSub) gC_one 0⟩
  smul_mem' t x hx := ⟨(A.part g).smul_mem t hx.1, by
    rw [Matrix.mul_smul, Matrix.smul_mul, hx.2.1], gC_smul hx.2.2 t⟩

variable {A}

/-- Graded loops are fixed by their block projection on the left. -/
theorem gloop_left {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) : A.z a * x = x := by
  rw [← hx.2.1, ← mul_assoc, ← mul_assoc, A.superBlocks.idem]

/-- Graded loops are fixed by their block projection on the right. -/
theorem gloop_right {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) : x * A.z a = x := by
  rw [← hx.2.1, mul_assoc, A.superBlocks.idem]

/-- Graded loops multiply with grades adding. -/
theorem gloop_mul_mem {a : Fin A.superBlocks.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hy : y ∈ A.gloop a h) : x * y ∈ A.gloop a (g + h) :=
  ⟨A.mul_mem hx.1 hy.1, by rw [← mul_assoc, gloop_left hx, mul_assoc, gloop_right hy],
    gC_mul hx.2.2 hy.2.2⟩

/-- Adjoints of graded loops are graded loops of the negative grade. -/
theorem gloop_star_mem {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) : xᴴ ∈ A.gloop a (-g) :=
  ⟨A.star_mem hx.1, by
    have := congrArg conjTranspose hx.2.1
    simpa only [conjTranspose_mul, A.superBlocks.herm, mul_assoc] using this, gC_star hx.2.2⟩

/-- Each block projection is a graded loop of grade zero. -/
theorem gloop_unit_mem (a : Fin A.superBlocks.r) : A.z a ∈ A.gloop a 0 :=
  ⟨(A.superBlocks.central a).1, by rw [A.superBlocks.idem, A.superBlocks.idem],
    gComm_of_evenCentral (A.superBlocks.p_mem a)⟩

/-- **(Lemma 15.17).** `L_{a0} = ℂ z_a`. -/
theorem gloop_zero_eq {a : Fin A.superBlocks.r} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.gloop a 0) :
    ∃ t : ℂ, x = t • A.z a := by
  obtain ⟨t, ht⟩ := A.superBlocks.span x (evenCentral_of_gComm hx.1 hx.2.2)
  refine ⟨t a, ?_⟩
  rw [← hx.2.1, ht, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single a]
  · rw [Matrix.mul_smul, Matrix.smul_mul, A.superBlocks.idem, A.superBlocks.idem]
  · intro b _ hb
    rw [Matrix.mul_smul, A.superBlocks.orth (Ne.symm hb), smul_zero, zero_mul]
  · simp

/-- The trace of `xᴴ x` is real and nonnegative. -/
theorem trace_conjTranspose_mul_self_re (x : Matrix A.ι A.ι ℂ) :
    (xᴴ * x).trace = (((xᴴ * x).trace).re : ℂ) ∧ 0 ≤ ((xᴴ * x).trace).re := by
  have h := (posSemidef_conjTranspose_mul_self x).trace_nonneg
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h
  exact ⟨Complex.ext rfl (by simp [← him]), hre⟩

/-- **(Lemma 15.17).** `xᴴ x = x xᴴ = t z_a` on a loop, with `t > 0` for `x ≠ 0`. -/
theorem gloop_gram_pos {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ xᴴ * x = (t : ℂ) • A.z a ∧ x * xᴴ = (t : ℂ) • A.z a := by
  have h1 : xᴴ * x ∈ A.gloop a 0 := by
    have := gloop_mul_mem (gloop_star_mem hx) hx; rwa [neg_add_cancel] at this
  have h2 : x * xᴴ ∈ A.gloop a 0 := by
    have := gloop_mul_mem hx (gloop_star_mem hx); rwa [add_neg_cancel] at this
  obtain ⟨t, ht⟩ := gloop_zero_eq h1
  obtain ⟨t', ht'⟩ := gloop_zero_eq h2
  have tz := A.superBlocks.trace_pos a
  have tz0 : (A.z a).trace ≠ 0 := tz.ne'
  have ett : t = t' := by
    have e : (xᴴ * x).trace = (x * xᴴ).trace := trace_mul_comm _ _
    rw [ht, ht', trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at e
    exact mul_right_cancel₀ tz0 e
  obtain ⟨hre, hnn⟩ := trace_conjTranspose_mul_self_re x
  obtain ⟨tzre, tzim⟩ := Complex.pos_iff.mp tz
  have tval : t = (((xᴴ * x).trace).re / (A.z a).trace.re : ℝ) := by
    have e : (xᴴ * x).trace = t * (A.z a).trace := by rw [ht, trace_smul, smul_eq_mul]
    have hz : (A.z a).trace = ((A.z a).trace.re : ℂ) := Complex.ext rfl (by simp [← tzim])
    rw [hre, hz] at e
    push_cast
    rw [eq_div_iff (by exact_mod_cast tzre.ne' : ((A.z a).trace.re : ℂ) ≠ 0), ← e]
  refine ⟨((xᴴ * x).trace).re / (A.z a).trace.re, ?_, ?_, ?_⟩
  · refine div_pos (lt_of_le_of_ne hnn (Ne.symm ?_)) tzre
    intro h0
    apply hx0
    apply (trace_conjTranspose_mul_self_eq_zero_iff (A := x)).mp
    rw [hre, h0, Complex.ofReal_zero]
  · exact ht.trans (by rw [tval])
  · exact ht'.trans (by rw [← ett, tval])

/-- **(Lemma 15.17).** Every loop is a multiple of a nonzero loop of the same block and grade. -/
theorem gloop_eq_smul {a : Fin A.superBlocks.r} {g : A.G} {w x : Matrix A.ι A.ι ℂ}
    (hw : w ∈ A.gloop a g) (hw0 : w ≠ 0) (hx : x ∈ A.gloop a g) : ∃ s : ℂ, x = s • w := by
  obtain ⟨t, tpos, _, h2⟩ := gloop_gram_pos hw hw0
  have hwx : wᴴ * x ∈ A.gloop a 0 := by
    have := gloop_mul_mem (gloop_star_mem hw) hx; rwa [neg_add_cancel] at this
  obtain ⟨s, hs⟩ := gloop_zero_eq hwx
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast tpos.ne'
  refine ⟨s / t, ?_⟩
  have e : (t : ℂ) • x = s • w := by
    calc (t : ℂ) • x = ((t : ℂ) • A.z a) * x := by rw [Matrix.smul_mul, gloop_left hx]
      _ = w * (wᴴ * x) := by rw [← h2, Matrix.mul_assoc]
      _ = s • w := by rw [hs, Matrix.mul_smul, gloop_right hw]
  calc x = (t : ℂ)⁻¹ • ((t : ℂ) • x) := by rw [smul_smul, inv_mul_cancel₀ t0, one_smul]
    _ = (s / t) • w := by rw [e, smul_smul, div_eq_inv_mul]

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
