module

public import SymPlGH.Evaluation.Odd.Selection.LoopPairEigen

/-!
# The frame sums of the loops at a summand, from the frame operator of a grade (Lemma 15.17(b))

Let `A` be the algebra of a matching cut with block units `p_a` (`CentralBlocks`) and `L` a star subalgebra of the
matrices (the loops). For a grade `g`, a *Parseval family* of `L ∩ C_g` is a family `w_j` of elements of `L ∩ C_g` with
`x = Σ_j Tr(w_jᴴ x) w_j` for every `x ∈ L ∩ C_g`; its *frame operator* is `T = Σ_j w_jᴴ w_j`.

* `sum_star_mul_eq_of_parseval`: **the frame sum over an orthonormal basis of a subspace is a cut of any frame
  operator**: for an orthonormal family `u_k` spanning a space `U`, a Parseval family `w_j` of a space containing `U`,
  and a self-adjoint `q` with `u_k q = u_k` and `w_j q ∈ U`, `Σ_k u_kᴴ u_k = Σ_j (w_j q)ᴴ (w_j q)`;
* `loopFrame_sum_eq`: **at a summand `a` with a nonzero loop of grade `g`**, the frame sum `Σ_k u_kᴴ u_k` over any
  orthonormal basis of the loops `L_{ag}` is `p_a T p_a`, `T` the frame operator of a Parseval family of `L ∩ C_g`;
  so it does not depend on the basis;
* `loopFrame_sum_eq_smul`: **the frame law from the frame operators**: if `p_a T_g p_a = w⁻¹ p_a` at every summand
  with a nonzero loop of grade `g`, then both frame sums `Σ_k u_k u_kᴴ` and `Σ_k u_kᴴ u_k` over any orthonormal basis
  of a nonzero `L_{ag}` are `w⁻¹ p_a`;
* `blockCut_frameOp_eq`: **the cut of a frame operator by a live summand is the block unit** when the cut of `c T` by
  the block unit is `0` or the block unit (`blockCut_split_of_idem`: so it is when `c T` is idempotent and every
  idempotent of `L ∩ C_0` cut by a block unit is `0` or the block unit);
* `loopFrameLaw_of_frameOps`: the two combined: the frame law with the constant `c` at every live summand and grade.

Paper: Lemma 15.17(b), Section 15.12, Step 4 (the sum of `x† x` over an orthonormal basis of the loops of a grade at a
summand is one positive number times the summand).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.Evaluation.Odd.Selection
open scoped ComplexOrder

section Frames

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A Parseval family of a space of matrices** for the trace form: elements of the space that expand every element
of it, `x = Σ_j Tr(w_jᴴ x) w_j`. -/
def IsParseval (W : Submodule ℂ (Matrix ι ι ℂ)) {κ : Type} [Fintype κ] (w : κ → Matrix ι ι ℂ) : Prop :=
  (∀ j, w j ∈ W) ∧ ∀ x ∈ W, ∑ j, ((w j)ᴴ * x).trace • w j = x

/-- **The frame operator of a family**: `Σ_j w_jᴴ w_j`. -/
def frameOp {κ : Type} [Fintype κ] (w : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ j, (w j)ᴴ * w j

/-- An orthonormal family expands every element of its span. -/
theorem expand_of_orthonormal {n : ℕ} (u : Fin n → Matrix ι ι ℂ)
    (hu : ∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0) {x : Matrix ι ι ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range u)) : ∑ k, ((u k)ᴴ * x).trace • u k = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    simp only [hu, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul t x _ hx =>
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]

/-- **The frame sum over an orthonormal basis is a cut of a frame operator**: for an orthonormal family `u_k`, a
family `w_j` expanding every `u_k`, and a self-adjoint `q` with `u_k q = u_k` and every `w_j q` in the span of the
`u_k`, `Σ_k u_kᴴ u_k = Σ_j (w_j q)ᴴ (w_j q)`. -/
theorem sum_star_mul_eq_of_parseval {n : ℕ} (u : Fin n → Matrix ι ι ℂ)
    (hu : ∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0) {κ : Type} [Fintype κ]
    (w : κ → Matrix ι ι ℂ) (hw : ∀ k, ∑ j, ((w j)ᴴ * u k).trace • w j = u k) (q : Matrix ι ι ℂ)
    (hq : qᴴ = q) (huq : ∀ k, u k * q = u k)
    (hwq : ∀ j, w j * q ∈ Submodule.span ℂ (Set.range u)) :
    ∑ k, (u k)ᴴ * u k = ∑ j, (w j * q)ᴴ * (w j * q) := by
  have hc : ∀ j k, star (((u k)ᴴ * (w j * q)).trace) = ((w j)ᴴ * u k).trace := by
    intro j k
    have e : ((u k)ᴴ * (w j * q)).trace = ((u k)ᴴ * w j).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      congr 1
      have := congrArg conjTranspose (huq k)
      rw [conjTranspose_mul, hq] at this
      rw [this]
    rw [e, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  symm
  calc ∑ j, (w j * q)ᴴ * (w j * q)
      = ∑ j, (∑ k, ((u k)ᴴ * (w j * q)).trace • u k)ᴴ * (w j * q) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [expand_of_orthonormal u hu (hwq j)]
    _ = ∑ j, ∑ k, ((w j)ᴴ * u k).trace • ((u k)ᴴ * (w j * q)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [conjTranspose_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_smul, hc, Matrix.smul_mul]
    _ = ∑ k, (u k)ᴴ * ((∑ j, ((w j)ᴴ * u k).trace • w j) * q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul]
    _ = ∑ k, (u k)ᴴ * u k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hw k, huq k]

end Frames

section Loops

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))

/-- **The loops of grade `g`**: `L ∩ C_g`, as a space. -/
def loopGrade (g : A.G) : Submodule ℂ (Matrix A.ι A.ι ℂ) := Subalgebra.toSubmodule L.toSubalgebra ⊓ A.part g

variable {Z L}

theorem mem_loopGrade {g : A.G} {x : Matrix A.ι A.ι ℂ} : x ∈ loopGrade L g ↔ x ∈ L ∧ x ∈ A.part g := Iff.rfl

/-- A nonzero loop of grade `g` at a summand forces `g` to fix the summand. -/
theorem move_eq_of_loopSpace_ne_bot {a : Fin Z.r} {g : A.G} (hg : LoopSystem.loopSpace Z L a g ≠ ⊥) :
    Z.move g a = a := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hg
  by_contra hne
  have e1 : x * Z.p a = Z.p (Z.move g a) * x := by
    rw [(A.split g).mul_eq_theta_mul (Z.central a) hx.1, Z.theta_eq]
  apply hx0
  rw [← hx.2.2.2, e1, ← hx.2.2.1, ← Matrix.mul_assoc, Z.orth hne, Matrix.zero_mul]

/-- **A loop of grade `g` cut by a summand fixed by `g` is a loop at the summand.** -/
theorem mul_block_mem_loopSpace (hblock : ∀ a, Z.p a ∈ L) {a : Fin Z.r} {g : A.G} (hmove : Z.move g a = a)
    {x : Matrix A.ι A.ι ℂ} (hx : x ∈ loopGrade L g) : x * Z.p a ∈ LoopSystem.loopSpace Z L a g := by
  have e1 : x * Z.p a = Z.p a * x := by
    rw [(A.split g).mul_eq_theta_mul (Z.central a) hx.2, Z.theta_eq, hmove]
  refine ⟨?_, MulMemClass.mul_mem hx.1 (hblock a), ?_, ?_⟩
  · have h := A.mul_mem hx.2 (Z.central a).1
    rwa [add_zero] at h
  · rw [e1, ← Matrix.mul_assoc, Z.idem]
  · rw [Matrix.mul_assoc, Z.idem]

/-- **The frame sum over an orthonormal basis of the loops at a live summand** (Step 4): for a Parseval family `w` of
`L ∩ C_g` and an orthonormal basis `u` of a nonzero `L_{ag}`, `Σ_k u_kᴴ u_k = Σ_j (w_j p_a)ᴴ (w_j p_a)`, which is
`p_a T p_a` for the frame operator `T` of `w`. -/
theorem loopFrame_sum_eq (hblock : ∀ a, Z.p a ∈ L) {g : A.G} {κ : Type} [Fintype κ] {w : κ → Matrix A.ι A.ι ℂ}
    (hw : IsParseval (loopGrade L g) w) {a : Fin Z.r} (hlive : LoopSystem.loopSpace Z L a g ≠ ⊥) {n : ℕ}
    (u : Fin n → Matrix A.ι A.ι ℂ) (hmem : ∀ k, u k ∈ LoopSystem.loopSpace Z L a g)
    (hu : ∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0)
    (hspan : Submodule.span ℂ (Set.range u) = LoopSystem.loopSpace Z L a g) :
    ∑ k, (u k)ᴴ * u k = Z.p a * frameOp w * Z.p a := by
  have hmove := move_eq_of_loopSpace_ne_bot hlive
  rw [sum_star_mul_eq_of_parseval u hu w (fun k => hw.2 _ ⟨(hmem k).2.1, (hmem k).1⟩) (Z.p a) (Z.herm a)
    (fun k => (hmem k).2.2.2) (fun j => hspan ▸ mul_block_mem_loopSpace hblock hmove (hw.1 j))]
  unfold frameOp
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_mul, Z.herm]
  simp only [Matrix.mul_assoc]

/-- **The frame law from the frame operators** (Step 4): if, for Parseval families `w g` of every `L ∩ C_g`,
`p_a T_g p_a = c⁻¹ p_a` at every summand `a` with a nonzero loop of grade `g`, then over any orthonormal basis of a
nonzero `L_{ag}` both frame sums are `c⁻¹ p_a`. -/
theorem loopFrame_sum_eq_smul (hblock : ∀ a, Z.p a ∈ L) (c : ℝ) {κ : A.G → Type} [∀ g, Fintype (κ g)]
    (w : ∀ g, κ g → Matrix A.ι A.ι ℂ) (hw : ∀ g, IsParseval (loopGrade L g) (w g))
    (hT : ∀ a g, LoopSystem.loopSpace Z L a g ≠ ⊥ → Z.p a * frameOp (w g) * Z.p a = ((c : ℂ)⁻¹) • Z.p a)
    (a : Fin Z.r) (g : A.G) (hlive : LoopSystem.loopSpace Z L a g ≠ ⊥) (n : ℕ) (u : Fin n → Matrix A.ι A.ι ℂ)
    (hmem : ∀ k, u k ∈ LoopSystem.loopSpace Z L a g)
    (hu : ∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0)
    (hspan : Submodule.span ℂ (Set.range u) = LoopSystem.loopSpace Z L a g) :
    ∑ k, u k * (u k)ᴴ = ((c : ℂ)⁻¹) • Z.p a ∧ ∑ k, (u k)ᴴ * u k = ((c : ℂ)⁻¹) • Z.p a := by
  refine ⟨?_, by rw [loopFrame_sum_eq hblock (hw g) hlive u hmem hu hspan, hT a g hlive]⟩
  have hlive' : LoopSystem.loopSpace Z L a (-g) ≠ ⊥ := LoopSystem.loopSpace_neg_ne_bot.mpr hlive
  have hmem' : ∀ k, (u k)ᴴ ∈ LoopSystem.loopSpace Z L a (-g) := fun k => LoopSystem.loopSpace_star_mem (hmem k)
  have hu' : ∀ k l, (((u k)ᴴ)ᴴ * (u l)ᴴ).trace = if k = l then 1 else 0 := by
    intro k l
    rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm, hu l k]
    by_cases h : k = l
    · simp [h]
    · simp [h, Ne.symm h]
  have hspan' : Submodule.span ℂ (Set.range fun k => (u k)ᴴ) = LoopSystem.loopSpace Z L a (-g) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hmem' k
    · intro x hx
      have hxs : xᴴ ∈ Submodule.span ℂ (Set.range u) := by
        rw [hspan]
        have h := LoopSystem.loopSpace_star_mem hx
        rwa [neg_neg] at h
      have e := expand_of_orthonormal u hu hxs
      have e' := congrArg conjTranspose e
      rw [conjTranspose_conjTranspose, conjTranspose_sum] at e'
      rw [← e']
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [conjTranspose_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h := loopFrame_sum_eq hblock (hw (-g)) hlive' (fun k => (u k)ᴴ) hmem' hu' hspan'
  simp only [conjTranspose_conjTranspose] at h
  rw [h, hT a (-g) hlive']

/-- The frame operator of a family of loops of grade `g` is a loop of grade zero. -/
theorem frameOp_mem {g : A.G} {κ : Type} [Fintype κ] {w : κ → Matrix A.ι A.ι ℂ} (hw : ∀ j, w j ∈ loopGrade L g) :
    frameOp w ∈ L ∧ frameOp w ∈ A.part 0 := by
  unfold frameOp
  refine ⟨sum_mem fun j _ => MulMemClass.mul_mem ?_ (hw j).1, Submodule.sum_mem _ fun j _ => ?_⟩
  · rw [← Matrix.star_eq_conjTranspose]
    exact star_mem (hw j).1
  have h := A.mul_mem (A.star_mem (hw j).2) (hw j).2
  rwa [neg_add_cancel] at h

/-- **The cut of a frame operator by a live summand is the block unit** (Step 4): let `T` be the frame operator of a
Parseval family `w` of `L ∩ C_g`, `c ≠ 0`, and let the cut of `c T` by the block unit `p_a` be `0` or `p_a`. Then at a
summand `a` with a nonzero loop of grade `g`, `p_a T p_a = c⁻¹ p_a`. -/
theorem blockCut_frameOp_eq {c : ℂ} (hc : c ≠ 0) {g : A.G} {κ : Type} [Fintype κ] {w : κ → Matrix A.ι A.ι ℂ}
    (hw : IsParseval (loopGrade L g) w) {a : Fin Z.r}
    (hsplit : Z.p a * (c • frameOp w) * Z.p a = 0 ∨ Z.p a * (c • frameOp w) * Z.p a = Z.p a)
    (hlive : LoopSystem.loopSpace Z L a g ≠ ⊥) :
    Z.p a * frameOp w * Z.p a = c⁻¹ • Z.p a := by
  rcases hsplit with h | h
  · exfalso
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hlive
    have h0 : Z.p a * frameOp w * Z.p a = 0 := by
      have h' : c • (Z.p a * frameOp w * Z.p a) = 0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul] at h
        exact h
      rcases smul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hc
      · exact h''
    have hsum : ∑ j, ((w j * Z.p a)ᴴ * (w j * Z.p a)).trace = 0 := by
      rw [← trace_sum]
      have e : ∑ j, (w j * Z.p a)ᴴ * (w j * Z.p a) = Z.p a * frameOp w * Z.p a := by
        unfold frameOp
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [conjTranspose_mul, Z.herm]
        simp only [Matrix.mul_assoc]
      rw [e, h0, trace_zero]
    have hj : ∀ j, w j * Z.p a = 0 := by
      intro j
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      have hnn : ∀ i, 0 ≤ ((w i * Z.p a)ᴴ * (w i * Z.p a)).trace :=
        fun i => (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum j (Finset.mem_univ j)
    apply hx0
    have ex := hw.2 x ⟨hx.2.1, hx.1⟩
    rw [← hx.2.2.2, ← ex, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.smul_mul, hj, smul_zero]
  · have h' : c • (Z.p a * frameOp w * Z.p a) = Z.p a := by
      rw [Matrix.mul_smul, Matrix.smul_mul] at h
      exact h
    have e : Z.p a * frameOp w * Z.p a = c⁻¹ • (c • (Z.p a * frameOp w * Z.p a)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e, h']

/-- **The cut of an idempotent loop of grade zero by a block unit**: the input `hsplit` of `blockCut_frameOp_eq` when
every idempotent of `L ∩ C_0` cut by a block unit is `0` or the block unit, and `c T` is idempotent. -/
theorem blockCut_split_of_idem
    (hmin : ∀ (a : Fin Z.r) (e : Matrix A.ι A.ι ℂ), e ∈ L → e ∈ A.part 0 → e * e = e →
      Z.p a * e * Z.p a = 0 ∨ Z.p a * e * Z.p a = Z.p a)
    (c : ℂ) {g : A.G} {κ : Type} [Fintype κ] {w : κ → Matrix A.ι A.ι ℂ} (hw : ∀ j, w j ∈ loopGrade L g)
    (hidem : (c • frameOp w) * (c • frameOp w) = c • frameOp w) (a : Fin Z.r) :
    Z.p a * (c • frameOp w) * Z.p a = 0 ∨ Z.p a * (c • frameOp w) * Z.p a = Z.p a := by
  have hT := frameOp_mem hw
  exact hmin a (c • frameOp w) (L.smul_mem hT.1 c) ((A.part 0).smul_mem c hT.2) hidem

/-- **The frame law at every live summand and grade** (Step 4): with Parseval families `w g` of every `L ∩ C_g` and one
positive `c` such that the cut of `c T_g` by every block unit `p_a` with a nonzero loop of grade `g` is `0` or `p_a`,
over any orthonormal basis `u` of a nonzero `L_{ag}`, `Σ_k u_k u_kᴴ = Σ_k u_kᴴ u_k = c⁻¹ p_a`. -/
theorem loopFrameLaw_of_frameOps (hblock : ∀ a, Z.p a ∈ L)
    {c : ℝ} (hc : 0 < c) {κ : A.G → Type} [∀ g, Fintype (κ g)]
    (w : ∀ g, κ g → Matrix A.ι A.ι ℂ) (hw : ∀ g, IsParseval (loopGrade L g) (w g))
    (hsplit : ∀ a g, LoopSystem.loopSpace Z L a g ≠ ⊥ →
      Z.p a * ((c : ℂ) • frameOp (w g)) * Z.p a = 0 ∨ Z.p a * ((c : ℂ) • frameOp (w g)) * Z.p a = Z.p a)
    (a : Fin Z.r) (g : A.G) (hlive : LoopSystem.loopSpace Z L a g ≠ ⊥) (n : ℕ) (u : Fin n → Matrix A.ι A.ι ℂ)
    (hmem : ∀ k, u k ∈ LoopSystem.loopSpace Z L a g)
    (hu : ∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0)
    (hspan : Submodule.span ℂ (Set.range u) = LoopSystem.loopSpace Z L a g) :
    ∑ k, u k * (u k)ᴴ = ((c : ℂ)⁻¹) • Z.p a ∧ ∑ k, (u k)ᴴ * u k = ((c : ℂ)⁻¹) • Z.p a :=
  loopFrame_sum_eq_smul hblock c w hw
    (fun a g hl => blockCut_frameOp_eq (by exact_mod_cast hc.ne') (hw g) (hsplit a g hl) hl)
    a g hlive n u hmem hu hspan

end Loops

end SymPlGH.Paper.Section15
