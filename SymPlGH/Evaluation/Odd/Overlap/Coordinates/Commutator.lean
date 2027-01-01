module

public import SymPlGH.Evaluation.Odd.Overlap.SymplecticSplit
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.StructureStatements
public import SymPlGH.Evaluation.Odd.Matching.TraceBasis
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.Matrix.Basis

/-!
# The commutator of a projective group basis

Theorem 15.22 and its proof: the commutator is an alternating bicharacter with zero
radical (the centre of a full matrix algebra is the scalars and the basis is independent); parity acts on
the basis by the character `g ↦ (-1)^{|u_g|}`, so by nondegeneracy the parity is `u_g` up to a phase for
one `g` of order dividing two.

For a projective group basis `u` of `M_n` with `|D| = n²` (`Structure.IsProjectiveBasis`):

* `comm g h`, with `u_g u_h = comm g h • u_h u_g` (`comm_spec`), is an alternating bicharacter
  (`alternating`) with zero radical (`nondegenerate`);
* `deg` is additive (`deg_add`);
* the grading operator is a nonzero multiple of `u_{g₀}` for an index `g₀` with `2 g₀ = 0`
  (`exists_grading_index`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}
  {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  {u : D → Matrix r r ℂ} {deg : D → ZMod 2}

/-- A unitary on a nonempty space is nonzero. -/
theorem ne_zero_of_unitary [Nonempty r] {X : Matrix r r ℂ} (h : Xᴴ * X = 1) : X ≠ 0 := by
  rintro rfl
  rw [Matrix.mul_zero] at h
  exact zero_ne_one h

/-- Products of unitaries are unitary. -/
theorem unitary_mul {X Y : Matrix r r ℂ} (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    (X * Y)ᴴ * (X * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul, hY]

/-- Scalars multiplying a nonzero matrix to the same result are equal. -/
theorem smul_cancel {c c' : ℂ} {X : Matrix r r ℂ} (hX : X ≠ 0) (h : c • X = c' • X) : c = c' := by
  have : (c - c') • X = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hX

variable (hb : Structure.IsProjectiveBasis par u deg)
include hb

/-- The product of two basis unitaries is unitary. -/
theorem mul_unitary (g h : D) : (u g * u h)ᴴ * (u g * u h) = 1 :=
  unitary_mul (hb.unitary g) (hb.unitary h)

/-- The basis elements are coisometries. -/
theorem unitary' (g : D) : u g * (u g)ᴴ = 1 := mul_eq_one_comm.mp (hb.unitary g)

/-- Any two basis unitaries commute up to a scalar. -/
theorem exists_comm [Nonempty r] (g h : D) : ∃ c : ℂ, u g * u h = c • (u h * u g) := by
  obtain ⟨c₁, h₁⟩ := hb.law g h
  obtain ⟨c₂, h₂⟩ := hb.law h g
  have hc₂ : c₂ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h₂
    exact ne_zero_of_unitary ((mul_unitary hb) h g) h₂
  refine ⟨c₁ * c₂⁻¹, ?_⟩
  rw [h₁, h₂, add_comm h g, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]

/-- The commutator scalar: `u_g u_h = comm g h • u_h u_g`. -/
def comm [Nonempty r] (g h : D) : ℂ := ((exists_comm hb) g h).choose

/-- Basis elements commute up to the commutator scalar. -/
theorem comm_spec [Nonempty r] (g h : D) : u g * u h = (comm hb) g h • (u h * u g) :=
  ((exists_comm hb) g h).choose_spec

/-- The scalar by which two basis unitaries commute is the commutator form. -/
theorem comm_unique [Nonempty r] {g h : D} {c : ℂ} (e : u g * u h = c • (u h * u g)) :
    c = (comm hb) g h :=
  smul_cancel (ne_zero_of_unitary ((mul_unitary hb) h g)) (e.symm.trans ((comm_spec hb) g h))

/-- The scalar of the product law of the basis is nonzero. -/
theorem law_ne_zero [Nonempty r] {g h : D} {c : ℂ} (e : u g * u h = c • u (g + h)) : c ≠ 0 := by
  rintro rfl
  rw [zero_smul] at e
  exact ne_zero_of_unitary ((mul_unitary hb) g h) e

/-- The commutator of a projective group basis is an alternating form
    (Theorem 15.22). -/
theorem alternating [Nonempty r] : AlternatingForm (comm hb) where
  left_add x x' y := by
    obtain ⟨c, hc⟩ := hb.law x x'
    have c0 := (law_ne_zero hb) hc
    symm
    apply (comm_unique hb)
    have key : c • (u (x + x') * u y) = c • (((comm hb) x y * (comm hb) x' y) • (u y * u (x + x'))) := by
      rw [← smul_mul_assoc, ← hc, Matrix.mul_assoc, (comm_spec hb) x' y, mul_smul_comm,
        ← Matrix.mul_assoc, (comm_spec hb) x y, smul_mul_assoc, smul_smul, Matrix.mul_assoc,
        hc, mul_smul_comm, smul_smul, smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      ring
    exact smul_right_injective _ c0 key
  right_add x y y' := by
    obtain ⟨c, hc⟩ := hb.law y y'
    have c0 := (law_ne_zero hb) hc
    symm
    apply (comm_unique hb)
    have key : c • (u x * u (y + y')) = c • (((comm hb) x y * (comm hb) x y') • (u (y + y') * u x)) := by
      rw [← mul_smul_comm, ← hc, ← Matrix.mul_assoc, (comm_spec hb) x y, smul_mul_assoc,
        Matrix.mul_assoc, (comm_spec hb) x y', mul_smul_comm, ← Matrix.mul_assoc, hc,
        smul_mul_assoc, smul_smul, smul_smul]
      simp only [smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      ring
    exact smul_right_injective _ c0 key
  self x := by
    symm
    apply (comm_unique hb)
    rw [one_smul]
  ne_zero x y := by
    intro h0
    have := (comm_spec hb) x y
    rw [h0, zero_smul] at this
    exact ne_zero_of_unitary ((mul_unitary hb) x y) this

/-- If the basis has size the square of the dimension, the index type is nonempty. -/
theorem nonempty_index (card : Fintype.card D = Fintype.card r ^ 2) : Nonempty r := by
  have : 0 < Fintype.card D := Fintype.card_pos
  rw [card] at this
  exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h => by rw [h] at this; simp at this)

/-- Every matrix is a combination of the basis. -/
theorem mem_span (card : Fintype.card D = Fintype.card r ^ 2) (A : Matrix r r ℂ) :
    A ∈ Submodule.span ℂ (Set.range u) := by
  have := (nonempty_index hb) card
  have e := Matching.traceBasis_expand u hb.unitary hb.orth (by rw [card, sq]) A
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- A matrix commuting with every basis element is scalar. -/
theorem scalar_of_commute (card : Fintype.card D = Fintype.card r ^ 2) {Y : Matrix r r ℂ}
    (hY : ∀ h, Y * u h = u h * Y) : ∃ c : ℂ, Y = c • (1 : Matrix r r ℂ) := by
  have all : ∀ A : Matrix r r ℂ, Y * A = A * Y := by
    intro A
    induction (mem_span hb) card A using Submodule.span_induction with
    | mem x hx => obtain ⟨h, rfl⟩ := hx; exact hY h
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
    (fun i j => (all (Matrix.single i j 1)).symm)
  exact ⟨c, by rw [← hc]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- **The radical of the commutator is zero** (the scalar centre and independence). -/
theorem nondegenerate [Nonempty r] (card : Fintype.card D = Fintype.card r ^ 2) :
    Nondegenerate (comm hb) := by
  intro x hx
  obtain ⟨c, hc⟩ := (scalar_of_commute hb) card (Y := u x) (fun h => by
    rw [(comm_spec hb) x h, hx h, one_smul])
  by_contra hne
  have o := hb.orth 0 x (Ne.symm hne)
  rw [hb.unit, conjTranspose_one, Matrix.one_mul, hc, trace_smul, trace_one, smul_eq_mul] at o
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact ne_zero_of_unitary (hb.unitary x) hc
  exact mul_ne_zero c0 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) o

/-- **The degree is additive.** -/
theorem deg_add [Nonempty r] (g h : D) : deg (g + h) = deg g + deg h := by
  obtain ⟨c, hc⟩ := hb.law g h
  have c0 := (law_ne_zero hb) hc
  have nz : u (g + h) ≠ 0 := ne_zero_of_unitary (hb.unitary _)
  obtain ⟨a, b, hab⟩ : ∃ a b, u (g + h) a b ≠ 0 := by
    by_contra hne
    push Not at hne
    exact nz (Matrix.ext hne)
  have prod : (u g * u h) a b ≠ 0 := by
    rw [hc, Matrix.smul_apply, smul_eq_mul]; exact mul_ne_zero c0 hab
  rw [Matrix.mul_apply] at prod
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero prod
  have h1 := hb.homogeneous g a k (left_ne_zero_of_mul hk)
  have h2 := hb.homogeneous h k b (right_ne_zero_of_mul hk)
  have h3 := hb.homogeneous (g + h) a b hab
  rw [← h3, ← h1, ← h2]
  have : par k + par k = 0 := by
    rcases Algebra.Super.zmod2_cases (par k) with e | e <;> rw [e] <;> decide
  linear_combination (exp := 1) -this

/-- The degree of the zero group element is zero. -/
theorem deg_zero [Nonempty r] : deg 0 = 0 := by
  have h := deg_add hb 0 0
  rw [add_zero] at h
  have : deg 0 + deg 0 = deg 0 + 0 := by rw [add_zero, ← h]
  exact add_left_cancel this

/-- The grading operator squares to the identity. -/
theorem grading_sq : Algebra.Super.gradingOp par * Algebra.Super.gradingOp par = 1 := by
  rw [Algebra.Super.gradingOp, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact Algebra.Super.sgn_mul_self _

/-- `Γ u_h Γ = (-1)^{deg h} u_h`. -/
theorem grading_conj (h : D) :
    Algebra.Super.gradingOp par * u h * Algebra.Super.gradingOp par = Algebra.Super.sgn (deg h) • u h := by
  ext a b
  rw [Algebra.Super.gradingOp, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : u h a b = 0
  · rw [hab]; ring
  · rw [← hb.homogeneous h a b hab, Algebra.Super.sgn_add]; ring

/-- The grading operator commutes with the basis unitary of `h` up to the sign of the degree of
    `h`. -/
theorem grading_mul (h : D) :
    Algebra.Super.gradingOp par * u h = Algebra.Super.sgn (deg h) • (u h * Algebra.Super.gradingOp par) := by
  have e : Algebra.Super.gradingOp par * u h * Algebra.Super.gradingOp par *
      Algebra.Super.gradingOp par = Algebra.Super.sgn (deg h) • u h * Algebra.Super.gradingOp par := by
    rw [grading_conj hb h]
  rw [Matrix.mul_assoc, grading_sq hb, Matrix.mul_one, smul_mul_assoc] at e
  exact e

/-- The character `h ↦ comm g h`. -/
def commChar [Nonempty r] (g : D) : AddChar D ℂ where
  toFun h := comm hb g h
  map_zero_eq_one' := (alternating hb).zero_right g
  map_add_eq_mul' h h' := (alternating hb).right_add g h h'

/-- The parity character `h ↦ (-1)^{deg h}`. -/
def parityChar [Nonempty r] : AddChar D ℂ where
  toFun h := Algebra.Super.sgn (deg h)
  map_zero_eq_one' := by rw [deg_zero hb, Algebra.Super.sgn_zero]
  map_add_eq_mul' h h' := by rw [deg_add hb, Algebra.Super.sgn_add]

/-- When the basis has size the square of the dimension, the commutator character map is bijective. -/
theorem commChar_bijective [Nonempty r] (card : Fintype.card D = Fintype.card r ^ 2) :
    Function.Bijective (commChar hb) := by
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨fun g g' e => ?_, rfl⟩
  have key : ∀ h, comm hb (g - g') h = 1 := by
    intro h
    have e' : comm hb g h = comm hb g' h := DFunLike.congr_fun e h
    rw [sub_eq_add_neg, (alternating hb).left_add, (alternating hb).neg_left, e',
      mul_inv_cancel₀ ((alternating hb).ne_zero g' h)]
  exact sub_eq_zero.mp (nondegenerate hb card _ key)

/-- **The parity is a basis element up to a scalar** (Theorem 15.22): parity acts on the basis by
the character `g ↦ (-1)^{|u_g|}`, so it is implemented by one basis element up to a scalar, by
nondegeneracy, and its index has order dividing two. -/
theorem exists_grading_index [Nonempty r] (card : Fintype.card D = Fintype.card r ^ 2) :
    ∃ (g₀ : D) (c : ℂ), c ≠ 0 ∧ 2 • g₀ = 0 ∧ Algebra.Super.gradingOp par = c • u g₀ ∧
      ∀ h, comm hb g₀ h = Algebra.Super.sgn (deg h) := by
  obtain ⟨g₀, hg₀⟩ := (commChar_bijective hb card).2 (parityChar hb)
  have hω : ∀ h, comm hb g₀ h = Algebra.Super.sgn (deg h) := fun h => DFunLike.congr_fun hg₀ h
  -- `Y = u_{g₀}^* Γ` commutes with the basis
  set Γ := Algebra.Super.gradingOp par
  have comY : ∀ h, ((u g₀)ᴴ * Γ) * u h = u h * ((u g₀)ᴴ * Γ) := by
    intro h
    set s := Algebra.Super.sgn (deg h)
    have s0 : s ≠ 0 := by
      intro h0; have := Algebra.Super.sgn_mul_self (deg h); rw [show Algebra.Super.sgn (deg h) = s from rfl, h0] at this
      simp at this
    have e1 : u g₀ * u h = s • (u h * u g₀) := by rw [comm_spec hb, hω]
    -- `u_h u_{g₀}^* = s u_{g₀}^* u_h`
    have e2 : u h * (u g₀)ᴴ = s • ((u g₀)ᴴ * u h) := by
      calc u h * (u g₀)ᴴ = (u g₀)ᴴ * (u g₀ * u h) * (u g₀)ᴴ := by
            rw [← Matrix.mul_assoc (u g₀)ᴴ, hb.unitary, Matrix.one_mul]
        _ = (u g₀)ᴴ * (s • (u h * u g₀)) * (u g₀)ᴴ := by rw [e1]
        _ = s • ((u g₀)ᴴ * u h) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
              unitary' hb, Matrix.mul_one]
    rw [Matrix.mul_assoc, grading_mul hb h, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    have e3 : (u g₀)ᴴ * u h = s⁻¹ • (u h * (u g₀)ᴴ) := by
      rw [e2, smul_smul, inv_mul_cancel₀ s0, one_smul]
    rw [e3, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ s0, one_smul, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := scalar_of_commute hb card comY
  have hΓ : Γ = c • u g₀ := by
    have : u g₀ * ((u g₀)ᴴ * Γ) = Γ := by rw [← Matrix.mul_assoc, unitary' hb, Matrix.one_mul]
    rw [← this, hc, Matrix.mul_smul, Matrix.mul_one]
  have c0 : c ≠ 0 := by
    rintro rfl
    have := grading_sq hb
    rw [show Algebra.Super.gradingOp par = Γ from rfl, hΓ, zero_smul, Matrix.zero_mul] at this
    exact zero_ne_one this
  refine ⟨g₀, c, c0, ?_, hΓ, hω⟩
  apply nondegenerate hb card
  intro h
  rw [two_nsmul, (alternating hb).left_add, hω, Algebra.Super.sgn_mul_self]

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
