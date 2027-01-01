module

public import SymPlGH.Evaluation.Odd.Selection.GradeFrames
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Algebra.Super.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Data.List.Indexes
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.RingTheory.Localization.Integer

/-!
# The parity of the matching cut and the twist-corrected centre (Lemmas 15.16 and 15.17)

Lemma 15.16 and Theorem 13.32 (a faithful symmetric `*`-functor `ω` into super Hilbert spaces) and Lemma 15.17
(the graded-simple blocks `B_i` in `ω`; the range `Z` of the twist-corrected centre projection of `B` is an actual even
code).

In `ω` the space `S` of the matching cut is a super Hilbert space: its coordinates carry parities
`par`, the parity of `S` is the grading operator `γ = diag((-1)^{par})`, and every grade `C_g` is
stable under the parity `x ↦ γ x γ` of `C = End(S)` (`SuperCutAlgebra`). Every `MatchingCutAlgebra` carries the trivial parity `γ = 1`
(`MatchingCutAlgebra.trivialParity`).

* `SuperCutAlgebra.EvenCentral`: the even centre of the vacuum, elements of `B` commuting with `B`
  and fixed by the parity.
* `SuperCutAlgebra.SuperCentral`: the supercentre (twist-corrected centre): `t ∈ B` with `t b = b t`
  for even `b` and `t b = b γ t γ` for odd `b`; `evenCentral_of_superCentral`: it is the even centre.
  The odd part `t₁` of a supercentral element supercommutes with `B`, so `t₁² = 0`,
  `t₁ t₁ᴴ = -t₁ᴴ t₁`, and `w = t₁ᴴ t₁` is hermitian with `w² = 0`; hence `w = 0` and `t₁ = 0`.
* `SuperCutAlgebra.theta_evenCentral`: the moves `θ_g` keep the even centre (the split of the unit
  conjugated by `γ` is again a split, and `θ_g` does not depend on the split).
* `SuperCutAlgebra.evenCentre`: the even centre as a commutative star subalgebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators ComplexOrder

/-- **The matching cut with its parity** (Lemma 15.16): parities of the coordinates of `S` whose
grading operator keeps every grade under conjugation. -/
structure SuperCutAlgebra extends MatchingCutAlgebra where
  par : ι → ZMod 2
  part_γ : ∀ {g : G} {a : Matrix ι ι ℂ}, a ∈ part g →
    SymPlGH.Algebra.Super.gradingOp par * a * SymPlGH.Algebra.Super.gradingOp par ∈ part g
  /-- One common unit component (Lemma 15.17): a central element of `C` in the vacuum is a scalar. -/
  factor : toMatchingCutAlgebra.Factor

/-- The trivial parity. -/
def MatchingCutAlgebra.trivialParity (A : MatchingCutAlgebra) (hfac : A.Factor) : SuperCutAlgebra where
  toMatchingCutAlgebra := A
  factor := hfac
  par := 0
  part_γ {_ a} ha := by
    have e : SymPlGH.Algebra.Super.gradingOp (0 : A.ι → ZMod 2) = 1 := by
      simp [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero]
    rwa [e, Matrix.one_mul, Matrix.mul_one]

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- The parity of `S`, the grading operator of the coordinates. -/
abbrev γ : Matrix A.ι A.ι ℂ := SymPlGH.Algebra.Super.gradingOp A.par

/-- The parity of the matching cut is an involution. -/
theorem γ_invol : A.γ * A.γ = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self

/-- The parity of the matching cut is self-adjoint. -/
theorem γ_herm : A.γᴴ = A.γ := SymPlGH.Algebra.Super.gradingOp_herm

/-- The even centre of the vacuum. -/
def EvenCentral (x : Matrix A.ι A.ι ℂ) : Prop :=
  A.grading.Central x ∧ A.γ * x * A.γ = x

/-- The supercentre (twist-corrected centre) of the vacuum. -/
def SuperCentral (t : Matrix A.ι A.ι ℂ) : Prop :=
  t ∈ A.part 0 ∧ ∀ b ∈ A.part 0, (A.γ * b * A.γ = b → t * b = b * t) ∧
    (A.γ * b * A.γ = -b → t * b = b * (A.γ * t * A.γ))

variable {A}

/-- Conjugation by the parity operator `γ` is an involution. -/
theorem γ_conj_conj (x : Matrix A.ι A.ι ℂ) : A.γ * (A.γ * x * A.γ) * A.γ = x := by
  simp only [← Matrix.mul_assoc, A.γ_invol, Matrix.one_mul]
  rw [Matrix.mul_assoc, A.γ_invol, Matrix.mul_one]

/-- Conjugation by the parity is multiplicative. -/
theorem γ_conj_mul (x y : Matrix A.ι A.ι ℂ) :
    A.γ * (x * y) * A.γ = (A.γ * x * A.γ) * (A.γ * y * A.γ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A.γ A.γ, A.γ_invol, Matrix.one_mul]

/-- An odd element of the vacuum that supercommutes with the vacuum vanishes. -/
theorem odd_superCentral_eq_zero {t : Matrix A.ι A.ι ℂ} (ht : t ∈ A.part 0)
    (hodd : A.γ * t * A.γ = -t)
    (hsc : ∀ b ∈ A.part 0, A.γ * b * A.γ = -b → t * b = -(b * t)) : t = 0 := by
  have tt : t * t = 0 := by
    have h := hsc t ht hodd
    have : (2 : ℂ) • (t * t) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have hs : tᴴ ∈ A.part 0 := by have := A.star_mem ht; rwa [neg_zero] at this
  have hsodd : A.γ * tᴴ * A.γ = -tᴴ := by
    have := congrArg conjTranspose hodd
    rw [conjTranspose_mul, conjTranspose_mul, A.γ_herm, conjTranspose_neg,
      ← Matrix.mul_assoc] at this
    exact this
  have tts := hsc tᴴ hs hsodd
  have ww : (tᴴ * t) * (tᴴ * t) = 0 := by
    calc (tᴴ * t) * (tᴴ * t) = tᴴ * (t * tᴴ) * t := by simp only [Matrix.mul_assoc]
      _ = -(tᴴ * tᴴ * (t * t)) := by
          rw [tts]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [tt, Matrix.mul_zero, neg_zero]
  have wh : (tᴴ * t)ᴴ = tᴴ * t := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have w0 : tᴴ * t = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff (A := tᴴ * t)).mp
    rw [wh, ww, trace_zero]
  exact (trace_conjTranspose_mul_self_eq_zero_iff (A := t)).mp (by rw [w0, trace_zero])

/-- **The twist-corrected centre is the even centre** (Lemma 15.17). -/
theorem evenCentral_of_superCentral {t : Matrix A.ι A.ι ℂ} (ht : A.SuperCentral t) :
    A.EvenCentral t := by
  obtain ⟨tB, hsc⟩ := ht
  set t₁ := (1 / 2 : ℂ) • (t - A.γ * t * A.γ) with ht₁
  have γt : A.γ * t * A.γ ∈ A.part 0 := A.part_γ tB
  have t₁B : t₁ ∈ A.part 0 := (A.part 0).smul_mem _ ((A.part 0).sub_mem tB γt)
  have t₁odd : A.γ * t₁ * A.γ = -t₁ := by
    rw [ht₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, γ_conj_conj]
    rw [show A.γ * t * A.γ - t = -(t - A.γ * t * A.γ) by abel, smul_neg]
  -- `γ t γ` commutes with even `b` and acts as `t` on odd `b`
  have even_comm : ∀ b ∈ A.part 0, A.γ * b * A.γ = b →
      (A.γ * t * A.γ) * b = b * (A.γ * t * A.γ) := by
    intro b hb heven
    have h := (hsc b hb).1 heven
    have := congrArg (fun x => A.γ * x * A.γ) h
    rw [γ_conj_mul t b, γ_conj_mul b t, heven] at this
    exact this
  have odd_act : ∀ b ∈ A.part 0, A.γ * b * A.γ = -b → (A.γ * t * A.γ) * b = b * t := by
    intro b hb hodd
    have h := (hsc b hb).2 hodd
    have := congrArg (fun x => A.γ * x * A.γ) h
    rw [γ_conj_mul t b, γ_conj_mul b (A.γ * t * A.γ), hodd, γ_conj_conj, Matrix.mul_neg,
      Matrix.neg_mul] at this
    exact neg_injective this
  have t₁sc : ∀ b ∈ A.part 0, A.γ * b * A.γ = -b → t₁ * b = -(b * t₁) := by
    intro b hb hodd
    rw [ht₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, (hsc b hb).2 hodd,
      odd_act b hb hodd, ← smul_neg, neg_sub]
  have t₁0 := odd_superCentral_eq_zero t₁B t₁odd t₁sc
  have hγ : A.γ * t * A.γ = t := by
    have h : (1 / 2 : ℂ) • (t - A.γ * t * A.γ) = 0 := t₁0
    have := (smul_eq_zero.mp h).resolve_left (by norm_num)
    exact (sub_eq_zero.mp this).symm
  refine ⟨⟨tB, fun c hc => ?_⟩, hγ⟩
  -- split `c` into its even and odd parts
  set c₀ := (1 / 2 : ℂ) • (c + A.γ * c * A.γ)
  set c₁ := (1 / 2 : ℂ) • (c - A.γ * c * A.γ)
  have hc₀ : c₀ ∈ A.part 0 := (A.part 0).smul_mem _ ((A.part 0).add_mem hc (A.part_γ hc))
  have hc₁ : c₁ ∈ A.part 0 := (A.part 0).smul_mem _ ((A.part 0).sub_mem hc (A.part_γ hc))
  have e₀ : A.γ * c₀ * A.γ = c₀ := by
    simp only [c₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, γ_conj_conj]
    rw [add_comm]
  have e₁ : A.γ * c₁ * A.γ = -c₁ := by
    simp only [c₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, γ_conj_conj]
    rw [show A.γ * c * A.γ - c = -(c - A.γ * c * A.γ) by abel, smul_neg]
  have hcc : c = c₀ + c₁ := by
    simp only [c₀, c₁, ← smul_add]
    rw [show c + A.γ * c * A.γ + (c - A.γ * c * A.γ) = (2 : ℂ) • c by rw [two_smul]; abel,
      smul_smul]
    norm_num
  have h₁ := (hsc c₁ hc₁).2 e₁
  rw [hγ] at h₁
  rw [hcc, Matrix.mul_add, Matrix.add_mul, (hsc c₀ hc₀).1 e₀, h₁]

/-- Even central elements are supercentral. -/
theorem superCentral_of_evenCentral {t : Matrix A.ι A.ι ℂ} (ht : A.EvenCentral t) :
    A.SuperCentral t :=
  ⟨ht.1.1, fun b hb => ⟨fun _ => ht.1.2 b hb, fun _ => by rw [ht.2]; exact ht.1.2 b hb⟩⟩

/-- The split of the unit conjugated by the parity. -/
def splitγ {g : A.G} (s : A.grading.Split g) : A.grading.Split g where
  ι := s.ι
  fin := s.fin
  x k := A.γ * s.x k * A.γ
  y k := A.γ * s.y k * A.γ
  x_mem k := A.part_γ (s.x_mem k)
  y_mem k := A.part_γ (s.y_mem k)
  sum := by
    have := s.fin
    simp only [← γ_conj_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, s.sum, Matrix.mul_one, A.γ_invol]

/-- **The moves keep the even centre.** -/
theorem theta_evenCentral (g : A.G) {b : Matrix A.ι A.ι ℂ} (hb : A.EvenCentral b) :
    A.EvenCentral ((A.split g).theta b) := by
  refine ⟨(A.split g).theta_central hb.1, ?_⟩
  have e := Grading.Split.theta_indep (A.split g) (splitγ (A.split g)) hb.1
  have h2 : (splitγ (A.split g)).theta b = A.γ * (A.split g).theta b * A.γ := by
    have := (A.split g).fin
    unfold Grading.Split.theta
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change A.γ * (A.split g).x k * A.γ * b * (A.γ * (A.split g).y k * A.γ) = _
    conv_lhs => rw [← hb.2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.γ A.γ, A.γ_invol, Matrix.one_mul, ← Matrix.mul_assoc A.γ A.γ,
      A.γ_invol, Matrix.one_mul]
  rw [← h2, ← e]

/-- Even central elements are closed under sums. -/
theorem evenCentral_add {x y : Matrix A.ι A.ι ℂ} (hx : A.EvenCentral x) (hy : A.EvenCentral y) :
    A.EvenCentral (x + y) :=
  ⟨⟨(A.part 0).add_mem hx.1.1 hy.1.1, fun c hc => by rw [add_mul, mul_add, hx.1.2 c hc,
    hy.1.2 c hc]⟩, by rw [Matrix.mul_add, Matrix.add_mul, hx.2, hy.2]⟩

/-- Even central elements are closed under products. -/
theorem evenCentral_mul {x y : Matrix A.ι A.ι ℂ} (hx : A.EvenCentral x) (hy : A.EvenCentral y) :
    A.EvenCentral (x * y) := by
  refine ⟨⟨?_, fun c hc => ?_⟩, by rw [γ_conj_mul, hx.2, hy.2]⟩
  · have := A.mul_mem hx.1.1 hy.1.1; rwa [add_zero] at this
  · rw [Matrix.mul_assoc, hy.1.2 c hc, ← Matrix.mul_assoc, hx.1.2 c hc, Matrix.mul_assoc]

variable (A)

/-- **The even centre** as a commutative star subalgebra of the matrices. -/
def evenCentre : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {x | A.EvenCentral x}
  mul_mem' hx hy := evenCentral_mul hx hy
  add_mem' hx hy := evenCentral_add hx hy
  algebraMap_mem' t := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine ⟨⟨(A.part 0).smul_mem t A.one_mem, fun c _ => by simp⟩, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, A.γ_invol]
  star_mem' {x} hx := by
    refine ⟨⟨?_, fun c hc => ?_⟩, ?_⟩
    · have := A.star_mem hx.1.1; rwa [neg_zero] at this
    · have hcs : cᴴ ∈ A.part 0 := by have := A.star_mem hc; rwa [neg_zero] at this
      have := congrArg conjTranspose (hx.1.2 _ hcs)
      simp only [conjTranspose_mul, conjTranspose_conjTranspose] at this
      exact this.symm
    · have := congrArg conjTranspose hx.2
      simp only [conjTranspose_mul, A.γ_herm, ← Matrix.mul_assoc] at this
      exact this

/-- The even centre is commutative. -/
theorem evenCentre_comm : ∀ x ∈ A.evenCentre, ∀ y ∈ A.evenCentre, x * y = y * x :=
  fun _ hx _ hy => hx.1.2 _ hy.1.1

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
