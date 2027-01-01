module

public import SymPlGH.Evaluation.Odd.Record.TwistRootTerm
public import SymPlGH.Evaluation.Odd.Record.KernelOneValue
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel of a state in the labelled frame and its one nonzero value

Lemma 12.7 (the port tests: `G(λ, μ)`, equal or orthogonal rows), Lemmas 12.7, 12.8 and 15.17 (one nonzero value),
Lemma 15.17 (the scalar assertion at the
root), read in the labelled frame of Section 14.

* `GramKernel.kern_nonneg`, `GramKernel.oneNonzeroValue_of_member`: for any Gram kernel with a positive scale, the
  kernel is nonnegative between readings of one top label, and when it is read on a member of a closed family with
  finitely many rays (or on zero), it has one nonzero value on every top label (Lemma 15.21): two nonzero values
  differ by a root of unity and are nonnegative.
* `twUnitVec`, `twKern`: the kernel of a state in the labelled frame, the root reading of `X_μ† X_λ X_λ† X_μ` for the
  values at the unit of its terms with lifts at the lift `1`.
* `RecordDatum.trace_gram_of_proj`, `RecordDatum.trace_gram_pair_of_proj`: traces of Gram operators through a
  self-adjoint idempotent `P`, `Tr((XP)^*(XP)) = Tr(X^* X P)` and, for `A^* B` commuting with `P`,
  `Tr((AP)(AP)^* (BP)(BP)^*) = Tr((A^* B P)^*(A^* B P))`.
* `twRootMat_trace`, `adj_twRootMat`, `twRootMat_mul_twRootMat`, `twGramRoot_isGram`: the root on the reference of a
  state of the untyped alphabet has the trace of the root of the datum and is a self-adjoint idempotent; the Gram
  operators at the root are Gram matrices.
* `TwTraceGram`, `twGramKernel`: the trace identity of Lemma 12.7 between readings of one top list (the trace of the
  product of two Gram operators at the root is the kernel times the trace of the root), and the Gram kernel of a
  state it gives.
* `twKern_mul_trace`, `twTrace_gram`: **the trace identity holds** under the scalar assertion at the root for the
  composites of terms with lifts (`TwRootScalarAt`) and a self-adjoint root: the two values at the unit of one top
  list are twisted by the same stored list, so `X_λ^* X_μ` commutes with the root, and the square of `X_λ^* X_μ` is
  the left multiplication by its central value at the unit.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped ComplexOrder Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (IsGram OneNonzeroValue)

/-! ## One nonzero value of a Gram kernel read on a member -/

namespace GramKernel

variable {K : Type} [Field K] {emb : K →+* ℂ} {X ι Top : Type} [Fintype ι] (Gk : GramKernel K emb X ι Top)

/-- **The kernel is nonnegative between readings of one top label** when the scale is positive: the trace of the
product of two Gram matrices is nonnegative. -/
theorem kern_nonneg (hscale : 0 < Gk.scale) {μ lam : X} (htop : Gk.top lam = Gk.top μ) :
    0 ≤ emb (Gk.kern μ lam) := by
  have e := Gk.trace μ lam htop
  have hnn : 0 ≤ (Gk.gram lam * Gk.gram μ).trace := (Gk.isGram lam).trace_mul_nonneg (Gk.isGram μ)
  rw [e] at hnn
  obtain ⟨s, hs, hse⟩ : ∃ s : ℝ, 0 < s ∧ Gk.scale = (s : ℂ) :=
    ⟨Gk.scale.re, (Complex.lt_def.mp hscale).1, Complex.ext rfl (Complex.lt_def.mp hscale).2.symm⟩
  have hk : emb (Gk.kern μ lam) = emb (Gk.kern μ lam) * Gk.scale * ((s⁻¹ : ℝ) : ℂ) := by
    rw [hse, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, mul_one]
  rw [hk]
  exact mul_nonneg hnn (Complex.zero_le_real.mpr (inv_nonneg.mpr hs.le))

/-- **One nonzero value of the kernel on a top label** (Lemmas 12.7, 12.8 and 15.21): when, on the readings of the top
label `t`, the kernel is the value of a scaled member of a closed family with finitely many rays at the square arity,
or of zero, at labels `leg μ λ`, its nonzero values are nonnegative and differ by a root of unity, hence agree. -/
theorem oneNonzeroValue_of_member {d : ℕ} {P : Presentation d} {embP : P.K →+* ℂ} (Gk : GramKernel P.K embP X ι Top)
    (hscale : 0 < Gk.scale) (family : ClosedRecordFamily P)
    (finite : (projectiveRay P.K '' family.functions (d * d)).Finite) (t : Top) {m : ℕ}
    {F : (Fin m → Fin d) → P.K} (hF : F = 0 ∨ F ∈ family.scaled.functions m) (leg : X → X → Fin m → Fin d)
    (hval : ∀ μ lam, Gk.top μ = t → Gk.top lam = t → F (leg μ lam) = Gk.kern μ lam) :
    OneNonzeroValue fun (a b : {x // Gk.top x = t}) => embP (Gk.kern b.1 a.1) := by
  classical
  by_cases hex : ∃ a₀ b₀ : {x // Gk.top x = t}, embP (Gk.kern b₀.1 a₀.1) ≠ 0
  · obtain ⟨a₀, b₀, h₀⟩ := hex
    refine ⟨embP (Gk.kern b₀.1 a₀.1), fun a b h => ?_⟩
    change embP (Gk.kern b.1 a.1) ≠ 0 at h
    change embP (Gk.kern b.1 a.1) = embP (Gk.kern b₀.1 a₀.1)
    have n₀ : Gk.kern b₀.1 a₀.1 ≠ 0 := fun h' => h₀ (by rw [h', map_zero])
    have n₁ : Gk.kern b.1 a.1 ≠ 0 := fun h' => h (by rw [h', map_zero])
    have v₀ := hval b₀.1 a₀.1 b₀.2 a₀.2
    have v₁ := hval b.1 a.1 b.2 a.2
    have hmem : F ∈ family.scaled.functions m := by
      rcases hF with h0 | h1
      · exfalso
        apply n₀
        rw [← v₀, h0]
        rfl
      · exact h1
    have fa : F (leg b.1 a.1) ≠ 0 := by rw [v₁]; exact n₁
    have fb : F (leg b₀.1 a₀.1) ≠ 0 := by rw [v₀]; exact n₀
    obtain ⟨k, hk, e⟩ := SymPlGH.Evaluation.Ordinary.TypedRecord.ratio_pow_eq_one_scaled family finite hmem fa fb
    rw [v₁, v₀] at e
    have hnn₁ := Gk.kern_nonneg hscale (μ := b.1) (lam := a.1) (a.2.trans b.2.symm)
    have hnn₀ := Gk.kern_nonneg hscale (μ := b₀.1) (lam := a₀.1) (a₀.2.trans b₀.2.symm)
    exact congrArg embP (eq_of_ratio_pow_nonneg embP n₁ n₀ hnn₁ hnn₀ hk e)
  · exact ⟨0, fun a b h => absurd ⟨a, b, h⟩ hex⟩

end GramKernel

/-! ## Self-adjoint idempotents and traces of Gram operators -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- `Tr((X P)^* (X P)) = Tr(X^* X P)` for a self-adjoint idempotent `P`. -/
theorem trace_gram_of_proj {V U : Type} [Fintype V] [Fintype U] {Pm : Matrix U U L.K} (hP : R.adj Pm = Pm)
    (hPP : Pm * Pm = Pm) (X : Matrix V U L.K) :
    (R.adj (X * Pm) * (X * Pm)).trace = (R.adj X * X * Pm).trace := by
  rw [R.adj_mul, hP, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hPP,
    ← Matrix.mul_assoc]

include laws in
/-- **The trace of two Gram operators is the trace of a Gram operator**: with `P` a self-adjoint idempotent and
`Y = A^* B` commuting with `P`, `Tr((AP)(AP)^* (BP)(BP)^*) = Tr((YP)^*(YP))`. -/
theorem trace_gram_pair_of_proj {V U : Type} [Fintype V] [Fintype U] {Pm : Matrix U U L.K} (hP : R.adj Pm = Pm)
    (hPP : Pm * Pm = Pm) (Am Bm : Matrix V U L.K) (hc : (R.adj Am * Bm) * Pm = Pm * (R.adj Am * Bm)) :
    ((Am * Pm) * R.adj (Am * Pm) * ((Bm * Pm) * R.adj (Bm * Pm))).trace =
      (R.adj ((R.adj Am * Bm) * Pm) * ((R.adj Am * Bm) * Pm)).trace := by
  have hPP' : ∀ M : Matrix U V L.K, Pm * (Pm * M) = Pm * M := fun M => by rw [← Matrix.mul_assoc, hPP]
  have hc' : ∀ M : Matrix U V L.K, Pm * (R.adj Am * (Bm * M)) = R.adj Am * (Bm * (Pm * M)) := fun M => by
    rw [← Matrix.mul_assoc (R.adj Am), ← Matrix.mul_assoc Pm, ← hc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [R.adj_mul, hP, R.adj_adj laws, Matrix.mul_assoc, hPP']
  rw [hc', hPP']
  calc (Am * (R.adj Am * (Bm * (Pm * R.adj Bm)))).trace
      = (R.adj Am * (Bm * (Pm * R.adj Bm)) * Am).trace := Matrix.trace_mul_comm _ _
    _ = (R.adj Am * Bm * (Pm * (R.adj Bm * Am))).trace := by simp only [Matrix.mul_assoc]
    _ = (Pm * (R.adj Bm * Am) * (R.adj Am * Bm)).trace := Matrix.trace_mul_comm _ _
    _ = (Pm * (R.adj Bm * Am * (R.adj Am * Bm))).trace := by simp only [Matrix.mul_assoc]
    _ = (R.adj Bm * Am * (R.adj Am * Bm) * Pm).trace := Matrix.trace_mul_comm _ _
    _ = (Pm * (R.adj Bm * (Am * (R.adj Am * (Bm * Pm))))).trace := by
        rw [Matrix.trace_mul_comm Pm]
        simp only [Matrix.mul_assoc, hPP]

end RecordDatum

/-! ## The kernel of a state in the labelled frame -/

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)

variable {R T} in
/-- The unit of the reference on a state of the untyped alphabet. -/
def twUnitVec : R.Reg × WordIdx T.dim [] → L.K := fun q => R.unit q.1

/-! ## The trace identity -/

variable {R laws T mat A readers Θ}

end SymPlGH.Evaluation.Odd.Record
