module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFramesOf

@[expose] public section

attribute [local simp] Function.swap

/-!
# The relation (E) at reflected atoms from frames orthonormal at common end labels

See Lemma 17.27. The strand coordinates record the grades of the fibre coordinates, not their labels, so
the frames of label paths with different end labels may overlap. The blocks of an atom keep the end labels, so the
adjoint argument only pairs output paths with the end labels of the input path: if the frames of output paths with
common end labels are orthonormal on the blocks, and the adjoint of the atom keeps the span of the frames of the input
paths with the end labels of each output path, the reflected atom satisfies (E) with the adjoint blocks
(`frameRel_adjoint_ends`, `AtomFrames.ofAdjointEnds`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Lin

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]

/-- **The relation (E) at the reflected atom** from (E) at the atom, blocks vanishing off a relation of the paths
(common end labels), output frames orthonormal on the blocks for paths related to a common input path, and the
adjoint of the atom keeping the span of the frames of the input paths related to each output path. -/
theorem frameRel_adjoint_ends (M : Matrix ι₂ ι₁ ℂ) (Win : P → Matrix ι₁ ι₃ ℂ) (Wout : Q → Matrix ι₂ ι₄ ℂ)
    (B : P → Q → Matrix ι₄ ι₃ ℂ) (ok : P → Q → Prop) [∀ p q, Decidable (ok p q)]
    (hE : ∀ p, M * Win p = ∑ q, Wout q * B p q) (hB : ∀ p q, ¬ ok p q → B p q = 0)
    (horth : ∀ p q q', ok p q → ok p q' → (Wout q)ᴴ * Wout q' * B p q' = if q = q' then B p q else 0)
    (hrange : ∀ q, ∑ p, (if ok p q then Win p * ((Win p)ᴴ * (Mᴴ * Wout q)) else 0) = Mᴴ * Wout q) (q : Q) :
    Mᴴ * Wout q = ∑ p, Win p * (B p q)ᴴ := by
  rw [← hrange q]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpq : ok p q
  · simp only [hpq, ↓reduceIte]
    congr 1
    have h1 : (Win p)ᴴ * (Mᴴ * Wout q) = ((Wout q)ᴴ * (M * Win p))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, hE p, Matrix.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [Finset.sum_eq_single q]
    · rw [← Matrix.mul_assoc, horth p q q hpq hpq]
      simp
    · intro q' _ hq'
      by_cases hok : ok p q'
      · rw [← Matrix.mul_assoc, horth p q q' hpq hok]
        simp [Ne.symm hq']
      · rw [hB p q' hok, Matrix.mul_zero, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  · simp only [hpq, ↓reduceIte]
    rw [hB p q hpq, Matrix.conjTranspose_zero, Matrix.mul_zero]

end Lin

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- Two label paths with common end labels. -/
def EndsAgree {u v : List (Fin n)} (p : Path J₀ u) (q : Path J₀ v) : Prop :=
  q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _)

instance {u v : List (Fin n)} (p : Path J₀ u) (q : Path J₀ v) : Decidable (EndsAgree p q) := by
  unfold EndsAgree; infer_instance

/-- **Frames with reflections from frames orthonormal at common end labels** (Lemma 17.19): the frames of output
paths with the end labels of an input path orthonormal on the blocks, the adjoint of every atom keeping the span of
the frames of the input paths with the end labels of each output path, the conjugation of the coefficients the
complex conjugation. -/
def AtomFrames.ofAdjointEnds {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
      (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R : AtomRel Φ C σ' P κ e s S k M W) (hσ : ∀ z, κ (σ z) = star (κ z))
    (horth : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q q' : Path J₀ (out a)), EndsAgree p q → EndsAgree p q' →
      (wordFrame W (out a) q)ᴴ * wordFrame W (out a) q' * R.blk t a p q' = if q = q' then R.blk t a p q else 0)
    (hrange : ∀ t, ∀ a ∈ S, ∀ q : Path J₀ (out a), ∑ p : Path J₀ (inp a),
      (if EndsAgree p q then wordFrame W (inp a) p * ((wordFrame W (inp a) p)ᴴ *
        (((M t a).map κ)ᴴ * wordFrame W (out a) q)) else 0) = ((M t a).map κ)ᴴ * wordFrame W (out a) q) :
    AtomFrames Φ C σ' P κ e s σ S k M W where
  toAtomRel := R
  blkR t a q p := (R.blk t a p q)ᴴ
  relR t a ha q := by
    have hM : ((M t a)ᵀ.map σ).map κ = ((M t a).map κ)ᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply, hσ]
    rw [hM]
    refine frameRel_adjoint_ends ((M t a).map κ) (wordFrame W (inp a)) (wordFrame W (out a)) (R.blk t a)
      (fun p q => EndsAgree p q) (R.rel t a ha) (fun p q h => ?_) (horth t a ha) (hrange t a ha) q
    ext j i
    by_contra hne
    exact h (R.ends t a ha p q j i hne)
  endsR t a ha q p j i h := by
    have h' : R.blk t a p q i j ≠ 0 := fun h0 => h (by rw [Matrix.conjTranspose_apply, h0, star_zero])
    exact ⟨(R.ends t a ha p q i j h').1.symm, (R.ends t a ha p q i j h').2.symm⟩
  fibreR t a ha q p h0 h1 := by
    show (R.blk t a p q)ᴴ = _
    rw [R.fibre t a ha p q h0.symm h1.symm]
    exact fibreBlkΨ_conjTranspose Φ (someL σ') _ a p q h0.symm h1.symm

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
