module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTablesLive

/-!
# The tables of the matrix parts lie in the range of the frames

The map $B$ satisfies $B^*B=1$ on the part and $BB^*=\operatorname{diag}[i\in S]$, at the blocks of type Q
(Lemma 17.27).

The restricted matrix part of an atom read in isometric frames of the matrix parts lies in the range of the frames on
both sides (`qConjBlkK_proj`, `qConjBlkK_projR`), so do the tables of the matrix parts (`qM₀TableK_proj`,
`qM₀TableK_projR`): the hypotheses `hP`, `hPR` of `QTuplesF.atomFramesF`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {Kc : KronCoords n J₀}
  {A : Type} {inp out : A → List (Fin n)}
  {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {sd : ℕ} {s : Fin n → ℕ}
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  (hW : ∀ x (l l' : J₀), (W₀ x l l')ᴴ * W₀ x l l' =
    Matrix.diagonal fun i => if C.lab₀ x i = (l, l') then 1 else 0)

include hW

/-- **The restricted matrix part read in the frames lies in the range of the input frame.** -/
theorem qConjBlkK_proj (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    qConjBlkK W₀ S k p q τ * (wordFrame W₀ (inp k) p * (wordFrame W₀ (inp k) p)ᴴ) = qConjBlkK W₀ S k p q τ := by
  unfold qConjBlkK
  rw [← Matrix.mul_assoc, conjBlk_mul_frame _ _ _ _ (wordFrame_conj_mul_fits C.lab₀ W₀ hW (inp k) p)
    fun _ _ h => (blk₀_ne_zeroK S h).2]

/-- **The restricted matrix part read in the frames lies in the range of the output frame.** -/
theorem qConjBlkK_projR (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    wordFrame W₀ (out k) q * (wordFrame W₀ (out k) q)ᴴ * qConjBlkK W₀ S k p q τ = qConjBlkK W₀ S k p q τ := by
  have e := conjBlk_conj_mul_frame (wordFrame W₀ (inp k) p) (wordFrame W₀ (out k) q) (S.blk₀ k p q τ) _
    (wordFrame_conj_mul_fits C.lab₀ W₀ hW (out k) q) fun _ _ h => (blk₀_ne_zeroK S h).1
  have e2 : (qConjBlkK W₀ S k p q τ)ᴴ * (wordFrame W₀ (out k) q * (wordFrame W₀ (out k) q)ᴴ) =
      (qConjBlkK W₀ S k p q τ)ᴴ := by
    unfold qConjBlkK
    rw [← Matrix.mul_assoc, e]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e3 := congrArg Matrix.conjTranspose e2
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at e3
  simpa only [Matrix.mul_assoc] using e3

variable {K : Type} [CommRing K] {κ : K →+* ℂ}

/-- **The tables of the matrix parts lie in the range of the input frame.** -/
theorem qM₀TableK_proj (h01 : ∀ x l l' c i, W₀ x l l' c i = 0 ∨ W₀ x l l' c i = 1) (S : QSplitK Kc Ψk C)
    (hcov : ∀ k (a c : J₀) τ j i, S.M₀ k a c τ j i ∈ κ.range) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (τ : Fin 2) :
    (qM₀TableK W₀ κ S k p q τ).map κ * (wordFrame W₀ (inp k) p * (wordFrame W₀ (inp k) p)ᴴ) =
      (qM₀TableK W₀ κ S k p q τ).map κ := by
  rw [qM₀TableK_map W₀ h01 S hcov]
  exact qConjBlkK_proj W₀ hW S k p q τ

/-- **The tables of the matrix parts lie in the range of the output frame.** -/
theorem qM₀TableK_projR (h01 : ∀ x l l' c i, W₀ x l l' c i = 0 ∨ W₀ x l l' c i = 1) (S : QSplitK Kc Ψk C)
    (hcov : ∀ k (a c : J₀) τ j i, S.M₀ k a c τ j i ∈ κ.range) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (τ : Fin 2) :
    wordFrame W₀ (out k) q * (wordFrame W₀ (out k) q)ᴴ * (qM₀TableK W₀ κ S k p q τ).map κ =
      (qM₀TableK W₀ κ S k p q τ).map κ := by
  rw [qM₀TableK_map W₀ h01 S hcov]
  exact qConjBlkK_projR W₀ hW S k p q τ

end SymPlGH.Evaluation.Ordinary.TypedRecord
