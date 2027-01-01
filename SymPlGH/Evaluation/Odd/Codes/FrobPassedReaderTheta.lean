module

public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader

/-!
# The reader of a pair carrier by a passed partition with self-adjoint orthogonal points (Lemma 15.17)

See Lemma 15.17.

A COPY code passing the first letter, brought to its reference points and acted on there by `Q_l` summing to the
identity, natural for every code by the braid relation at the reference points, is a reader of the pair carrier when
its passed partition `Θ_x = Σ_l Q_l (S_(ι l, x) ⊗ 1)` consists of self-adjoint orthogonal idempotents
(`Reader.ofPassedPartitionΘ`): the passed partition sums to the identity by the row sums of the magic passage and is
natural by `refPassedPartition_natural`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y₁ Y₂ Λ : Type} [Fintype Y₁]
  [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Λ] [DecidableEq Λ]

/-- **The reader of a pair carrier by a passed partition of self-adjoint orthogonal idempotents** (Lemma 15.17). -/
def Reader.ofPassedPartitionΘ (V₁ : F.Carrier Y₁) (V₂ : F.Carrier Y₂) (s : σ) (copy : (F.code s).IsCopy)
    (ι : Λ → (F.code s).H) (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (thetaHerm : ∀ x, (refPassedPartition (V₁.pass s) ι Q x).IsHermitian)
    (thetaOrth : ∀ x x', refPassedPartition (V₁.pass s) ι Q x * refPassedPartition (V₁.pass s) ι Q x' =
      if x = x' then refPassedPartition (V₁.pass s) ι Q x else 0)
    (hQs : ∑ l, Q l = 1)
    (M : ∀ t, Matrix (Λ × (F.code t).H) ((F.code t).H × Λ) ℂ)
    (href : ∀ t l' u i y, F.T t s (ι l', u) (i, y) = ∑ l, if y = ι l then M t (l', u) (i, l) else 0)
    (hQ : ∀ t a c l, passageBlock ((V₁.tensor V₂).pass t) a c * Q l =
      ∑ h₁, ∑ h₂, ∑ l', M t (l', h₂) (h₁, l) •
        (Q l' * (passageBlock (V₁.pass t) h₁ c ⊗ₖ passageBlock (V₂.pass t) a h₂))) :
    F.Reader (V₁.tensor V₂) s where
  copy := copy
  proj := refPassedPartition (V₁.pass s) ι Q
  herm := thetaHerm
  orth := thetaOrth
  sum := refPassedPartition_sum ((V₁.laws s).magic_of_isCopy copy) hQs
  natural t := refPassedPartition_natural (V₁.braid t s) (href t) (hQ t)

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
