module

public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Tensor products and supported carrier maps

A successive carrier passage contracts one intermediate probe
label. Its blocks are sums of tensor products, so two supported
host inclusions can be passed simultaneously. A natural host map
then has the same naturality law in the smaller charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {D X Y Z U V W : Type*} [Fintype D]

/-- The intermediate probe colour is summed between the two
ordered carrier blocks. -/
theorem passageBlock_successiveCarrierPassage
    (A : Matrix (X×D) (D×X) ℂ) (B : Matrix (Y×D) (D×Y) ℂ) (out input : D) :
    passageBlock (successiveCarrierPassage A B) out input =
      ∑ h, passageBlock A h input ⊗ₖ passageBlock B out h := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simpa only [passageBlock,Matrix.sum_apply,Matrix.kronecker_apply] using
    successiveCarrierPassage_apply A B x y out input u v

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

/-- Two compatible carrier charts pass the whole original
probe through their ordered product. -/
theorem successiveCarrierPassage_hostChart_slide
    (A : Matrix (X×D) (D×X) ℂ) (B : Matrix (Y×D) (D×Y) ℂ)
    (A' : Matrix (U×D) (D×U) ℂ) (B' : Matrix (V×D) (D×V) ℂ)
    (J : Matrix X U ℂ) (K : Matrix Y V ℂ)
    (left : ∀ a b, passageBlock A a b * J = J * passageBlock A' a b)
    (right : ∀ a b, passageBlock B a b * K = K * passageBlock B' a b) (a b : D) :
    passageBlock (successiveCarrierPassage A B) a b * (J ⊗ₖ K) =
       (J ⊗ₖ K) * passageBlock (successiveCarrierPassage A' B') a b := by
  simp only [passageBlock_successiveCarrierPassage,Matrix.sum_mul,Matrix.mul_sum,
    ← Matrix.mul_kronecker_mul,left,right]

variable [Fintype Z] [Fintype W] [DecidableEq W] [DecidableEq D]

omit [Fintype Y] [Fintype V] in
/-- Naturality with a fixed spectator transports to supported
source and target charts whenever the coupon agrees on them. -/
theorem matrixCarrierNaturality_of_chart
    (A : Matrix (X×D) (D×X) ℂ) (B : Matrix (Z×D) (D×Z) ℂ)
    (A' : Matrix (U×D) (D×U) ℂ) (B' : Matrix (W×D) (D×W) ℂ)
    (M : Matrix Z X ℂ) (M' : Matrix W U ℂ)
    (J : Matrix X U ℂ) (K : Matrix Z W ℂ) (isometry : Kᴴ*K=1)
    (natural : B * ((1 : Matrix D D ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix D D ℂ)) * A)
    (chart : M*J=K*M')
    (source : ∀ a b, passageBlock A a b * J = J * passageBlock A' a b)
    (target : ∀ a b, passageBlock B a b * K = K * passageBlock B' a b) :
    B' * ((1 : Matrix D D ℂ) ⊗ₖ M') = (M' ⊗ₖ (1 : Matrix D D ℂ)) * A' := by
  rw [matrixCarrierNaturality_iff_block] at natural ⊢
  intro a b
  have move : K * (passageBlock B' a b * M') = K * (M' * passageBlock A' a b) := by
    rw [← Matrix.mul_assoc K,← target,Matrix.mul_assoc (passageBlock B a b),← chart]
    rw [← Matrix.mul_assoc (passageBlock B a b),natural,Matrix.mul_assoc M,source,
      ← Matrix.mul_assoc M,chart,Matrix.mul_assoc K]
  have cancel := congrArg (Kᴴ * ·) move
  rwa [← Matrix.mul_assoc Kᴴ K,← Matrix.mul_assoc Kᴴ K,isometry,Matrix.one_mul,Matrix.one_mul] at cancel

end SymPlGH.CopyPartition
