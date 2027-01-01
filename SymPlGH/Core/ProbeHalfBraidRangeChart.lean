module

public import SymPlGH.Core.ProbeHalfBraidMatrices

/-!
# Restrict probe passages to a supported host

Compression by an isometric chart gives the unique restriction
when every block preserves its range. Both probe types use the
same host chart, so no choice of an intermediate support enters
the resulting half-braid.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {P Q X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Compress the ordinary host, retaining both probe indices. -/
def restrictProbePassage (J : Matrix X Y ℂ) (R : Matrix (X×P) (P×X) ℂ) :
    Matrix (Y×P) (P×Y) ℂ :=
  Matrix.of fun i j => (Jᴴ * passageBlock R i.2 j.1 * J) i.1 j.2

omit [Fintype Y] [DecidableEq Y] in
/-- The blocks of the restricted probe passage are the compressions `J* R(a, b) J`. -/
theorem restrictProbePassage_block (J : Matrix X Y ℂ) (R : Matrix (X×P) (P×X) ℂ) (a b : P) :
    passageBlock (restrictProbePassage J R) a b = Jᴴ * passageBlock R a b * J := rfl

/-- A compressed block intertwines the original block through the
chart, provided that the latter preserves its full range. -/
theorem restrictProbePassage_block_slide (J : Matrix X Y ℂ) (iso : Jᴴ*J = 1)
    (R : Matrix (X×P) (P×X) ℂ)
    (keeps : ∀ a b (v : Y → ℂ), ∃ w : Y → ℂ, passageBlock R a b *ᵥ (J *ᵥ v) = J *ᵥ w)
    (a b : P) :
    passageBlock R a b * J = J * passageBlock (restrictProbePassage J R) a b := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨w, move⟩ := keeps a b v
  simp only [← Matrix.mulVec_mulVec, restrictProbePassage_block, Matrix.mul_assoc, move]
  rw [Matrix.mulVec_mulVec w Jᴴ J, iso, Matrix.one_mulVec]

variable [Fintype P] [Fintype Q]

/-- Restriction of the half-braid on the shared invariant host
range, with the original probe-probe crossing. -/
theorem ProbeHalfBraid.restrict_ranges
    {C : Matrix (Q×P) (P×Q) ℂ} {R : Matrix (X×P) (P×X) ℂ} {S : Matrix (X×Q) (Q×X) ℂ}
    (braid : ProbeHalfBraid C R S) (J : Matrix X Y ℂ) (iso : Jᴴ*J = 1)
    (r : ∀ a b (v : Y → ℂ), ∃ w : Y → ℂ, passageBlock R a b *ᵥ (J *ᵥ v) = J *ᵥ w)
    (s : ∀ a b (v : Y → ℂ), ∃ w : Y → ℂ, passageBlock S a b *ᵥ (J *ᵥ v) = J *ᵥ w) :
    ProbeHalfBraid C (restrictProbePassage J R) (restrictProbePassage J S) :=
  braid.restrict J iso (restrictProbePassage_block_slide J iso R r) (restrictProbePassage_block_slide J iso S s)

end SymPlGH.CopyPartition
