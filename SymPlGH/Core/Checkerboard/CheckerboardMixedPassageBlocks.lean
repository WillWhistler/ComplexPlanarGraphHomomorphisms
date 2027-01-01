module

public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Core.RestrictedMixedProbeCable

/-!
# Mixed passage blocks on an invariant matrix current

Each block of the mixed cable acts by left and right multiplication
on the matrix host. The two independent column resolutions give
the projection law before compression.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix Classical

variable {I D X : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- Two unitary probe passages with projection blocks give the
mixed cable the same orthogonal resolutions on the matrix host. -/
theorem mixedProbePassage_blocks
    (A B : Matrix (I × D) (D × I) ℂ)
    (left : CheckerboardBlockProjections A) (right : CheckerboardBlockProjections B) :
    CheckerboardBlockProjections (mixedProbePassage A B) := by
  let R := mixedProbePassage A B
  obtain ⟨iso,coiso⟩ := mixedProbePassage_unitary A B left.unitary.1 left.unitary.2 right.unitary.1 right.unitary.2
  refine checkerboardBlockProjections_of_unitary_blocks R iso coiso ?_ ?_
  · intro j i
    ext ⟨u,v⟩ ⟨x,y⟩
    change star (R ((x,y),j) (i,(u,v))) = R ((u,v),j) (i,(x,y))
    simp only [R, mixedProbePassage_apply, star_sum, star_mul]
    apply Finset.sum_congr rfl
    intro k _
    have hA := congrFun (congrFun (left.hermitian k i) u) x
    have hB := congrFun (congrFun (right.hermitian k j) y) v
    rw [Matrix.conjTranspose_apply] at hA hB
    rw [hA, hB]
    ring
  · intro j i
    show passageBlock R j i * passageBlock R j i = passageBlock R j i
    apply Matrix.mulVec_injective
    funext v
    let M : Matrix I I ℂ := Matrix.of fun a b => v (a,b)
    change _ *ᵥ entries M = _ *ᵥ entries M
    rw [← Matrix.mulVec_mulVec, mixedProbePassage_block_mulVec, mixedProbePassage_block_mulVec]
    apply congrArg entries
    rw [mixedProbeBlock_apply A B i j (mixedProbeBlock A B i j M), mixedProbeBlock_apply A B i j M]
    calc
      _ = ∑ k, ∑ m, (passageBlock A k i * passageBlock A m i) * M *
          (passageBlock B m j * passageBlock B k j) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [left.columnProduct, ite_mul, Matrix.zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, (right.idempotent _ _).eq]

variable [Fintype X] [DecidableEq X]

/-- A mixed passage restricts its projection laws to a common
invariant isometric host chart. -/
theorem CheckerboardBlockProjections.restrictProbe
    {R : Matrix (I × D) (D × I) ℂ}
    (blocks : CheckerboardBlockProjections R) (J : Matrix I X ℂ) (iso : Jᴴ * J = 1)
    (keeps : ∀ a b (v : X → ℂ), ∃ w : X → ℂ, passageBlock R a b *ᵥ (J *ᵥ v) = J *ᵥ w) :
    CheckerboardBlockProjections (restrictProbePassage J R) := by
  have unitary := restrictProbePassage_unitary J iso R blocks.unitary.1 keeps
  refine checkerboardBlockProjections_of_unitary_blocks _ unitary.1 unitary.2 ?_ ?_
  · intro a b
    rw [restrictProbePassage_block]
    change (Jᴴ * passageBlock R a b * J)ᴴ = Jᴴ * passageBlock R a b * J
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (blocks.hermitian a b).eq, Matrix.mul_assoc]
  · intro a b
    let P := passageBlock R a b
    have slide : P * J = J * (Jᴴ * P * J) := restrictProbePassage_block_slide J iso R keeps a b
    show passageBlock (restrictProbePassage J R) a b * passageBlock (restrictProbePassage J R) a b =
      passageBlock (restrictProbePassage J R) a b
    simp only [restrictProbePassage_block]
    change (Jᴴ * P * J) * (Jᴴ * P * J) = Jᴴ * P * J
    calc
      _ = Jᴴ * (P * (J * (Jᴴ * P * J))) := by simp only [Matrix.mul_assoc]
      _ = Jᴴ * ((P * P) * J) := by rw [← slide, Matrix.mul_assoc P P]
      _ = _ := by rw [show P * P = P from (blocks.idempotent a b).eq, Matrix.mul_assoc]

end SymPlGH.CopyPartition
