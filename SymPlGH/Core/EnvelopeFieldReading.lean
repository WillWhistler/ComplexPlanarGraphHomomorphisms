module

public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The squares of a field reading through the envelope of its current

Section 14. The field carrier `Y_f` is
replaced by its current through the envelope `S = J_b^* V` of the field range `V` in the chart `J_b` of the current,
and the field reading `K` by `K S^*`. The passage of the opposite strand through the current, restricted to the chart,
carries `S` as the passage of the field range, so the copied columns of the field stay matched; the own passage of the
current carries `S` as the passage of the field, so a slide of `K` through the field passage becomes a slide of
`K S^*` through the own passage of the current.

* `envelopeField_ownColumns`: the matched columns of `K S^*`.
* `envelopeField_slide`: the slide of `K S^*`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

variable {X M Y P : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype Y] [DecidableEq Y]
  [Fintype P] [DecidableEq P]

omit [DecidableEq X] [DecidableEq M] [DecidableEq Y] [Fintype P] in
/-- **The matched columns of an enveloped field reading** (Section 14): when the chart `J_b` of the current contains
the field range `V`, and the cable `Dm` carries `V` as its restriction to `V` with the copied columns `K^* e_i`, the
restriction of `Dm` to the current carries the columns of `(K S^*)^* = S K^*` the same way. -/
theorem envelopeField_ownColumns (Jb : Matrix X M ℂ) (V : Matrix X Y ℂ) (K : Matrix P Y ℂ)
    (Dm : Matrix (X × P) (P × X) ℂ) (contained : Jb * Jbᴴ * V = V)
    (vSlide : ∀ a i, passageBlock Dm a i * V = V * passageBlock (restrictProbePassage V Dm) a i)
    (copied : ∀ a i, passageBlock (restrictProbePassage V Dm) a i *ᵥ Kᴴ.col i = if a = i then Kᴴ.col i else 0)
    (a i : P) :
    passageBlock (restrictProbePassage Jb Dm) a i *ᵥ (K * (Jbᴴ * V)ᴴ)ᴴ.col i =
      if a = i then (K * (Jbᴴ * V)ᴴ)ᴴ.col i else 0 := by
  have slide := vSlide a i
  have carry : passageBlock (restrictProbePassage Jb Dm) a i * (Jbᴴ * V) =
      (Jbᴴ * V) * passageBlock (restrictProbePassage V Dm) a i := by
    rw [restrictProbePassage_block]
    calc Jbᴴ * passageBlock Dm a i * Jb * (Jbᴴ * V) = Jbᴴ * (passageBlock Dm a i * (Jb * Jbᴴ * V)) := by
          simp only [Matrix.mul_assoc]
      _ = Jbᴴ * (passageBlock Dm a i * V) := by rw [contained]
      _ = (Jbᴴ * V) * passageBlock (restrictProbePassage V Dm) a i := by rw [slide, Matrix.mul_assoc]
  have column : (K * (Jbᴴ * V)ᴴ)ᴴ.col i = (Jbᴴ * V) *ᵥ Kᴴ.col i := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    funext m
    simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [column, Matrix.mulVec_mulVec, carry, ← Matrix.mulVec_mulVec, copied a i]
  split_ifs
  · rfl
  · rw [Matrix.mulVec_zero]

omit [DecidableEq X] [DecidableEq M] [DecidableEq Y] [DecidableEq P] in
/-- **The slide of an enveloped field reading** (Section 14): if the own passage `Own` of the current carries the
envelope `S = J_b^* V` as the field passage `F`, both with Hermitian blocks, and the reading `K` slides through `F`
along `Q`, then `K S^*` slides through `Own` along `Q`. -/
theorem envelopeField_slide (Jb : Matrix X M ℂ) (V : Matrix X Y ℂ) (K : Matrix P Y ℂ)
    (Own : Matrix (M × P) (P × M) ℂ) (F : Matrix (Y × P) (P × Y) ℂ) (Q : P → P → Matrix P P ℂ)
    (sSlide : ∀ z x, passageBlock Own z x * (Jbᴴ * V) = (Jbᴴ * V) * passageBlock F z x)
    (ownHerm : ∀ z x, (passageBlock Own z x).IsHermitian) (fHerm : ∀ z x, (passageBlock F z x).IsHermitian)
    (kSlide : ∀ v y, Q v y * K = K * passageBlock F v y) (v y : P) :
    Q v y * (K * (Jbᴴ * V)ᴴ) = (K * (Jbᴴ * V)ᴴ) * passageBlock Own v y := by
  have adj : (Jbᴴ * V)ᴴ * passageBlock Own v y = passageBlock F v y * (Jbᴴ * V)ᴴ := by
    have h := congrArg Matrix.conjTranspose (sSlide v y)
    simp only [Matrix.conjTranspose_mul, (ownHerm v y).eq, (fHerm v y).eq] at h
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  rw [← Matrix.mul_assoc, kSlide, Matrix.mul_assoc, ← adj, Matrix.mul_assoc]

end SymPlGH.CopyPartition
