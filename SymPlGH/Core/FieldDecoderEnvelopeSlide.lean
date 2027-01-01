module

public import SymPlGH.Core.FieldDecoderOwnColumns
public import SymPlGH.Core.CarrierPassageTensorBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The field decoder read through the envelope of its field range

See Section 14. In the field packet `X_f = W ⊗ Y_f` the field carrier `Y_f` is
replaced by a current through an isometric envelope `S : Y_f → M`, and the decoder `k_f` by `k' = k_f (I ⊗ S^*)`
(Section 14). When every block of a passage of the current carries the envelope as the block of the passage of `Y_f`,
`B_(a b) S = S χ_(a b)`, the squares of `k_f` give those of `k'` (Section 14: `q' (I_A ⊗ S) = (S ⊗ I_A) q`, so `k'`
has the opposite square for `q'`, and `k'^* e_x = S k_f^* e_x` is fixed by the new own passage).

* `fieldPacketDecoder_mul_envelope`: `k_f (I ⊗ S^*)` is the product decoder of the charts `J` and `K S^*`.
* `passageBlock_adjoint_slide`: the adjoint envelope slides the other way, the blocks being Hermitian.
* `decoder_envelope_opposite`, `decoder_envelope_ownColumns`: the two squares of `k'`.
* `decoderRows_own_of_columns`: the own root square on the rows of a decoder, from its matched columns.
* `decoderRows_opposite_of_square`: the opposite square on the rows of a decoder.
-/

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {I X Y M : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]

omit [DecidableEq Y] [Fintype M] [DecidableEq M] in
/-- **The decoder on the current** (Section 14): `k_f (I ⊗ S^*)` is the product decoder of the charts `J` and
`K S^*`. -/
theorem fieldPacketDecoder_mul_envelope (J : Matrix I X ℂ) (K : Matrix I Y ℂ) (S : Matrix M Y ℂ) (s : ℂ) :
    fieldPacketDecoder J K s * ((1 : Matrix X X ℂ) ⊗ₖ Sᴴ) = fieldPacketDecoder J (K * Sᴴ) s := by
  rw [fieldPacketDecoder, fieldPacketDecoder, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq M] in
/-- **The adjoint envelope slides the other way** (Section 14): if `B_(a b) S = S χ_(a b)` with Hermitian blocks,
then `χ_(a b) S^* = S^* B_(a b)`. -/
theorem passageBlock_adjoint_slide {D : Type} (B : Matrix (M × D) (D × M) ℂ) (χ : Matrix (Y × D) (D × Y) ℂ)
    (S : Matrix M Y ℂ) (hB : ∀ a b, (passageBlock B a b).IsHermitian)
    (hχ : ∀ a b, (passageBlock χ a b).IsHermitian)
    (slide : ∀ a b, passageBlock B a b * S = S * passageBlock χ a b) (a b : D) :
    passageBlock χ a b * Sᴴ = Sᴴ * passageBlock B a b := by
  have e := congrArg Matrix.conjTranspose (slide a b)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hB a b).eq, (hχ a b).eq] at e
  exact e.symm

omit [DecidableEq Y] [DecidableEq M] in
/-- **The opposite square of the decoder on the current** (Section 14): if `k_f` intertwines the opposite passage of
`W ⊗ Y_f` with the crossing and the adjoint envelope carries the passage of the current to that of `Y_f`, then
`k' = k_f (I ⊗ S^*)` intertwines the opposite passage of `W ⊗ M` with the crossing. -/
theorem decoder_envelope_opposite {Xc : Type} [Fintype Xc] [DecidableEq Xc] (cross : Matrix (I × I) (I × I) ℂ)
    (Dm : Matrix I (Xc × Y) ℂ) (A : Matrix (Xc × I) (I × Xc) ℂ) (χ : Matrix (Y × I) (I × Y) ℂ)
    (B : Matrix (M × I) (I × M) ℂ) (S : Matrix M Y ℂ)
    (square : cross * ((1 : Matrix I I ℂ) ⊗ₖ Dm) = (Dm ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage A χ)
    (slide : ∀ a b, passageBlock χ a b * Sᴴ = Sᴴ * passageBlock B a b) :
    cross * ((1 : Matrix I I ℂ) ⊗ₖ (Dm * ((1 : Matrix Xc Xc ℂ) ⊗ₖ Sᴴ))) =
      ((Dm * ((1 : Matrix Xc Xc ℂ) ⊗ₖ Sᴴ)) ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage A B := by
  rw [matrixCarrierNaturality_iff_block] at square ⊢
  intro a b
  have h := successiveCarrierPassage_hostChart_slide A χ A B (1 : Matrix Xc Xc ℂ) Sᴴ
    (fun a b => by rw [Matrix.mul_one, Matrix.one_mul]) slide a b
  rw [← Matrix.mul_assoc, square a b, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

omit [DecidableEq Y] [DecidableEq M] in
/-- **The own matched columns of the decoder on the current** (Section 14): `k'^* e_i = (I ⊗ S) k_f^* e_i`, and the
own passage of `W ⊗ M` carries `I ⊗ S` as that of `W ⊗ Y_f`, so the matched columns of `k_f` give those of
`k'`. -/
theorem decoder_envelope_ownColumns {Xc : Type} [Fintype Xc] [DecidableEq Xc]
    (Dm : Matrix I (Xc × Y) ℂ) (A : Matrix (Xc × I) (I × Xc) ℂ) (χ : Matrix (Y × I) (I × Y) ℂ)
    (B : Matrix (M × I) (I × M) ℂ) (S : Matrix M Y ℂ)
    (own : ∀ a i, passageBlock (successiveCarrierPassage A χ) a i *ᵥ Dmᴴ.col i =
      if a = i then Dmᴴ.col i else 0)
    (slide : ∀ a b, passageBlock B a b * S = S * passageBlock χ a b) (a i : I) :
    passageBlock (successiveCarrierPassage A B) a i *ᵥ (Dm * ((1 : Matrix Xc Xc ℂ) ⊗ₖ Sᴴ))ᴴ.col i =
      if a = i then (Dm * ((1 : Matrix Xc Xc ℂ) ⊗ₖ Sᴴ))ᴴ.col i else 0 := by
  have adj : (Dm * ((1 : Matrix Xc Xc ℂ) ⊗ₖ Sᴴ))ᴴ = ((1 : Matrix Xc Xc ℂ) ⊗ₖ S) * Dmᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose]
  have col : (((1 : Matrix Xc Xc ℂ) ⊗ₖ S) * Dmᴴ).col i = ((1 : Matrix Xc Xc ℂ) ⊗ₖ S) *ᵥ Dmᴴ.col i := by
    funext p
    simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h := successiveCarrierPassage_hostChart_slide A B A χ (1 : Matrix Xc Xc ℂ) S
    (fun a b => by rw [Matrix.mul_one, Matrix.one_mul]) slide a i
  rw [adj, col, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, own a i]
  split <;> simp

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M] in
/-- **The own root square on the rows of a decoder** (Section 14): for a passage of projections, matched
columns `B_(a i) k^* e_i = [a = i] k^* e_i` give the rows `e_j^* k B_(j i) = [i = j] e_i^* k`: the diagonal block
fixes the column, and the blocks of one row are orthogonal. -/
theorem decoderRows_own_of_columns {Z : Type} [Fintype Z] [DecidableEq Z] (P : Matrix (Z × I) (I × Z) ℂ)
    (blocks : CheckerboardBlockProjections P) (k : Matrix I Z ℂ)
    (col : ∀ a i, passageBlock P a i *ᵥ kᴴ.col i = if a = i then kᴴ.col i else 0) (j i : I) :
    k j ᵥ* passageBlock P j i = if i = j then k i else 0 := by
  have fixed : passageBlock P j j *ᵥ kᴴ.col j = kᴴ.col j := by
    have e := col j j
    rwa [ite_eq_left rfl] at e
  have key : passageBlock P j i *ᵥ kᴴ.col j = if i = j then kᴴ.col j else 0 := by
    rw [← fixed, Matrix.mulVec_mulVec, blocks.rowProduct j i j]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, fixed]
    · rw [ite_eq_right h, ite_eq_right h, Matrix.zero_mulVec]
  have hstar : star (kᴴ.col j) = k j := by
    funext z
    simp [Matrix.col_apply, Matrix.conjTranspose_apply]
  have e : k j ᵥ* passageBlock P j i = star (passageBlock P j i *ᵥ kᴴ.col j) := by
    rw [Matrix.star_mulVec, (blocks.hermitian j i).eq, hstar]
  rw [e, key]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, hstar]
  · rw [ite_eq_right h, ite_eq_right h, star_zero]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M] in
/-- **The opposite square on the rows of a decoder** (Section 14): the identity
`cross (I ⊗ k) = (k ⊗ I) L` read at the output colours `(c, f)` and the input colour `x` of the passing strand. -/
theorem decoderRows_opposite_of_square {Z : Type} [Fintype Z] [DecidableEq Z] (cross : Matrix (I × I) (I × I) ℂ)
    (k : Matrix I Z ℂ) (L : Matrix (Z × I) (I × Z) ℂ)
    (square : cross * ((1 : Matrix I I ℂ) ⊗ₖ k) = (k ⊗ₖ (1 : Matrix I I ℂ)) * L) (x f c : I) :
    ∑ y : I, cross (c, f) (x, y) • k y = k c ᵥ* passageBlock L f x := by
  funext z
  have e := congrFun (congrFun square (c, f)) (x, z)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right hb)
    (fun h => absurd (Finset.mem_univ x) h)] at e
  simp only [ite_true] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, passageBlock]
  exact e

end SymPlGH.CopyPartition
