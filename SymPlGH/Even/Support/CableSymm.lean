module

public import SymPlGH.Even.Support.BankLawCode
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.Checkerboard.CheckerboardSourceMateCube
public import SymPlGH.Problem.Native.NativeBankCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# The time reversal of the restricted cables of the crossings

Section 14 (the opposite crossings of `Q_s`; the own gate: the cable carries the COPY diagonal of the strand
through itself).

The source crossing is its own time reversal, `s(f, c; y, x) = s(x, y; c, f)` (`checkerboardSourceCrossing_turn`).
For such a passage `X` the inverse cable on the two rails is the mixed cable of the inverse of `X`
(`successiveCablePassage_conjTranspose_eq_mixed`), so its restriction to an invariant chart has projection blocks
(`restrictCable_blocks`). The atoms of a code are hermitian, so their chart in the matrix host is carried to its
conjugate by the exchange of the two rails (`codeAtomProbeChart_star_swap`); then the restriction of the inverse cable
of a time-reversal symmetric passage has symmetric blocks (`restrictCable_block_symm`), and its inverse, the passage of
the code through the strand, carries the COPY diagonal of the strand through its cable (`restrictCable_adjoint_diag`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition SymPlGH.TwoSorted Matrix
open scoped Matrix Kronecker BigOperators

/-- The inverse of a source crossing has projection blocks: it is the crossing of the conjugate transpose. -/
theorem checkerboardSourceCrossing_adjoint_blocks {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]
    {H : Matrix C C ℂ} (hH : H.IsHadamard) : CheckerboardBlockProjections (checkerboardSourceCrossing H)ᴴ := by
  rw [← checkerboardSourceCrossing_conjTranspose]
  exact checkerboardSourceCrossing_blocks hH.conjTranspose

/-- **The atoms of a code are hermitian**: the exchange of the two rails carries their chart to its conjugate. -/
theorem codeAtomProbeChart_star_swap {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
    (C₀ : NativeUniformCodeModel R side colour emb) (root : Fin C₀.split.blockCount) (i j : I)
    (k : Fin C₀.split.blockCount) :
    star (C₀.codeAtomProbeChart root (i, j) k) = C₀.codeAtomProbeChart root (j, i) k := by
  simp only [NativeUniformCodeModel.codeAtomProbeChart, NativeUniformCodeModel.codeAtomMatrix, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, star_mul', star_inv₀]
  have hα : star (C₀.codeAtomLength root) = C₀.codeAtomLength root := Complex.conj_ofReal _
  rw [hα, (C₀.split.codeAtom_hermitian k).apply j i]

section Cable

variable {A B Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]

/-- The entries of the blocks of the inverse cable of a passage on two rails. -/
theorem passageBlock_successiveCablePassage_conjTranspose (X : Matrix (A × B) (B × A) ℂ) (w u : A)
    (p p' : B × B) :
    passageBlock (successiveCablePassage X X)ᴴ w u p p' =
      star (∑ m : A, X (u, p'.1) (p.1, m) * X (m, p'.2) (p.2, w)) := by
  simp only [passageBlock, Matrix.conjTranspose_apply, successiveCablePassage, Matrix.mul_apply]

/-- For a time-reversal symmetric passage, the transpose of its inverse is its own opposite. -/
theorem oppositeProbePassage_conjTranspose_of_symm (X : Matrix (A × B) (B × A) ℂ)
    (hX : ∀ f c y x, X (f, c) (y, x) = X (x, y) (c, f)) : oppositeProbePassage Xᴴ = Xᴴ := by
  ext ⟨b, a⟩ ⟨a', b'⟩
  simp only [oppositeProbePassage, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hX a b b' a']

/-- **The inverse cable of a time-reversal symmetric passage is the mixed cable of its inverse.** -/
theorem successiveCablePassage_conjTranspose_eq_mixed (X : Matrix (A × B) (B × A) ℂ)
    (hX : ∀ f c y x, X (f, c) (y, x) = X (x, y) (c, f)) :
    (successiveCablePassage X X)ᴴ = mixedProbePassage Xᴴ Xᴴ := by
  rw [mixedProbePassage, oppositeProbePassage_conjTranspose_of_symm X hX, Matrix.conjTranspose_conjTranspose]

/-- **The restricted inverse cable of a symmetric magic passage has projection blocks** (Section 13). -/
theorem restrictCable_blocks (X : Matrix (A × B) (B × A) ℂ) (hX : ∀ f c y x, X (f, c) (y, x) = X (x, y) (c, f))
    (blocksX : CheckerboardBlockProjections Xᴴ) (J : Matrix (B × B) Z ℂ) (iso : Jᴴ * J = 1)
    (keeps : ∀ a b (v : Z → ℂ), ∃ w : Z → ℂ, passageBlock (successiveCablePassage X X)ᴴ a b *ᵥ (J *ᵥ v) = J *ᵥ w) :
    CheckerboardBlockProjections (restrictProbePassage J (successiveCablePassage X X)ᴴ) := by
  have m := mixedProbePassage_blocks Xᴴ Xᴴ blocksX blocksX
  rw [← successiveCablePassage_conjTranspose_eq_mixed X hX] at m
  exact m.restrictProbe J iso keeps

/-- **The restricted cable of a time-reversal symmetric passage has symmetric blocks** (Section 14): for a
passage `X` with `X(f, c; y, x) = X(x, y; c, f)` and a chart `J` of the two rails carried to its conjugate by their
exchange, the blocks of the restriction to `J` of the inverse cable of `X` satisfy `O_(w u)ᵀ = O_(u w)`. -/
theorem restrictCable_block_symm (X : Matrix (A × B) (B × A) ℂ)
    (hX : ∀ f c y x, X (f, c) (y, x) = X (x, y) (c, f)) (J : Matrix (B × B) Z ℂ)
    (hJ : ∀ i j k, star (J (i, j) k) = J (j, i) k) (w u : A) :
    (passageBlock (restrictProbePassage J (successiveCablePassage X X)ᴴ) w u)ᵀ =
      passageBlock (restrictProbePassage J (successiveCablePassage X X)ᴴ) u w := by
  have swapM : ∀ r r' : B × B, passageBlock (successiveCablePassage X X)ᴴ w u r'.swap r.swap =
      passageBlock (successiveCablePassage X X)ᴴ u w r r' := by
    intro r r'
    rw [passageBlock_successiveCablePassage_conjTranspose, passageBlock_successiveCablePassage_conjTranspose]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hX u r.2 r'.2 m, hX m r.1 r'.1 w]
    ring
  have term : ∀ (k k' : Z) (r r' : B × B),
      star (J r'.swap k') * passageBlock (successiveCablePassage X X)ᴴ w u r'.swap r.swap * J r.swap k =
        star (J r k) * passageBlock (successiveCablePassage X X)ᴴ u w r r' * J r' k' := by
    intro k k' r r'
    rw [swapM r r']
    obtain ⟨a, b⟩ := r
    obtain ⟨c, d⟩ := r'
    simp only [Prod.swap_prod_mk]
    rw [hJ d c k', ← hJ a b k]
    ring
  ext k k'
  rw [Matrix.transpose_apply, restrictProbePassage_block, restrictProbePassage_block]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  calc
    _ = ∑ r : B × B, ∑ r' : B × B,
          star (J r'.swap k') * passageBlock (successiveCablePassage X X)ᴴ w u r'.swap r.swap * J r.swap k := by
      rw [← Equiv.sum_comp (Equiv.prodComm B B)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Equiv.sum_comp (Equiv.prodComm B B)]
      rfl
    _ = ∑ r : B × B, ∑ r' : B × B, star (J r k) * passageBlock (successiveCablePassage X X)ᴴ u w r r' * J r' k' :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => term k k' r r'
    _ = _ := Finset.sum_comm

end Cable

end SymPlGH.Even.Support
