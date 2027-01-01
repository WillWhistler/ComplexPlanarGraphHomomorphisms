module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode

/-!
# The mixed point flips of a code realized in an opened word (Lemma 15.17)

Section 15 (the mixed point flip), Section 15 (the readers
at the copied points are the class indicators), Theorem 15.11.

A reference point `r` of an outer code crosses a code realized in an opened word literally as soon as the reader of the
opened word at `r`, the block `B_(r r)` of the passage of the outer code through the opened word, fixes the range of
the code (`oldMix_flip_of_pointBlock`). Indeed the blocks `B_(x r)` at the input `r` are orthogonal projections, so
`B_(r r) F = F` gives `B_(x r) F = B_(x r) B_(r r) F = 0` for `x ≠ r`, and the restriction of the passage to the code
reads these blocks. A reader fixing the whole range of the isometry fixes the range of the code
(`oldMix_flip_of_pointBlock_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **A passage crosses at a point literally on a subspace when its blocks at that input fix it**: from
`B_(x r) Q = [x = r] Q` for all outputs `x`, the passage carries `e_r ⊗ v` to `v ⊗ e_r` on the range of `Q`. -/
theorem flip_of_passageBlock {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    (Mx : Matrix (H × O) (O × H) ℂ) (r : O) (Q : Matrix H H ℂ)
    (h : ∀ x, passageBlock Mx x r * Q = if x = r then Q else 0) :
    Mx * (Matrix.single r () (1 : ℂ) ⊗ₖ Q) = (Q ⊗ₖ Matrix.single r () (1 : ℂ)).submatrix id (Equiv.prodComm _ _) := by
  ext ⟨h₁, x⟩ ⟨u, h₂⟩
  have e := congrFun (congrFun (h x) h₁) h₂
  simp only [Matrix.mul_apply, passageBlock] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp only [kroneckerMap_apply, Matrix.single_apply_same, one_mul, Matrix.submatrix_apply, id,
      Equiv.prodComm_apply, Prod.swap]
    rw [e]
    by_cases hx : x = r
    · subst hx
      simp [Matrix.single_apply_same]
    · simp [hx, Matrix.single_apply_of_ne, Ne.symm hx]
  · intro x' _ hx'
    simp [Ne.symm hx']
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- The blocks of the passage of an outer code through a code realized in an opened word are the compressions of its
blocks through the opened word. -/
theorem passageBlock_oldMix (K : FrobCode) (w : List (Fin (Charged.dLetters period)))
    (emb : Matrix (openedIdx S w) K.H ℂ) (o : Bool) (x y : S.outer.X o) :
    passageBlock (oldMix S K w emb o) x y = embᴴ * passageBlock (oldCable S o w) x y * emb := by
  have e : oldMix S K w emb o = restrictProbePassage emb (oldCable S o w) := by
    rw [restrictProbePassage_eq_kron]
    unfold oldMix
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [e]
  rfl

/-- **The mixed point flip from the reader at the point** (Section 15): if the block at `(r, r)` of the
passage of the outer code `o` through the opened word fixes the range `emb P embᴴ` of the code, the point `r` crosses
the code literally. -/
theorem oldMix_flip_of_pointBlock (K : FrobCode) (w : List (Fin (Charged.dLetters period)))
    (emb : Matrix (openedIdx S w) K.H ℂ) (embIso : embᴴ * emb = 1) (o : Bool) (r : S.outer.X o)
    (hfix : passageBlock (oldCable S o w) r r * (emb * K.P * embᴴ) = emb * K.P * embᴴ) :
    oldMix S K w emb o * (Matrix.single r () (1 : ℂ) ⊗ₖ K.P) =
      (K.P ⊗ₖ Matrix.single r () (1 : ℂ)).submatrix id (Equiv.prodComm _ _) := by
  apply flip_of_passageBlock
  intro x
  have slide : emb * K.P = emb * K.P * embᴴ * emb := by
    rw [Matrix.mul_assoc (emb * K.P), embIso, Matrix.mul_one]
  have core : embᴴ * (emb * K.P * embᴴ) * emb = K.P := by
    simp only [← Matrix.mul_assoc]
    rw [embIso, Matrix.one_mul, Matrix.mul_assoc, embIso, Matrix.mul_one]
  have key : embᴴ * passageBlock (oldCable S o w) x r * emb * K.P =
      embᴴ * (passageBlock (oldCable S o w) x r * (emb * K.P * embᴴ)) * emb := by
    rw [Matrix.mul_assoc (embᴴ * passageBlock (oldCable S o w) x r) emb K.P, slide]
    simp only [Matrix.mul_assoc, embIso, Matrix.mul_one]
  rw [passageBlock_oldMix, key]
  by_cases hx : x = r
  · subst hx
    rw [hfix, core, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  · have hcol := ((oldCarrier S w).magic o).columnProduct r x r
    rw [ite_eq_right_iff.mpr (fun h => absurd h hx)] at hcol
    rw [ite_eq_right_iff.mpr (fun h => absurd h hx), ← hfix, ← Matrix.mul_assoc (passageBlock (oldCable S o w) x r),
      hcol, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

/-- **The mixed point flip from a reader fixing the range of the isometry**: if the block at `(r, r)` fixes
`emb embᴴ`, the point `r` crosses the code literally. -/
theorem oldMix_flip_of_pointBlock_range (K : FrobCode) (w : List (Fin (Charged.dLetters period)))
    (emb : Matrix (openedIdx S w) K.H ℂ) (embIso : embᴴ * emb = 1) (o : Bool) (r : S.outer.X o)
    (hfix : passageBlock (oldCable S o w) r r * (emb * embᴴ) = emb * embᴴ) :
    oldMix S K w emb o * (Matrix.single r () (1 : ℂ) ⊗ₖ K.P) =
      (K.P ⊗ₖ Matrix.single r () (1 : ℂ)).submatrix id (Equiv.prodComm _ _) := by
  apply oldMix_flip_of_pointBlock S K w emb embIso o r
  have e : emb * K.P * embᴴ = emb * embᴴ * (emb * K.P * embᴴ) := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc emb embᴴ emb, embIso, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc, hfix]

end SymPlGH.Evaluation.Odd.Record
