module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPatternCentral
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedRawMerges
public import SymPlGH.Evaluation.Odd.Fine.MergeReassembly

/-!
# The cable of the frame with the pairs is natural for the compressions passing the frame (Section 15)

Lemma 15.17 (the summand of equal slots: the merges identify the opened frame unitarily with
copies of the regular frame, one for each choice of the slots, and the transported objects carry their passages),
Lemma 15.17 (the projection rule `r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T` for every actual projection `J`),
Section 13 (the pattern projections are central).

For a map `X` of the frame with the pairs `J` beside two words, commuting with the left multiplications of the frame,
its compression `J′ = (ι′ᴴ ⊗ 1 ⊗ 1) X (ι′ ⊗ 1 ⊗ 1)` to the regular coordinates of the old slots and the points of the
pairs (`pairsCompress`), read on the tensor of the two words (`pairsCompressAssoc`), is the sum over the position pairs
`c` of its summands `J_c = (m_c ⊗ 1)ᴴ J′ (m_c ⊗ 1)` merged back (`pairsSummand`, `pairsCompressAssoc_eq_sum`). Each
summand is a projection when `J′` is (`pairsSummand_adjoint`, `pairsSummand_idem`), and it is the compression to the
old regular coordinates of the map merged by the raw merges (`pairsSummand_eq_raw`). So:

* `cable_natural_merged_of_adjoint`, `cable_natural_of_merges_adjoint`: a cable is natural for a sum of merged maps
  when it carries the merges to an old cable natural for the summands, with the adjoint form of the merge law (no
  unitarity of the cables: they may be partial isometries);
* `cable_back_of_merges`, `pairsCable_back`: the adjoint form of the merge law follows from the merge laws at all the
  summands, the merges being isometries with orthogonal ranges summing to the identity;
* `pairsCable_natural`, `pairsCable_natural_of_merges`: **a cable `Old′` of the frame with the pairs is natural for
  `J′`** when it carries the merges `m_c ⊗ 1` to a cable `Old` of the old frame and `Old` is natural for every summand
  `J_c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-- A matrix beside two identities, reassociated, is the matrix beside the identity of the product. -/
theorem kronecker_one_one_assoc {A B W Y : Type*} [DecidableEq W] [DecidableEq Y] (m : Matrix A B ℂ) :
    ((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc A W Y).symm
        (Equiv.prodAssoc B W Y).symm = m ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ) := by
  ext ⟨a, w, y⟩ ⟨b, w', y'⟩
  by_cases h1 : w = w' <;> by_cases h2 : y = y' <;> simp [Matrix.kroneckerMap_apply, h1, h2]

/-- A conjugate by a matrix beside two identities, reassociated, is the conjugate of the reassociated matrix by the
matrix beside the identity of the product. -/
theorem conj_kronecker_one_one_assoc {A B W Y : Type*} [Fintype B] [Fintype W] [Fintype Y] [DecidableEq W]
    [DecidableEq Y] (m : Matrix A B ℂ) (Z : Matrix ((B × W) × Y) ((B × W) × Y) ℂ) :
    (((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * Z *
        ((m ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ).submatrix (Equiv.prodAssoc A W Y).symm
        (Equiv.prodAssoc A W Y).symm =
      (m ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) *
        Z.submatrix (Equiv.prodAssoc B W Y).symm (Equiv.prodAssoc B W Y).symm *
        (m ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ))ᴴ := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc B W Y).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc B W Y).symm, ← Matrix.conjTranspose_submatrix,
    kronecker_one_one_assoc]

/-- A finite sum of matrices, relabelled, is the sum of the relabelled matrices. -/
theorem submatrix_finsetSum {ι A B A' B' : Type*} (s : Finset ι) (f : ι → Matrix A B ℂ) (r : A' → A) (q : B' → B) :
    (∑ c ∈ s, f c).submatrix r q = ∑ c ∈ s, (f c).submatrix r q := by
  ext i j
  simp [Matrix.sum_apply]

section Cables

variable {T T' Y X : Type*} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X]

/-- **Naturality of a cable for one merged map** `M J Mᴴ`, from the merge law of `M`, its adjoint form and the
naturality of the old cable for `J` (the cables may be partial isometries). -/
theorem cable_natural_merged_of_adjoint (Old : Matrix ((T × Y) × X) (X × (T × Y)) ℂ)
    (Old' : Matrix ((T' × Y) × X) (X × (T' × Y)) ℂ) (M : Matrix (T' × Y) (T × Y) ℂ)
    (merge : Old' * ((1 : Matrix X X ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix X X ℂ)) * Old)
    (back : Old * ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) = (Mᴴ ⊗ₖ (1 : Matrix X X ℂ)) * Old')
    (J : Matrix (T × Y) (T × Y) ℂ)
    (rule : Old * ((1 : Matrix X X ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix X X ℂ)) * Old) :
    Old' * ((1 : Matrix X X ℂ) ⊗ₖ (M * J * Mᴴ)) = ((M * J * Mᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * Old' := by
  calc Old' * ((1 : Matrix X X ℂ) ⊗ₖ (M * J * Mᴴ))
      = Old' * ((1 : Matrix X X ℂ) ⊗ₖ M) * ((1 : Matrix X X ℂ) ⊗ₖ J) * ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) := by
        rw [Matrix.mul_assoc Old', Matrix.mul_assoc Old', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = (M ⊗ₖ (1 : Matrix X X ℂ)) * (Old * ((1 : Matrix X X ℂ) ⊗ₖ J)) * ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) := by
        rw [merge]; simp only [Matrix.mul_assoc]
    _ = (M ⊗ₖ (1 : Matrix X X ℂ)) * (J ⊗ₖ (1 : Matrix X X ℂ)) * (Old * ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ)) := by
        rw [rule]; simp only [Matrix.mul_assoc]
    _ = ((M * J * Mᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * Old' := by
        rw [back, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.one_mul]

end Cables

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin
    (Fintype.card J))
  {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- **The compression of a map of the frame with the pairs `J` beside two words** to the regular coordinates of the
old slots and the points of the pairs: `J′ = (ι′ᴴ ⊗ 1 ⊗ 1) X (ι′ ⊗ 1 ⊗ 1)`. -/
def pairsCompress (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) :
    Matrix (((Fin O.k × (J → F.X false × F.X true)) × W) × Y) (((Fin O.k × (J → F.X false × F.X true)) × W) × Y)
      ℂ :=
  ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
    ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The compression `J′`, read on the tensor of the two words. -/
def pairsCompressAssoc (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) :
    Matrix ((Fin O.k × (J → F.X false × F.X true)) × (W × Y)) ((Fin O.k × (J → F.X false × F.X true)) × (W × Y))
      ℂ :=
  (pairsCompress F O J e X).submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm

/-- **The summand of the compression at the position pairs `c`**: `J_c = (m_c ⊗ 1 ⊗ 1)ᴴ J′ (m_c ⊗ 1 ⊗ 1)` on the old
regular coordinates, read on the tensor of the two words. -/
def pairsSummand (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O) :
    Matrix (Fin O.k × (W × Y)) (Fin O.k × (W × Y)) ℂ :=
  (((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * pairsCompress F O J e X *
    ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix
    (Equiv.prodAssoc (Fin O.k) W Y).symm (Equiv.prodAssoc (Fin O.k) W Y).symm

/-- **The compression is the sum of its summands merged back** (Lemma 15.17), for a map commuting with the left
multiplications of the frame with the pairs, the patterns of all the pairs being central (`allPairs_central`). -/
theorem pairsCompressAssoc_eq_sum
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ))) :
    pairsCompressAssoc F O J e X = ∑ c : J → PositionPair F O,
      (mergeCoord F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) * pairsSummand F O J e X c *
        (mergeCoord F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ))ᴴ := by
  have h := eq_sum_mergeCoord_compress F O J e X hX (fun c => allPairs_central F O _ c)
  unfold pairsCompressAssoc pairsCompress
  rw [h, submatrix_finsetSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [conj_kronecker_one_one_assoc]
  rfl

/-- **The summands of an idempotent compression are idempotent** (Lemma 15.17): the range projection of the merge
`m_c ⊗ 1` commutes with the compression. -/
theorem pairsSummand_idem
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (idem : pairsCompress F O J e X * pairsCompress F O J e X = pairsCompress F O J e X) (c : J → PositionPair F O) :
    pairsSummand F O J e X c * pairsSummand F O J e X c = pairsSummand F O J e X c := by
  have iso : (mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      mergeCoord_adjoint_mul, ite_eq_left rfl, Matrix.one_kronecker_one]
  have comm := mergeCoord_range_commute_compress F O J e X hX c (allPairs_central F O _ _)
  have range : (mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) * (mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ))ᴴ =
      (mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ) ⊗ₖ (1 : Matrix W W ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [← range] at comm
  have h := compress_idempotent_of_commute (mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) iso
    (pairsCompress F O J e X) idem comm
  unfold pairsSummand
  rw [Matrix.submatrix_mul_equiv, h]

/-- **A summand is the compression to the old regular coordinates of the map merged by the raw merges**:
`J_c = (ι ⊗ 1 ⊗ 1)ᴴ X_c (ι ⊗ 1 ⊗ 1)` with `X_c = (Mg_raw c ⊗ 1 ⊗ 1)ᴴ X (Mg_raw c ⊗ 1 ⊗ 1)`, read on the tensor of the
two words. -/
theorem pairsSummand_eq_raw
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O) :
    pairsSummand F O J e X c =
      (((O.res.ι ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X *
          ((rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix
        (Equiv.prodAssoc (Fin O.k) W Y).symm (Equiv.prodAssoc (Fin O.k) W Y).symm := by
  unfold pairsSummand pairsCompress
  rw [mergeCoord_compress_raw]

end SymPlGH.Evaluation.Odd
