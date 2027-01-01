module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundle
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBridge
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedUnitMember
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBaseChange
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress
public import SymPlGH.Core.AlgebraicRangeIsometry
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleField
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The codes of the cell in the opened words of their realizations (Lemma 15.17)

Lemma 15.17 (a code is realized in the opened word of
the letters of its realization), Lemma 15.17 (the physical legs are words on `V` and `Vᵛ`), Lemma 15.23
(the entries of the datum lie in a number field).

At the cell of a support pair (`RNatCell`), a code given on a word `U` over the alphabet of the cell
(`RNatCell.CellWordCode`: a projection, an unscaled product and an unscaled unit, actual, with the laws of a range
passage cut and two scales in the field) is read at the pin tuples of the last two slots (`cellBundleReadsOfMaps`).
The letters of charge `±1` of the realization list of `U` give an opened word whose coordinates are those of the code
(`keptIdxEquiv`, through `pairTupEquivAt` and `cellKeptEquiv`). In these coordinates:

* the isometry of the code into the opened word is the permutation of the coordinates (`CellWordCode.emb`), unitary
  with algebraic entries;
* the identity of the opened word is a member (`CellWordCode.full`), and the reading of every actual map between
  words of the cell is a member between their opened words (`rhat_mem`: `cellLastRead_mem`, the base words as words of
  charged base letters, `bank_wireKept`); so the projection of the code is a member (`CellWordCode.proj`);
* the unit of the code at the opened word is the reading of the unit against the unit of the one-slot algebra, scaled
  by `b` (`CellWordCode.unitW`, `unitEq`), a member (`CellWordCode.unitMem`, through `openedUnit_mem`);
* the product of the code at the opened word is the reading of the product after the COPY product of the one-slot
  algebra and the base change of the two opened words, scaled by `a` (`CellWordCode.mulW`). It reads as the product of
  the code (`CellWordCode.mulEq`): for a passage with projection blocks the balanced multiplication is the COPY
  product after the base change (`jt_copy_eq_baseChange`, `openedMul_eq`), given the passage of the one-slot algebra
  past the base word as its passage through the old carrier of the letters. It is a member (`CellWordCode.mulMem`)
  given the merge of two opened words (`mergeOpened`) as a member, through the coordinates of a concatenation
  (`wireCoordEquiv_append`);
* every member at isometric algebraic charts has algebraic entries (`bank_entries_algebraic`), so the projection, the
  unit and the product of the code have;
* the code on its range (`CellWordCode.codeR`, `CellWordCode.embR`) is the code compressed to orthonormal algebraic
  coordinates of the range of its projection (`rangeIso`): the range of its isometry into the opened word is the
  reading of the projection (`embR_range`, a member), and the unit and product equations and the algebraic entries
  carry over (`unit_eq_r`, `mul_eq_r`, `codeR_P_algebraic`, `codeR_η_algebraic`, `codeR_m_algebraic`);
* a range passage on a word with its product and unit before scaling gives a code on the word
  (`CellWordCode.ofRangePassage`), and the centre code of the cell is one on the host word (`zWordCode`, with the
  scales in the field from `liftCentreScaleA_field`, `liftCentreScaleB_field`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_trans ofEquiv_refl ofEquiv_mul mul_ofEquiv
  ofEquiv_prod)
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

/-! ### Permutations of coordinates -/

section Perm

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (e : I ≃ H)

/-- The permutation matrix of `e.symm` is an isometry. -/
theorem ofEquiv_symm_iso : (ofEquiv e.symm)ᴴ * ofEquiv e.symm = (1 : Matrix H H ℂ) := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.symm_symm, Equiv.symm_trans_self, ofEquiv_refl]

/-- The permutation matrix of `e.symm` is a coisometry. -/
theorem ofEquiv_symm_coiso : ofEquiv e.symm * (ofEquiv e.symm)ᴴ = (1 : Matrix I I ℂ) := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.symm_symm, Equiv.self_trans_symm, ofEquiv_refl]

/-- Conjugating by the permutation matrix of `e.symm` reindexes along `e`. -/
theorem ofEquiv_symm_conj (P : Matrix H H ℂ) : ofEquiv e.symm * P * (ofEquiv e.symm)ᴴ = P.submatrix e e := by
  rw [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv, Matrix.submatrix_submatrix, Equiv.symm_symm]
  rfl

/-- The entries of a permutation matrix are algebraic. -/
theorem ofEquiv_symm_algebraic : ∀ i x, IsAlgebraic ℚ (ofEquiv e.symm i x) := by
  intro i x
  rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- The adjoint of the permutation matrix of `e.symm` applied to `M` reindexed along `e` on rows
    gives `M` with only the columns reindexed. -/
theorem ofEquiv_adj_mul {Z Z' : Type} (M : Matrix H Z ℂ) (f : Z' → Z) :
    (ofEquiv e.symm)ᴴ * M.submatrix e f = M.submatrix id f := by
  rw [ofEquiv_adj, ofEquiv_mul, Matrix.submatrix_submatrix, Equiv.symm_symm]
  ext i j
  simp

/-- Reindexing the columns along a bijection does not change the product with the all-ones column. -/
theorem submatrix_mul_ones {Z : Type} (M : Matrix Z H ℂ) :
    M.submatrix id e * (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) =
      M * Matrix.of fun (_ : H) (_ : Unit) => (1 : ℂ) := by
  ext i ⟨⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.of_apply, mul_one]
  exact Equiv.sum_comp e (fun h => M i h)

/-- **The unit of a code read through the permutation of its coordinates**: a reading of the unit, its columns read
through a bijection, against the constant column, scaled. -/
theorem emb_unit_eq {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (f : Z' ≃ Z)
    (M : Matrix H Z ℂ) (b : ℂ) :
    (ofEquiv e.symm)ᴴ * (b • (M.submatrix e f * Matrix.of fun (_ : Z') (_ : Unit) => (1 : ℂ))) =
      b • (M * Matrix.of fun (_ : Z) (_ : Unit) => (1 : ℂ)) := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ofEquiv_adj_mul, submatrix_mul_ones]

/-- A scaled product of three matrices read through a bijection between the first two. -/
theorem smul_mul_merge {P Q K' J : Type} [Fintype P] [DecidableEq P] [Fintype Q] [Fintype J] [DecidableEq J]
    (a : ℂ) (A : Matrix I P ℂ) (C : Matrix P Q ℂ) (B : Matrix Q K' ℂ) (f : J ≃ P) :
    a • (A * C * B) = a • (A.submatrix id f * (C * B).submatrix f id) := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.mul_assoc]

/-- A matrix read through two column maps that agree. -/
theorem submatrix_cols_congr {R C C' : Type} (M : Matrix R C ℂ) (r : I → R) {f g : C' → C} (h : ∀ j, f j = g j) :
    M.submatrix r f = M.submatrix r g := by
  rw [funext h]

/-- Reading the permutation of a bijection of the second factor beside an identity reindexes the columns. -/
theorem mul_one_kronecker_ofEquiv {A Z B C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (N : Matrix Z (A × C) ℂ) (f : B ≃ C) :
    N * ((1 : Matrix A A ℂ) ⊗ₖ ofEquiv f) = N.submatrix id (Prod.map id f) := by
  rw [← ofEquiv_refl, ofEquiv_prod, mul_ofEquiv]
  rfl

/-- Reading the permutation of a bijection of the second factor beside an identity, then reindexing. -/
theorem submatrix_mul_one_kronecker_ofEquiv {A Z B C R' A' B' : Type} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] (N : Matrix Z (A × C) ℂ) (f : B ≃ C) (r : R' → Z) (g : A' → A) (h : B' → B) :
    (N * ((1 : Matrix A A ℂ) ⊗ₖ ofEquiv f)).submatrix r (Prod.map g h) =
      N.submatrix r (fun p => (g p.1, f (h p.2))) := by
  rw [mul_one_kronecker_ofEquiv, Matrix.submatrix_submatrix]
  rfl

end Perm

/-! ### Members scaled by a value of the field -/

section BankSmul

variable {l r a b : ℕ} {Pr : Presentation l r} (R : ResiduePalette Pr) {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {p' : Fin b → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}

/-- **A member scaled by the value of a nonzero element of the field is a member**: the scalar of the table absorbs
the inverse of the element. -/
theorem currentCodeMapBank_smul {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p p' A B) {t : Pr.field.K}
    (ht : t ≠ 0) : Pr.field.complexEmbedding t • M ∈ R.currentCodeMapBank u v p p' A B := by
  obtain ⟨G, s, hs, hG⟩ := h
  refine ⟨G, s * t⁻¹, mul_ne_zero hs (inv_ne_zero ht), ?_⟩
  have hct : Pr.field.complexEmbedding t ≠ 0 := (map_ne_zero _).mpr ht
  rw [hG, Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ hct, mul_one]

/-- **A member at isometric charts with algebraic entries has algebraic entries** (Lemma 15.23: the palette is over a
number field): `s • M = Bᴴ G A` for a gadget table `G` over the field and a nonzero `s` of the field. -/
theorem bank_entries_algebraic [DecidableEq I] [DecidableEq J] {M : Matrix J I ℂ} (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) (algA : ∀ i j, IsAlgebraic ℚ (A i j)) (algB : ∀ i j, IsAlgebraic ℚ (B i j))
    (h : M ∈ R.currentCodeMapBank u v p p' A B) : ∀ i j, IsAlgebraic ℚ (M i j) := by
  obtain ⟨G, s, hs, hG⟩ := h
  have hc : Pr.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr hs
  have e : M = (Pr.field.complexEmbedding s)⁻¹ • (Bᴴ * G.table.map Pr.field.complexEmbedding * A) := by
    rw [hG, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul,
      Matrix.mul_assoc, hA, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have alg : ∀ i j, IsAlgebraic ℚ ((Bᴴ * G.table.map Pr.field.complexEmbedding * A) i j) :=
    AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose algB)
      (fun i j => isAlgebraic_complexEmbedding_record Pr.field (G.table i j))) algA
  intro i j
  rw [e, Matrix.smul_apply, smul_eq_mul]
  exact (isAlgebraic_complexEmbedding_record Pr.field s).inv.mul (alg i j)

/-- An isometric chart with the identity of either decidability of equality. -/
theorem chart_iso_classical {n : ℕ} {I' : Type} [Fintype I'] [DecidableEq I']
    {Ch : Matrix (Fin n → Fin l ⊕ Fin r) I' ℂ} (h : Chᴴ * Ch = 1) : Chᴴ * Ch = @OfNat.ofNat (Matrix I' I' ℂ) 1
      (@One.toOfNat1 _ (@Matrix.one I' ℂ (fun a b => Classical.propDecidable (a = b)) _ _)) := by
  convert h

end BankSmul

/-- A matrix with algebraic entries after bijections of its coordinates has algebraic entries. -/
theorem algebraic_of_submatrix {A B A' B' : Type} (M : Matrix A B ℂ) (e₁ : A' ≃ A) (e₂ : B' ≃ B)
    (h : ∀ a b, IsAlgebraic ℚ (M.submatrix e₁ e₂ a b)) : ∀ i j, IsAlgebraic ℚ (M i j) := fun i j => by
  simpa using h (e₁.symm i) (e₂.symm j)

/-! ### The multiplication map of a passage with projection blocks -/

section Magic

variable {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The multiplication map of a passage with projection blocks is the COPY product after the base change**: for a
unitary passage of the points of `X` past `Y` whose blocks are hermitian with orthogonal rows, the balanced
multiplication moves the second point back across the first word by the inverse passage and multiplies the points. -/
theorem jt_copy_eq_baseChange (T : Matrix (Y × X) (X × Y) ℂ) (h : T * Tᴴ = 1) (h' : Tᴴ * T = 1)
    (hT : CheckerboardBlockProjections T) :
    jt (copyReg X) (unitaryPass T h h') Y' =
      (SymPlGH.Record.Direct.copyProduct X ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) *
        ((1 : Matrix X X ℂ) ⊗ₖ (Tᴴ ⊗ₖ (1 : Matrix Y' Y' ℂ))).submatrix
          (fun p : (X × X) × (Y × Y') => (p.1.1, ((p.1.2, p.2.1), p.2.2)))
          (fun p : (X × Y) × (X × Y') => (p.1.1, ((p.1.2, p.2.1), p.2.2))) := by
  ext ⟨l, y, y'⟩ ⟨⟨l1, y1⟩, ⟨l2, y2⟩⟩
  have hherm : ∀ a b, star (T (b, l2) (l, a)) = T (a, l2) (l, b) := fun a b =>
    congrFun (congrFun (hT.hermitian l2 l).eq a) b
  have hrow : ∑ u, T (y, l2) (l, u) * T (u, l2) (l1, y1) = if l = l1 then T (y, l2) (l, y1) else 0 := by
    have e := congrFun (congrFun (hT.rowProduct l2 l l1) y) y1
    simp only [Matrix.mul_apply, SymPlGH.CopyPartition.passageBlock] at e
    rw [e]
    split_ifs <;> rfl
  -- the left side
  have hL : jt (copyReg X) (unitaryPass T h h') Y' (l, (y, y')) ((l1, y1), (l2, y2)) =
      (if l = l1 then T (y, l2) (l, y1) else 0) * (if y' = y2 then 1 else 0) := by
    simp only [jt, Matrix.of_apply, passRightAct, unitaryPass, rightMulR_copyReg]
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← hrow]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single l2]
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
        Matrix.one_apply, diagonal_apply, Pi.single_apply]
      rw [Finset.sum_eq_single u, Finset.sum_eq_single l2]
      · simp only [ite_true, mul_one, ← hherm y u]
      · intro m _ hm
        simp [hm]
      · simp
      · intro u' _ hu'
        simp [hu']
      · simp
    · intro m _ hm
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
        Matrix.one_apply, diagonal_apply, Pi.single_apply]
      rw [Finset.sum_eq_zero]
      · simp
      · intro u' _
        rw [Finset.sum_eq_zero]
        intro m' _
        by_cases hu : u' = u
        · subst hu
          by_cases hm' : m' = m
          · subst hm'
            simp [hm]
          · simp [hm']
        · simp [hu]
    · simp
  rw [hL]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply,
    SymPlGH.Record.Direct.copyProduct, conjTranspose_apply]
  by_cases hl : l = l1
  · subst hl
    by_cases hy : y' = y2
    · subst hy
      simp only [ite_true, mul_one]
      simp
      exact (hherm y y1).symm
    · simp [hy]
  · simp [hl, Ne.symm hl]

end Magic

/-! ### The merge of two opened words -/

section Merge

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

open scoped Notation.Lp

/-- **The merge of two opened words into the opened word of their concatenation** (Lemma 15.17 of (b) and the
product of `A`): the base change moves the second pair of pins back across the first word, and the COPY product of
the one-slot algebra multiplies the two pairs of pins. -/
def mergeOpened (w w' : List (Fin (Charged.dLetters period))) :
    Matrix (openedIdx S (w ++ w')) (openedIdx S w × openedIdx S w') ℂ :=
  ((SymPlGH.Record.Direct.copyProduct (oneSlotPt S) ⊗ₖ
      (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) w')
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) w') ℂ)) * baseChange S w w').submatrix
    ((Equiv.refl (oneSlotPt S)).prodCongr (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) w w')) id

/-- **A member out of the opened word of a word is a member out of the opened word of an equal word**, reindexed by the
cast of the coordinates. -/
theorem bank_keptWord_cast {v v' u : List (Fin (Charged.dLetters period))} (h : v = v')
    {Mx : Matrix (openedIdx S u) (openedIdx S v) ℂ}
    (hM : Mx ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period v)) (shores (openedKeptWord D period u))
      (currents (openedKeptWord D period v)) (currents (openedKeptWord D period u)) (openedKeptChart S v)
      (openedKeptChart S u)) :
    Mx.submatrix id (Prod.map id (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
        h.symm))) ∈
      (Lp).currentCodeMapBank (shores (openedKeptWord D period v')) (shores (openedKeptWord D period u))
        (currents (openedKeptWord D period v')) (currents (openedKeptWord D period u)) (openedKeptChart S v')
        (openedKeptChart S u) := by
  subst h
  convert hM using 1
  ext i ⟨x, y⟩
  rfl

variable (period) in
/-- The letters of charge `±1` of a concatenation of lists of the letters of the cell are the concatenation of their
letters. -/
theorem wireKept_append (l₁ l₂ : List Bool) :
    wireKept period (l₁ ++ l₂) = wireKept period l₁ ++ wireKept period l₂ := by
  simp only [wireKept, letterList_eq_map, List.map_append]

end Merge

/-! ### Casts of the coordinates of base words -/

/-- The cast of the coordinates of a product of words along an equality of the second factors is the cast of the
second coordinate. -/
theorem wordTy_cast_tensor {L : Type} (Yf : L → Type) {A B B' : Word L} (hB : B = B')
    (h : Fine.wordTy Yf (Word.tensor A B) = Fine.wordTy Yf (Word.tensor A B')) (x : Fine.wordTy Yf A)
    (y : Fine.wordTy Yf B) :
    cast h ((x, y) : Fine.wordTy Yf (Word.tensor A B)) =
      ((x, cast (congrArg (Fine.wordTy Yf) hB) y) : Fine.wordTy Yf (Word.tensor A B')) := by
  subst hB
  rfl

/-! ### The product of a bundle at the opened word -/

section OpenedMul

variable {X Yw Pt WI : Type} [Fintype X] [DecidableEq X] [Fintype Yw] [DecidableEq Yw] [Fintype Pt]
  [DecidableEq Pt] [Fintype WI] [DecidableEq WI] (pTE : Pt ≃ X) (κ : WI ≃ Yw)

/-- **The COPY product after the base change, read through bijections of the points and of the coordinates**, is the
COPY product after the base change of the passage read through them. -/
theorem copyBaseChange_reindex (T : Matrix (Yw × X) (X × Yw) ℂ) (Pp : Matrix (WI × Pt) (Pt × WI) ℂ)
    (hpass : T.submatrix (Prod.map κ pTE) (Prod.map pTE κ) = Pp) :
    ((SymPlGH.Record.Direct.copyProduct X ⊗ₖ (1 : Matrix (Yw × Yw) (Yw × Yw) ℂ)) *
      ((1 : Matrix X X ℂ) ⊗ₖ (Tᴴ ⊗ₖ (1 : Matrix Yw Yw ℂ))).submatrix
        (fun p : (X × X) × (Yw × Yw) => (p.1.1, ((p.1.2, p.2.1), p.2.2)))
        (fun p : (X × Yw) × (X × Yw) => (p.1.1, ((p.1.2, p.2.1), p.2.2)))).submatrix
      (pTE.prodCongr (κ.prodCongr κ)) ((pTE.prodCongr κ).prodCongr (pTE.prodCongr κ)) =
    (SymPlGH.Record.Direct.copyProduct Pt ⊗ₖ (1 : Matrix (WI × WI) (WI × WI) ℂ)) *
      ((1 : Matrix Pt Pt ℂ) ⊗ₖ (Ppᴴ ⊗ₖ (1 : Matrix WI WI ℂ))).submatrix (openedPairTarget Pt WI WI)
        (openedPairSource Pt WI WI) := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ ((pTE.prodCongr pTE).prodCongr (κ.prodCongr κ)) _]
  congr 1
  · ext ⟨a, y₁, y₂⟩ ⟨⟨b, c⟩, z₁, z₂⟩
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, SymPlGH.Record.Direct.copyProduct, Matrix.one_apply]
  · subst hpass
    ext ⟨⟨a, b⟩, y₁, y₂⟩ ⟨⟨c, z₁⟩, d, z₂⟩
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      openedPairTarget, openedPairSource]

/-- **The product of a bundle at the opened word reads as the product of the bundle** (Lemma 15.17): for a
unitary passage `T` with projection blocks, read as `Pp` through bijections of the points and of the coordinates, the
reading of the product `M` after the COPY product and the base change of `Pp`, conjugated by the permutation of the
coordinates, is the product after the multiplication map (`jt_copy_eq_baseChange`). -/
theorem openedMul_eq (M : Matrix (X × Yw) (X × (Yw × Yw)) ℂ) (T : Matrix (Yw × X) (X × Yw) ℂ) (h : T * Tᴴ = 1)
    (h' : Tᴴ * T = 1) (hT : CheckerboardBlockProjections T) (Pp : Matrix (WI × Pt) (Pt × WI) ℂ)
    (hpass : T.submatrix (Prod.map κ pTE) (Prod.map pTE κ) = Pp) :
    (ofEquiv (pTE.prodCongr κ).symm)ᴴ * (M.submatrix (pTE.prodCongr κ) (pTE.prodCongr (κ.prodCongr κ)) *
        (SymPlGH.Record.Direct.copyProduct Pt ⊗ₖ (1 : Matrix (WI × WI) (WI × WI) ℂ)) *
        ((1 : Matrix Pt Pt ℂ) ⊗ₖ (Ppᴴ ⊗ₖ (1 : Matrix WI WI ℂ))).submatrix (openedPairTarget Pt WI WI)
          (openedPairSource Pt WI WI)) *
      (ofEquiv (pTE.prodCongr κ).symm ⊗ₖ ofEquiv (pTE.prodCongr κ).symm) =
    M * jt (copyReg X) (unitaryPass T h h') Yw := by
  rw [Matrix.mul_assoc (M.submatrix _ _), ← copyBaseChange_reindex pTE κ T Pp hpass, Matrix.submatrix_mul_equiv,
    ofEquiv_prod, mul_ofEquiv, ofEquiv_adj, Equiv.symm_symm, ofEquiv_mul, Matrix.submatrix_submatrix,
    Matrix.submatrix_submatrix, jt_copy_eq_baseChange T h h' hT]
  have hpm : ∀ y : X × Yw, Prod.map pTE κ ((pTE.prodCongr κ).symm y) = y := fun y =>
    (pTE.prodCongr κ).apply_symm_apply y
  ext i ⟨j₁, j₂⟩
  simp only [Matrix.submatrix_apply, Function.comp_apply, id, Equiv.prodCongr_apply, Prod.map_apply, hpm]

/-- **The product of the code of reads at an opened word** (`openedMul_eq` with the scale `a` of the product): the
reading of the product after the COPY product and the base change, scaled by `a` and read through the permutations of
the coordinates, is the product of the code. -/
theorem openedMul_code_eq (R : BundleCodeReads X Yw) {a b : ℂ} (hab : a * b = 1)
    (hs : R.s * ((starRingEnd ℂ) a * a) = 1) (hT : CheckerboardBlockProjections R.T)
    (Pp : Matrix (WI × Pt) (Pt × WI) ℂ) (hpass : R.T.submatrix (Prod.map κ pTE) (Prod.map pTE κ) = Pp) :
    (ofEquiv (pTE.prodCongr κ).symm)ᴴ * (a • (R.M.submatrix (pTE.prodCongr κ) (pTE.prodCongr (κ.prodCongr κ)) *
        (SymPlGH.Record.Direct.copyProduct Pt ⊗ₖ (1 : Matrix (WI × WI) (WI × WI) ℂ)) *
        ((1 : Matrix Pt Pt ℂ) ⊗ₖ (Ppᴴ ⊗ₖ (1 : Matrix WI WI ℂ))).submatrix (openedPairTarget Pt WI WI)
          (openedPairSource Pt WI WI))) *
      (ofEquiv (pTE.prodCongr κ).symm ⊗ₖ ofEquiv (pTE.prodCongr κ).symm) = (R.code hab hs).m := by
  rw [Matrix.mul_smul, Matrix.smul_mul,
    openedMul_eq pTE κ R.M R.T R.T_unitary R.T_unitary' hT Pp hpass]
  rfl

end OpenedMul

/-! ### The coordinates of a concatenation of lists of letters in the wire -/

section WireCoords

universe u v

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {Lx L₀ : Type} {read : Lx → C₀}
  {d : MonoidalDagger (ReadWords.Words read)} {act : ActualClass d} (DC : ChainData d act)
  (Yf : L₀ → Type) [∀ a, Fintype (Yf a)] [∀ a, DecidableEq (Yf a)] (β : Lx → Word L₀)
  {period : ℕ} [NeZero period] {A : Type} {dl : A → Fin (Charged.dLetters period)} {f : Bool → A}
  {dim : Fin (Charged.dLetters period) → ℕ}
  (hk : ∀ l₁ l₂ : List Bool,
    letterList dl ((l₁ ++ l₂).map f) = letterList dl (l₁.map f) ++ letterList dl (l₂.map f))
  (c : ∀ l : List Bool,
    WordIdx dim (letterList dl (l.map f)) ≃ Fine.wordTy Yf (ReadWords.baseWord β (DC.wordObj l)))
  (ψ : ∀ b, Fin (dim (dl (f b))) → Fine.wordTy Yf (ReadWords.baseWord β (DC.letter b)))

/-- **The coordinates of a concatenation of lists of letters in the wire** (Lemma 13.19): for coordinates of the lists
whose first coordinate is that of the first letter, the coordinates of a concatenation through the base words
(`wireAppendEquiv`) are the pairs of the coordinates of the two lists (`appendEquiv`). -/
theorem wireAppendEquiv_coords (hc : ∀ (b : Bool) (l : List Bool) (x : Fin (dim (dl (f b))))
      (z : WordIdx dim (letterList dl (l.map f))), c (b :: l) (x, z) = (ψ b x, c l z)) (l₂ : List Bool) :
    ∀ (l₁ : List Bool) (z : WordIdx dim (letterList dl (l₁.map f) ++ letterList dl (l₂.map f))),
      wireAppendEquiv DC Yf β l₁ l₂ (c (l₁ ++ l₂) (Equiv.cast (congrArg (WordIdx dim) (hk l₁ l₂).symm) z)) =
        Prod.map (c l₁) (c l₂) (appendEquiv dim (letterList dl (l₁.map f)) (letterList dl (l₂.map f)) z)
  | [], _ => rfl
  | b :: l₁, (x, z) => by
    have hcast := wordIdx_cast_cons dim (dl (f b)) (hk (b :: l₁) l₂).symm x z
    have e1 : c (b :: (l₁ ++ l₂)) (Equiv.cast (congrArg (WordIdx dim) (hk (b :: l₁) l₂).symm) (x, z)) =
        (ψ b x, c (l₁ ++ l₂) (Equiv.cast (congrArg (WordIdx dim) (hk l₁ l₂).symm) z)) :=
      (congrArg (c (b :: (l₁ ++ l₂))) hcast).trans (hc b (l₁ ++ l₂) x _)
    have ih := wireAppendEquiv_coords hc l₂ l₁ z
    show wireAppendEquiv DC Yf β (b :: l₁) l₂ (c (b :: (l₁ ++ l₂)) _) = _
    rw [e1]
    show ((ψ b x, (wireAppendEquiv DC Yf β l₁ l₂ (c (l₁ ++ l₂) _)).1),
        (wireAppendEquiv DC Yf β l₁ l₂ (c (l₁ ++ l₂) _)).2) =
      (c (b :: l₁) (x, (appendEquiv dim (letterList dl (l₁.map f)) (letterList dl (l₂.map f)) z).1),
        c l₂ (appendEquiv dim (letterList dl (l₁.map f)) (letterList dl (l₂.map f)) z).2)
    simp only [ih, hc, Prod.map_fst, Prod.map_snd]
    rfl

end WireCoords

/-! ### Scaled codes -/

/-- **The scalars of a scaled code** (for Lemma 15.17): the scalar `s` of the laws `Laws`, the scales `a`, `b` of
the product and the unit with `a b = 1` and `s ā a = 1`, both in `InField`. -/
structure ScaledCodeData (Laws : ℂ → Prop) (InField : ℂ → Prop) where
  s : ℂ
  a : ℂ
  b : ℂ
  laws : Laws s
  hab : a * b = 1
  hs : s * ((starRingEnd ℂ) a * a) = 1
  a_field : InField a
  b_field : InField b

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.EActY Notation.EDagY Notation.AlphY Notation.CBaseY Notation.CRLY
  Notation.YB Notation.BDY Notation.AWY Notation.PTE Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.HostY
  Notation.CentreY Notation.CentresOneY

/-! ### The opened words of the words of the cell -/

/-- **The word of charged letters of a word of the cell**: the letters of charge `±1` of its realization list. -/
abbrev keptWord (U : Detectors.Alpha.AWords (LObjY)) : List (Fin (Charged.dLetters period)) :=
  wireKept period ((AlphY).rword U)

/-- **The coordinates of the opened word of a word of the cell are those of its reading**: the points of the one-slot
algebra are the pin tuples of the last two slots, and the coordinates of the letters of charge `±1` are those of the
base word. -/
def keptIdxEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    openedIdx S (keptWord Y U) ≃ S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) U) :=
  (pairTupEquivAt (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).prodCongr
    (cellKeptEquiv Y U)

/-- **The reading of a map of words of the cell in the coordinates of their opened words.** -/
def rhat {V W : Detectors.Alpha.AWords (LObjY)} (g : V ⟶ W) :
    Matrix (openedIdx S (keptWord Y W)) (openedIdx S (keptWord Y V)) ℂ :=
  ((CRLY) g).submatrix (keptIdxEquiv Y W) (keptIdxEquiv Y V)

/-- **A member at the openings of two base words is a member at the openings of equal base words**, reindexed by the
casts of the coordinates. -/
theorem bank_palWord_cast {u v u' v' : Word (ShoreCharged ⊕ Bool)} (h : u = v) (h' : u' = v')
    {Mx : Matrix (oneSlotPt S × Fine.wordTy (YB) u') (oneSlotPt S × Fine.wordTy (YB) u) ℂ}
    (hM : Mx ∈ (Lp).currentCodeMapBank (shores (openedWord D period ((BDY).palWord u)))
      (shores (openedWord D period ((BDY).palWord u'))) (currents (openedWord D period ((BDY).palWord u)))
      (currents (openedWord D period ((BDY).palWord u')))
      (openedChart S ((BDY).palWord u) ((BDY).palWordChart u))
      (openedChart S ((BDY).palWord u') ((BDY).palWordChart u'))) :
    Mx.submatrix (Prod.map id (Equiv.cast (congrArg (Fine.wordTy (YB)) h'.symm)))
        (Prod.map id (Equiv.cast (congrArg (Fine.wordTy (YB)) h.symm))) ∈
      (Lp).currentCodeMapBank (shores (openedWord D period ((BDY).palWord v)))
        (shores (openedWord D period ((BDY).palWord v'))) (currents (openedWord D period ((BDY).palWord v)))
        (currents (openedWord D period ((BDY).palWord v')))
        (openedChart S ((BDY).palWord v) ((BDY).palWordChart v))
        (openedChart S ((BDY).palWord v') ((BDY).palWordChart v')) := by
  subst h h'
  convert hM using 1
  ext ⟨i, x⟩ ⟨j, y⟩
  rfl

/-- **The reading of an actual map of words of the cell is a member between their opened words** (Lemma 15.17 of
the base change): the reading is a member at the openings of the base words (`cellLastRead_mem`), which are the words
of the charged base letters of the realization lists (`wireBase_eq_chargedList`), whose openings are those of their
letters of charge `±1` (`bank_wireKept`). -/
theorem rhat_mem {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    rhat Y g ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period (keptWord Y V)))
      (shores (openedKeptWord D period (keptWord Y W))) (currents (openedKeptWord D period (keptWord Y V)))
      (currents (openedKeptWord D period (keptWord Y W))) (openedKeptChart S (keptWord Y V))
      (openedKeptChart S (keptWord Y W)) := by
  have h1 := cellLastRead_mem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg
  have h2 := bank_palWord_cast Y (wireBase_eq_chargedList Y ((AlphY).rword V))
    (wireBase_eq_chargedList Y ((AlphY).rword W)) h1
  have h3 := bank_wireKept Y.M (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.xfer Y.positive Y.conj Y.keep
    Y.roots h2
  convert h3 using 1
  ext ⟨i, x⟩ ⟨j, y⟩
  rfl

/-- **The reading of an actual map of words of the cell at their opened words has algebraic entries**: it is a member
(`rhat_mem`, `bank_entries_algebraic`). -/
theorem rhat_algebraic {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    ∀ i j, IsAlgebraic ℚ (rhat Y g i j) :=
  bank_entries_algebraic (Lp) (openedKeptChart_iso S _) (openedKeptChart_iso S _) (openedKeptChart_algebraic S _)
    (openedKeptChart_algebraic S _) (rhat_mem Y hg)

/-! ### The coordinates of a concatenation of words in the wire -/

/-- The coordinates of the opened word of `W` followed by a list, through the base word: the first coordinate and the
coordinates of the list. -/
theorem wireCoordEquiv_cons_false (l : List Bool) (x : Fin q)
    (z : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) :
    wireCoordEquiv Y (false :: l) (x, z) = (x, wireCoordEquiv Y l z) :=
  wordTy_cast_tensor (A := Word.letter (Sum.inl ShoreCharged.V)) (YB) (wireBase_eq_chargedList Y l).symm _ x _

/-- The coordinates of the opened word of `Wᵛ` followed by a list, through the base word. -/
theorem wireCoordEquiv_cons_true (l : List Bool) (x : Fin q)
    (z : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) :
    wireCoordEquiv Y (true :: l) (x, z) = (x, wireCoordEquiv Y l z) :=
  wordTy_cast_tensor (A := Word.letter (Sum.inl ShoreCharged.Vd)) (YB) (wireBase_eq_chargedList Y l).symm _ x _

/-- **The coordinates of the opened word of a concatenation of lists of the letters of the cell are the pairs of
coordinates of the two lists** (Lemma 13.19), through the base words (`wireAppendEquiv`) and through the opened words
(`appendEquiv`). -/
theorem wireCoordEquiv_append (l₁ l₂ : List Bool) :
    ∀ z : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l₁ ++ wireKept period l₂),
      (WAY) l₁ l₂ (wireCoordEquiv Y (l₁ ++ l₂)
          (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
            (wireKept_append period l₁ l₂).symm) z)) =
        Prod.map (wireCoordEquiv Y l₁) (wireCoordEquiv Y l₂)
          (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l₁) (wireKept period l₂) z) :=
  wireAppendEquiv_coords (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)
    (wireKept_append period) (wireCoordEquiv Y)
    (fun b => Bool.rec (motive := fun b => Fin q → Fine.wordTy (YB)
      (ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((ExtCY).letter b)))
      (fun x => x) (fun x => x) b)
    (fun b l x z => by
      cases b
      · exact wireCoordEquiv_cons_false Y l x z
      · exact wireCoordEquiv_cons_true Y l x z) l₂ l₁

/-! ### A code given on a word over the alphabet of the cell -/

/-- **The laws of a code given on a word over the alphabet of the cell** (Lemma 15.17): the projection `e`, the
unscaled product `mu` and the unscaled unit `u` are actual, with the laws of a range passage cut and the special law
with the scalar `s`. -/
def CellWordLaws (U : Detectors.Alpha.AWords (LObjY)) (e : U ⟶ U) (mu : U ⊗ U ⟶ U)
    (u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U) (s : ℂ) : Prop :=
  e.hom ∈ (EActY).actual ∧ mu.hom ∈ (EActY).actual ∧ u.hom ∈ (EActY).actual ∧ e ≫ e = e ∧
    (AWY).adjoint e = e ∧ mu ≫ e = mu ∧ (e ⊗ₘ e) ≫ mu = mu ∧ u ≫ e = u ∧
    (mu ⊗ₘ e) ≫ mu = (α_ U U U).hom ≫ (e ⊗ₘ mu) ≫ mu ∧ (λ_ U).inv ≫ (u ⊗ₘ e) ≫ mu = e ∧
    (ρ_ U).inv ≫ (e ⊗ₘ u) ≫ mu = e ∧ (AWY).adjoint mu ≫ mu = s • e ∧
    (e ⊗ₘ (AWY).adjoint mu) ≫ (α_ U U U).inv ≫ (mu ⊗ₘ e) = mu ≫ (AWY).adjoint mu

/-- **A code given on a word over the alphabet of the cell** (Lemma 15.17): for a projection `e`, an unscaled product
`mu` and an unscaled unit `u` of the word, the scalar `s` of their laws (`CellWordLaws`); the scales `a`, `b` of the
product and the unit, with `a b = 1` and `s ā a = 1`, values of nonzero elements of the field of the presentation
(Section 15). -/
abbrev CellWordCode (U : Detectors.Alpha.AWords (LObjY)) (e : U ⟶ U) (mu : U ⊗ U ⟶ U)
    (u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U) : Type :=
  ScaledCodeData (CellWordLaws Y U e mu u)
    (fun z => ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = z)

namespace CellWordCode

/-- **A code given on a word by a range passage** (Lemma 15.17): the projection of the range passage with its product
and unit before scaling, actual, and the scales in the field (the laws as in `cellBundleReads`). -/
noncomputable def ofRangePassage {Z : Detectors.Alpha.AWords (LObjY)} (B : RangePassage (AWY) Z)
    {mu : Z ⊗ Z ⟶ Z} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Z} {a b : ℂ} (hmul : B.mul = a • mu)
    (hunit : B.unit = b • u) (hab : a * b = 1) (he : B.e.hom ∈ (EActY).actual) (hmu : mu.hom ∈ (EActY).actual)
    (hu : u.hom ∈ (EActY).actual)
    (ha : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = a)
    (hb : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = b) :
    CellWordCode Y Z B.e mu u where
  s := ((starRingEnd ℂ) a * a)⁻¹
  a := a
  b := b
  laws := ⟨he, hmu, hu, B.e_idem, B.e_adj, RangePassage.mul₀_proj hmul hab, RangePassage.tensor_mul₀ hmul hab,
    RangePassage.unit₀_proj hunit hab, RangePassage.mul₀_assoc_cut hmul hab,
    RangePassage.unit₀_mul_cut hmul hunit hab, RangePassage.mul₀_unit_cut hmul hunit hab,
    RangePassage.mul₀_special hmul hab, RangePassage.mul₀_frobenius_cut hmul hab⟩
  hab := hab
  hs := inv_mul_cancel₀ (mul_ne_zero ((map_ne_zero _).mpr (left_ne_zero_of_mul_eq_one hab))
    (left_ne_zero_of_mul_eq_one hab))
  a_field := ha
  b_field := hb


variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

include K in
/-- The projection of the code is actual. -/
theorem he : e.hom ∈ (EActY).actual := K.laws.1

include K in
/-- The multiplication of the code is actual. -/
theorem hmu : mu.hom ∈ (EActY).actual := K.laws.2.1

include K in
/-- The unit of the code is actual. -/
theorem hu : u.hom ∈ (EActY).actual := K.laws.2.2.1

include K in
/-- The projection of the code is idempotent. -/
theorem e_idem : e ≫ e = e := K.laws.2.2.2.1

include K in
/-- The projection of the code is self-adjoint. -/
theorem e_adj : (AWY).adjoint e = e := K.laws.2.2.2.2.1

include K in
/-- The multiplication absorbs the projection on the output. -/
theorem mul_proj : mu ≫ e = mu := K.laws.2.2.2.2.2.1

include K in
/-- The multiplication absorbs the tensor square of the projection on the input. -/
theorem tensor_mul : (e ⊗ₘ e) ≫ mu = mu := K.laws.2.2.2.2.2.2.1

include K in
/-- The unit absorbs the projection. -/
theorem unit_proj : u ≫ e = u := K.laws.2.2.2.2.2.2.2.1

include K in
/-- The multiplication of the code is associative. -/
theorem mul_assoc : (mu ⊗ₘ e) ≫ mu = (α_ U U U).hom ≫ (e ⊗ₘ mu) ≫ mu := K.laws.2.2.2.2.2.2.2.2.1

include K in
/-- The unit of the code is a left unit. -/
theorem unit_mul : (λ_ U).inv ≫ (u ⊗ₘ e) ≫ mu = e := K.laws.2.2.2.2.2.2.2.2.2.1

include K in
/-- The unit of the code is a right unit. -/
theorem mul_unit : (ρ_ U).inv ≫ (e ⊗ₘ u) ≫ mu = e := K.laws.2.2.2.2.2.2.2.2.2.2.1

/-- The multiplication of the code is special with constant `K.s`. -/
theorem special : (AWY).adjoint mu ≫ mu = K.s • e := K.laws.2.2.2.2.2.2.2.2.2.2.2.1

include K in
/-- The multiplication of the code satisfies the Frobenius law. -/
theorem frobenius : (e ⊗ₘ (AWY).adjoint mu) ≫ (α_ U U U).inv ≫ (mu ⊗ₘ e) = mu ≫ (AWY).adjoint mu :=
  K.laws.2.2.2.2.2.2.2.2.2.2.2.2

/-- The reads of the code at every pin tuple of the last two slots (`cellBundleReadsOfMaps`). -/
noncomputable def reads : BundleCodeReads (S.outer.Tup (Fine.lastTwo Y.O.sort)) (Fine.wordTy (YB) ((CBaseY) U)) :=
  cellBundleReadsOfMaps Y K.s K.he K.hmu K.hu K.e_idem K.e_adj K.mul_proj K.tensor_mul K.unit_proj K.mul_assoc
    K.unit_mul K.mul_unit K.special K.frobenius

/-- **The code**: the code of the reads, the product scaled by `a` and the unit by `b`. -/
noncomputable def code : Codes.FrobCode := K.reads.code K.hab K.hs

/-- The projection of the realized code is the realization of the projection. -/
theorem code_P : K.code.P = (CRLY) e := rfl

/-- The unit of the realized code is `K.b` times the read unit. -/
theorem code_η : K.code.η = K.b • K.reads.η₀ := rfl

/-- **The isometry of the code into its opened word**: the permutation of the coordinates. -/
def emb : Matrix (openedIdx S (keptWord Y U)) K.code.H ℂ := ofEquiv (keptIdxEquiv Y U).symm

/-- The embedding of the code is an isometry. -/
theorem emb_iso : K.embᴴ * K.emb = 1 := ofEquiv_symm_iso (keptIdxEquiv Y U)

/-- The embedding of the code is a coisometry. -/
theorem emb_coiso : K.emb * K.embᴴ = 1 := ofEquiv_symm_coiso (keptIdxEquiv Y U)

/-- The entries of the embedding of the code are algebraic. -/
theorem emb_algebraic : ∀ i x, IsAlgebraic ℚ (K.emb i x) := ofEquiv_symm_algebraic (keptIdxEquiv Y U)

/-- **The identity of the opened word of the code is a member** (for Lemma 15.17): the identity of the one-slot algebra
beside the identity of the typed word of the letters of charge `±1`. -/
theorem full : K.emb * K.embᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period (keptWord Y U)))
    (shores (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
    (currents (openedKeptWord D period (keptWord Y U))) (openedKeptChart S (keptWord Y U))
    (openedKeptChart S (keptWord Y U)) := by
  rw [K.emb_coiso]
  exact opened_wire (S := S) Y.xfer (chargedWordChart_wire C Y.positive (keptWord Y U))

/-- **The projection of the code is a member at its opened word**: it is the reading of the projection, an actual
map (`rhat_mem`). -/
theorem proj : K.emb * K.code.P * K.embᴴ ∈ (Lp).currentCodeMapBank
    (shores (openedKeptWord D period (keptWord Y U))) (shores (openedKeptWord D period (keptWord Y U)))
    (currents (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
    (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)) := by
  show ofEquiv (keptIdxEquiv Y U).symm * (CRLY) e * (ofEquiv (keptIdxEquiv Y U).symm)ᴴ ∈ _
  rw [ofEquiv_symm_conj]
  exact rhat_mem Y K.he

variable (Y) in
/-- **The unit of the one-slot algebra at the opened word of the empty word**: all entries `1`. -/
abbrev unitA : Matrix (openedIdx S (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))) Unit ℂ :=
  Matrix.of fun _ _ => 1

/-- **The unit of the one-slot algebra is a member at the opened word of the empty word** (`openedUnit_mem`): the
realization list of the empty word is empty. -/
theorem unitA_mem : unitA Y ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter Lp)))
    (shores (openedKeptWord D period (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
    (currents (.empty : Word (Letter Lp)))
    (currents (openedKeptWord D period (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
    (emptyChart q) (openedKeptChart S (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))) :=
  openedUnit_mem S C Y.positive Y.xfer Y.roots

/-- **The unit of the code at its opened word**: the reading of the unit against the unit of the one-slot algebra,
scaled by `b`. -/
def unitW : Matrix (openedIdx S (keptWord Y U)) Unit ℂ := K.b • (rhat Y u * unitA Y)

/-- The embedding carries the unit of the word to the unit of the code. -/
theorem unitEq : K.embᴴ * K.unitW = K.code.η :=
  emb_unit_eq (keptIdxEquiv Y U) (keptIdxEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ((CRLY) u) K.b

/-- **The unit of the code is a member at its opened word**: the unit of the one-slot algebra is a member at the opened
word of the empty word (`openedUnit_mem`), the reading of the unit is a member (`rhat_mem`), the series join, and the
scale `b` in the field (`currentCodeMapBank_smul`). -/
theorem unitMem : K.unitW ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter Lp)))
    (shores (openedKeptWord D period (keptWord Y U))) (currents (.empty : Word (Letter Lp)))
    (currents (openedKeptWord D period (keptWord Y U))) (emptyChart q) (openedKeptChart S (keptWord Y U)) := by
  obtain ⟨t, ht, htb⟩ := K.b_field
  have h := (Lp).currentCodeMapBank_series (chart_iso_classical (openedKeptChart_iso S _)) (unitA_mem (Y := Y))
    (rhat_mem Y K.hu)
  rw [unitW, ← htb]
  exact currentCodeMapBank_smul (Lp) h ht

/-- **The product of the reads is the reading of the product after the inverse comparison of the words** (Lemma 13.19):
the reading of the realized product (`cellRead_comp`) and the comparison as the bijection of the coordinates
(`cellRead_appendIso_inv`). -/
theorem reads_M : K.reads.M = (CRLY) mu *
    ((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
      ofEquiv (cellAppendEquiv Y U U).symm) :=
  (cellRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
    Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) ((ExtCY).appendIso_inv_actual _ _)
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) K.hmu)).trans
  (congrArg (fun N : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (U ⊗ U)))
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U))) ℂ =>
      (CRLY) mu * N) (cellRead_appendIso_inv Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) _ _))

/-- **The reading of the product in the coordinates of the opened word and of the pairs of coordinates of its word**
(the reading `r̂ μ` of the product): the columns are a point of the one-slot algebra and the coordinates of the two
factors. -/
def rhatMul (_K : CellWordCode Y U e mu u) : Matrix (openedIdx S (keptWord Y U))
    (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U))) ℂ :=
  ((CRLY) mu).submatrix (keptIdxEquiv Y U)
    (fun p => ((PTE) p.1, (cellAppendEquiv Y U U).symm (cellKeptEquiv Y U p.2.1, cellKeptEquiv Y U p.2.2)))

/-- The read multiplication is the multiplication of the reads, reindexed along the kept
    coordinates. -/
theorem rhatMul_eq : K.rhatMul = K.reads.M.submatrix (keptIdxEquiv Y U)
    ((PTE).prodCongr ((cellKeptEquiv Y U).prodCongr (cellKeptEquiv Y U))) := by
  rw [reads_M]
  exact (submatrix_mul_one_kronecker_ofEquiv ((CRLY) mu) (cellAppendEquiv Y U U).symm (keptIdxEquiv Y U) (PTE)
    ((cellKeptEquiv Y U).prodCongr (cellKeptEquiv Y U))).symm

/-- **The product of the code at its opened word**: the reading of the product after the COPY product of the
one-slot algebra and the base change of the two opened words, scaled by `a`. -/
def mulW : Matrix (openedIdx S (keptWord Y U)) (openedIdx S (keptWord Y U) × openedIdx S (keptWord Y U)) ℂ :=
  K.a • (K.rhatMul * (SymPlGH.Record.Direct.copyProduct (oneSlotPt S) ⊗ₖ
    (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U))
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) ℂ)) *
    baseChange S (keptWord Y U) (keptWord Y U))

set_option maxHeartbeats 1100000 in
/-- **The product of the code at its opened word reads as the product of the code** (Lemma 15.17), given that the
passage of the one-slot algebra past the base word of the code is its passage through the old carrier of the letters
of charge `±1`: the balanced multiplication of the bundle is the COPY product after the base change
(`openedMul_eq`). -/
theorem mulEq (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U))) :
    K.embᴴ * K.mulW * (K.emb ⊗ₖ K.emb) = K.code.m := by
  have hmulW : K.mulW = K.a • (K.reads.M.submatrix (keptIdxEquiv Y U)
      ((PTE).prodCongr ((cellKeptEquiv Y U).prodCongr (cellKeptEquiv Y U))) *
      (SymPlGH.Record.Direct.copyProduct (oneSlotPt S) ⊗ₖ
        (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U))
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) ℂ)) *
      baseChange S (keptWord Y U) (keptWord Y U)) := by
    rw [mulW, rhatMul_eq]
  rw [hmulW]
  exact openedMul_code_eq (PTE) (cellKeptEquiv Y U) K.reads K.hab K.hs
    (cellPointT_magic Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw _) (pairPassage (oldWordCarrier S (keptWord Y U))) hpass

/-- The reading of the product with the coordinates of the concatenation of the two words is the reading of the
product with the pairs of coordinates (`wireCoordEquiv_append`). -/
theorem rhat_mu_cast : (rhat Y mu).submatrix id (Prod.map id (Equiv.cast (congrArg
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
      (wireKept_append period ((AlphY).rword U) ((AlphY).rword U)).symm))) =
    K.rhatMul.submatrix id ((Equiv.refl (oneSlotPt S)).prodCongr
      (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) (keptWord Y U))) :=
  submatrix_cols_congr ((CRLY) mu) (keptIdxEquiv Y U)
    (f := fun j : oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U ++ keptWord Y U) =>
      ((PTE) j.1, cellKeptEquiv Y (U ⊗ U) (Equiv.cast (congrArg
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
        (wireKept_append period ((AlphY).rword U) ((AlphY).rword U)).symm) j.2)))
    (g := fun j : oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U ++ keptWord Y U) =>
      ((PTE) j.1, (cellAppendEquiv Y U U).symm
        (Prod.map (cellKeptEquiv Y U) (cellKeptEquiv Y U)
          (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) (keptWord Y U) j.2))))
    (fun j => Prod.ext rfl
      ((Equiv.eq_symm_apply _).mpr (wireCoordEquiv_append Y ((AlphY).rword U) ((AlphY).rword U) j.2)))

/-- The product of the code at its opened word is the reading of the product after the merge of the two opened
words, scaled by `a`. -/
theorem mulW_eq_merge : K.mulW = K.a • ((rhat Y mu).submatrix id (Prod.map id (Equiv.cast (congrArg
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
      (wireKept_append period ((AlphY).rword U) ((AlphY).rword U)).symm))) *
    mergeOpened S (keptWord Y U) (keptWord Y U)) := by
  rw [rhat_mu_cast]
  exact smul_mul_merge K.a K.rhatMul _ _ ((Equiv.refl (oneSlotPt S)).prodCongr
    (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U) (keptWord Y U)))

set_option maxHeartbeats 590000 in
/-- **The product of the code is a member at its opened word**, given the merge of two opened words as a member: the
reading of the product is a member (`rhat_mem`) out of the opened word of the concatenation (`bank_keptWord_cast`),
the series join, and the scale `a` in the field (`currentCodeMapBank_smul`). -/
theorem mulMem (hmerge : mergeOpened S (keptWord Y U) (keptWord Y U) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U)))
        (shores (openedKeptWord D period (keptWord Y U))))
      (shores (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U)))
        (currents (openedKeptWord D period (keptWord Y U))))
      (currents (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
      (openedKeptChart S (keptWord Y U ++ keptWord Y U))) :
    K.mulW ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U)))
        (shores (openedKeptWord D period (keptWord Y U))))
      (shores (openedKeptWord D period (keptWord Y U)))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U)))
        (currents (openedKeptWord D period (keptWord Y U))))
      (currents (openedKeptWord D period (keptWord Y U)))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
      (openedKeptChart S (keptWord Y U)) := by
  obtain ⟨t, ht, hta⟩ := K.a_field
  have h1 := bank_keptWord_cast S (wireKept_append period ((AlphY).rword U) ((AlphY).rword U)) (rhat_mem Y K.hmu)
  have h2 := (Lp).currentCodeMapBank_series (chart_iso_classical (openedKeptChart_iso S _)) hmerge h1
  rw [mulW_eq_merge, ← hta]
  exact currentCodeMapBank_smul (Lp) h2 ht

/-! #### Algebraic entries -/

/-- The projection of the code has algebraic entries: its reading at the opened word is a member. -/
theorem P_algebraic : ∀ i j, IsAlgebraic ℚ (K.code.P i j) :=
  algebraic_of_submatrix ((CRLY) e) (keptIdxEquiv Y U) (keptIdxEquiv Y U) (rhat_algebraic Y K.he)

/-- The unit of the code has algebraic entries: the reading of the unit and the scale `b` have. -/
theorem η_algebraic : ∀ i u, IsAlgebraic ℚ (K.code.η i u) := by
  obtain ⟨t, -, htb⟩ := K.b_field
  have hW : ∀ i u, IsAlgebraic ℚ (K.unitW i u) := fun i u => by
    rw [unitW, Matrix.smul_apply, smul_eq_mul, ← htb]
    exact (isAlgebraic_complexEmbedding_record D.presentation.field t).mul
      (AlgEntries.mul (rhat_algebraic Y K.hu) (fun _ _ => isAlgebraic_one) i u)
  rw [← K.unitEq]
  exact AlgEntries.mul (AlgEntries.conjTranspose K.emb_algebraic) hW

/-- The product of the code has algebraic entries, given the passage and the merge as in `mulEq` and `mulMem`: the
product at the opened word is a member. -/
theorem m_algebraic (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U)))
    (hmerge : mergeOpened S (keptWord Y U) (keptWord Y U) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U)))
        (shores (openedKeptWord D period (keptWord Y U))))
      (shores (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U)))
        (currents (openedKeptWord D period (keptWord Y U))))
      (currents (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
      (openedKeptChart S (keptWord Y U ++ keptWord Y U))) :
    ∀ i p, IsAlgebraic ℚ (K.code.m i p) := by
  have hW := bank_entries_algebraic (Lp)
    (orderedProductChart_isometry _ _ (openedKeptChart_iso S _) (openedKeptChart_iso S _))
    (openedKeptChart_iso S _)
    (orderedProductChart_algebraic (openedKeptChart_algebraic S _) (openedKeptChart_algebraic S _))
    (openedKeptChart_algebraic S _) (K.mulMem hmerge)
  rw [← K.mulEq hpass]
  exact AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose K.emb_algebraic) hW)
    (AlgEntries.kronecker K.emb_algebraic K.emb_algebraic)

/-! #### The code on its range -/

/-- **Orthonormal coordinates of the range of the code with algebraic entries** (for Lemma 15.17): an isometry onto
the range of its projection, from `Fin` of its rank (`exists_algebraic_range_isometry_rank`). -/
noncomputable def rangeIso : Matrix K.code.H (Fin K.code.P.rank) ℂ :=
  (exists_algebraic_range_isometry_rank K.code.P K.P_algebraic K.code.idem K.code.adj).choose

/-- The range isometry of the code is an isometry. -/
theorem rangeIso_iso : K.rangeIsoᴴ * K.rangeIso = 1 :=
  (exists_algebraic_range_isometry_rank K.code.P K.P_algebraic K.code.idem K.code.adj).choose_spec.1

/-- The range of the range isometry is the projection of the code. -/
theorem rangeIso_range : K.rangeIso * K.rangeIsoᴴ = K.code.P :=
  (exists_algebraic_range_isometry_rank K.code.P K.P_algebraic K.code.idem K.code.adj).choose_spec.2.1

/-- The entries of the range isometry are algebraic. -/
theorem rangeIso_algebraic : ∀ i a, IsAlgebraic ℚ (K.rangeIso i a) :=
  (exists_algebraic_range_isometry_rank K.code.P K.P_algebraic K.code.idem K.code.adj).choose_spec.2.2

/-- **The code on its range** (Lemma 15.17): the code compressed to the coordinates of the range of its projection,
with projection `1`. -/
noncomputable def codeR : Codes.FrobCode := K.code.compress K.rangeIso K.rangeIso_iso K.rangeIso_range

/-- **The isometry of the code on its range into its opened word**: the permutation of the coordinates after the
coordinates of the range. -/
noncomputable def embR : Matrix (openedIdx S (keptWord Y U)) K.codeR.H ℂ := K.emb * K.rangeIso

/-- The range embedding of the code is an isometry. -/
theorem embR_iso : K.embRᴴ * K.embR = 1 :=
  Codes.FrobCode.compress_emb_iso K.code K.rangeIso K.rangeIso_iso K.emb K.emb_iso

/-- **The range of the code at its opened word is the reading of its projection** ((R1′)). -/
theorem embR_range : K.embR * K.embRᴴ = rhat Y e :=
  (Codes.FrobCode.compress_emb_range K.code K.rangeIso K.rangeIso_range K.emb).trans
    (ofEquiv_symm_conj (keptIdxEquiv Y U) K.code.P)

/-- The entries of the range embedding are algebraic. -/
theorem embR_algebraic : ∀ i a, IsAlgebraic ℚ (K.embR i a) :=
  AlgEntries.mul K.emb_algebraic K.rangeIso_algebraic

/-- **The range of the code on its range is a member at its opened word**: the reading of the projection. -/
theorem full_r : K.embR * K.embRᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period (keptWord Y U)))
    (shores (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
    (currents (openedKeptWord D period (keptWord Y U))) (openedKeptChart S (keptWord Y U))
    (openedKeptChart S (keptWord Y U)) := by
  rw [embR_range]
  exact rhat_mem Y K.he

/-- The projection of the code on its range is a member at its opened word. -/
theorem projR : K.embR * K.codeR.P * K.embRᴴ ∈ (Lp).currentCodeMapBank
    (shores (openedKeptWord D period (keptWord Y U))) (shores (openedKeptWord D period (keptWord Y U)))
    (currents (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
    (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)) := by
  have h1 : K.codeR.P = 1 := Codes.FrobCode.compress_P K.code K.rangeIso K.rangeIso_iso K.rangeIso_range
  rw [h1, Matrix.mul_one]
  exact K.full_r

/-- The range embedding carries the unit of the word to the unit of the range code. -/
theorem unit_eq_r : K.embRᴴ * K.unitW = K.codeR.η :=
  Codes.FrobCode.compress_unitEq K.code K.rangeIso K.emb K.unitW K.unitEq

/-- The range embedding carries the multiplication of the word to that of the range code, given the pair passage. -/
theorem mul_eq_r (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U))) :
    K.embRᴴ * K.mulW * (K.embR ⊗ₖ K.embR) = K.codeR.m :=
  Codes.FrobCode.compress_mulEq K.code K.rangeIso K.emb K.mulW (K.mulEq hpass)

/-- The entries of the projection of the range code are algebraic. -/
theorem codeR_P_algebraic : ∀ a b, IsAlgebraic ℚ (K.codeR.P a b) :=
  Codes.FrobCode.compress_P_algebraic K.code K.rangeIso K.rangeIso_iso K.rangeIso_range

/-- The entries of the unit of the range code are algebraic. -/
theorem codeR_η_algebraic : ∀ a u, IsAlgebraic ℚ (K.codeR.η a u) :=
  Codes.FrobCode.compress_η_algebraic K.code K.rangeIso K.rangeIso_iso K.rangeIso_range K.rangeIso_algebraic
    K.η_algebraic

/-- The entries of the multiplication of the range code are algebraic, given the pair passage. -/
theorem codeR_m_algebraic (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U)))
    (hmerge : mergeOpened S (keptWord Y U) (keptWord Y U) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U)))
        (shores (openedKeptWord D period (keptWord Y U))))
      (shores (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U)))
        (currents (openedKeptWord D period (keptWord Y U))))
      (currents (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
      (openedKeptChart S (keptWord Y U ++ keptWord Y U))) :
    ∀ a p, IsAlgebraic ℚ (K.codeR.m a p) :=
  Codes.FrobCode.compress_m_algebraic K.code K.rangeIso K.rangeIso_iso K.rangeIso_range K.rangeIso_algebraic
    (K.m_algebraic hpass hmerge)

end CellWordCode

/-! ### The code of the centre of the cell -/

/-- **The scale of the product of the code of the centre is the value of a nonzero element of the field**
(Lemma 15.23; `liftCentreScaleA_field` at the centres at `1`, through a component acting nonzero on the host). -/
theorem za_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = za Y := by
  obtain ⟨i, hi⟩ := Detectors.Alpha.LiftCentres.exists_lact_ne_zero (CentresOneY) (host_lact_one_ne_zero Y)
  exact liftCentreScaleA_field Y (CentresOneY) i hi

/-- **The scale of the unit of the code of the centre is the value of a nonzero element of the
field** (for Lemma 15.17). -/
theorem zb_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = zb Y := by
  obtain ⟨i, hi⟩ := Detectors.Alpha.LiftCentres.exists_lact_ne_zero (CentresOneY) (host_lact_one_ne_zero Y)
  exact liftCentreScaleB_field Y (CentresOneY) i hi

set_option maxHeartbeats 660000 in
/-- The code of the centre of the cell on the host word, as built from the centre lift of the host. -/
noncomputable def zWordCodeOf :=
  CellWordCode.ofRangePassage Y (CentreY).toRangePassage
    (VacuumPassage.centreCode_mul_scaled (HostY) (CentresOneY).dB (CentresOneY).dB_pos
      (CentresOneY).centre_adjoint_one (CentresOneY).column_one
      (cellHost_mul_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm))
    (cellCentreLift_unit_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (zab Y)
    (cellCentreLiftE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (cellCentreLiftMul₀_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (cellHostUnit₀_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (za_field Y) (zb_field Y)

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}

/-- The projection of a code of the cell. -/
abbrev projOf (_K : CellWordCode Y U e mu u) : U ⟶ U := e

/-- The unscaled product of a code of the cell. -/
abbrev mulOf (_K : CellWordCode Y U e mu u) : U ⊗ U ⟶ U := mu

/-- The unscaled unit of a code of the cell. -/
abbrev unitOf (_K : CellWordCode Y U e mu u) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U := u

end CellWordCode

/-- The projection of the code of the centre of the cell. -/
noncomputable abbrev zCodeProj := (zWordCodeOf Y).projOf

/-- The unscaled product of the code of the centre of the cell. -/
noncomputable abbrev zCodeMul := (zWordCodeOf Y).mulOf

/-- The unscaled unit of the code of the centre of the cell. -/
noncomputable abbrev zCodeUnit := (zWordCodeOf Y).unitOf

/-- **The code of the centre of the cell on the host word** (Lemma 15.17): the centre projection of the
host with the product and the unit of the host before scaling, the scales `a`, `b` of `zReads`. -/
noncomputable def zWordCode : CellWordCode Y (HostY).obj (zCodeProj Y) (zCodeMul Y) (zCodeUnit Y) :=
  zWordCodeOf Y

end RNatCell

end SymPlGH.Evaluation.Odd.Record
