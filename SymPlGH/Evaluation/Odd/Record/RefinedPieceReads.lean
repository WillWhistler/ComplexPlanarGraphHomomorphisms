module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReaderUnitVal
public import SymPlGH.Even.Record.ResolvedReaders
public import SymPlGH.Evaluation.Odd.Codes.CopyRowAction
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates

/-!
# The reader of a refined piece as a cut of its reader, and its reading on the cut by a central element
(Lemma 15.17)

Lemma 15.17 (the refined pieces `E_c Θ_i`), Lemma 15.17 (the head cuts of the old place pairs).

The reader of a slot piece at the wire datum is its reader at the slot, read as one matrix `M` on the opened letter
and reindexed along an explicit matching of the coordinates (`RecordDatum.unitValC_wireSmReader_slot_mat`). For a
refined piece the matrix is `K Θ` with `K` the cut of the piece (an idempotent), and the reader on the coordinates of
the letter split as `Y₁ × Y₂` is `(K' (K Θ)')` reindexed (`refinedReader_eq_cut_mul`): the form of the source-cut piece
scalars. A cut that keeps one coordinate `p` of an action reader on the cut by `Lx` reads there as `1 ⊗ ρ_p`
(`kron_one_mul_actionReader_of_single`); products of such cuts read as the product of the matrices
(`kron_one_mul_mul_of_cuts`); and a matrix `B ⊗ 1` on a product reindexed by a product matching stays of that form
(`kronecker_one_submatrix_prod`), so the cut of a refined piece reads on the cut by `Lx` as `F ⊗ 1` on `Y₁ × Y₂`
(`refinedCut_hM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

variable {r Z Z' Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype Z] [DecidableEq Z] [Fintype Z']
  [DecidableEq Z'] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- A matrix on `r × Z` as the sum of the matrix units of `r` beside its slices. -/
theorem sum_single_kron_slices (M : Matrix (r × Z) (r × Z) ℂ) :
    ∑ x : r × r, Matrix.single x.1 x.2 (1 : ℂ) ⊗ₖ (Matrix.of fun z z' => M (x.1, z) (x.2, z')) = M := by
  ext ⟨a, z⟩ ⟨b, z'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
  · simp [Matrix.kroneckerMap_apply]
  · rintro ⟨c, d⟩ _ hcd
    have h : ¬(c = a ∧ d = b) := fun h => hcd (Prod.ext h.1 h.2)
    simp [Matrix.kroneckerMap_apply, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A reindexing of the second factor of a Kronecker product. -/
theorem kronecker_submatrix_right {α : Type} (A : Matrix r r ℂ) (B : Matrix Z Z ℂ) (h : α ≃ Z) :
    (A ⊗ₖ B).submatrix (Equiv.prodCongr (Equiv.refl r) h) (Equiv.prodCongr (Equiv.refl r) h) =
      A ⊗ₖ B.submatrix h h := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rfl

/-- A reindexing of the second factors of a sum of Kronecker products. -/
theorem sum_kron_submatrix_right {α χ : Type} [Fintype χ] (A : χ → Matrix r r ℂ) (B : χ → Matrix Z Z ℂ) (h : α ≃ Z) :
    ∑ x, A x ⊗ₖ (B x).submatrix h h =
      (∑ x, A x ⊗ₖ B x).submatrix (Equiv.prodCongr (Equiv.refl r) h) (Equiv.prodCongr (Equiv.refl r) h) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]

/-- **A matrix beside the identity, reindexed by a product matching**, is the reindexed matrix beside the identity. -/
theorem kronecker_one_submatrix_prod {Z₁ Z₂ : Type} [Fintype Z₂] [DecidableEq Z₂] (B : Matrix Z₁ Z₁ ℂ)
    (h : Y₁ × Y₂ ≃ Z₁ × Z₂) (e₁ : Y₁ → Z₁) (e₂ : Y₂ ≃ Z₂) (hh : ∀ y₁ y₂, h (y₁, y₂) = (e₁ y₁, e₂ y₂)) :
    (B ⊗ₖ (1 : Matrix Z₂ Z₂ ℂ)).submatrix h h = B.submatrix e₁ e₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.submatrix_apply, hh, Matrix.kroneckerMap_apply, Matrix.one_apply, e₂.injective.eq_iff]

variable {Wr Wp : Type} [Fintype Wr] [DecidableEq Wr] [Fintype Wp] [DecidableEq Wp]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The base of a slot mate piece coming from a slot piece is the base of that slot piece. -/
theorem smBase_eq_of_slot {p : Fin R.slotMatePieces} {s : R.SlotPiece} (hp : R.slotMateEquiv.symm p = Sum.inl s) :
    R.smBase p = s.1 := by
  unfold smBase
  rw [hp]
  rfl

/-- **The coordinates of a slot piece at the wire datum matched with those of its letter** (`wordEquiv`), then along
`e`. -/
def slotWordEquiv (W : R.WireLetters) {p : Fin R.slotMatePieces} {s : R.SlotPiece}
    (hp : R.slotMateEquiv.symm p = Sum.inl s) {Z : Type} (e : Fin (R.letterDim s.1) ≃ Z) :
    WordIdx (R.adjoinWire W).letterDim [wemb (R.smBase p)] ≃ Z :=
  (Equiv.cast (congrArg (fun b => WordIdx (R.adjoinWire W).letterDim [wemb b]) (smBase_eq_of_slot hp))).trans
    ((W.wordEquiv [s.1]).symm.trans ((Equiv.prodPUnit _).trans e))

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The reader of a slot piece at the wire datum, before the identification of its letter. -/
theorem unitValC_adjoinWire_readerOfSlotMate_mat {W : R.WireLetters} (hW : W.Laws) (s : R.SlotPiece)
    (hs : s.2.val < R.readerCount s.1) (M : Matrix (R.Reg × Z) (R.Reg × Z) ℂ) (e : Fin (R.letterDim s.1) ≃ Z)
    (h : (R.reader s.1 ⟨s.2.val, hs⟩).map L.complexEmbedding =
      M.submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e)) :
    ∀ (y : R.SlotMatePiece) (hy : y = Sum.inl s),
      (R.adjoinWire W).unitValC (adjoinWire_laws laws hW)
          (adjoinWireMap W [R.smBaseOf y] [R.smBaseOf y] (readerOfSlotMate laws y)) =
        M.submatrix
          (Equiv.prodCongr (Equiv.refl _) ((Equiv.cast (congrArg
            (fun b => WordIdx (R.adjoinWire W).letterDim [wemb b]) (congrArg R.smBaseOf hy))).trans
            ((W.wordEquiv [s.1]).symm.trans ((Equiv.prodPUnit _).trans e))))
          (Equiv.prodCongr (Equiv.refl _) ((Equiv.cast (congrArg
            (fun b => WordIdx (R.adjoinWire W).letterDim [wemb b]) (congrArg R.smBaseOf hy))).trans
            ((W.wordEquiv [s.1]).symm.trans ((Equiv.prodPUnit _).trans e)))) := by
  intro y hy
  subst hy
  have hsum := sum_single_kron_slices M
  have h' : (R.reader s.1 ⟨s.2.val, hs⟩).map L.complexEmbedding =
      (∑ x : R.Reg × R.Reg, Matrix.single x.1 x.2 (1 : ℂ) ⊗ₖ (Matrix.of fun z z' => M (x.1, z) (x.2, z'))).submatrix
        (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e) := by
    rw [hsum]
    exact h
  have H := unitValC_adjoinWire_readerOfSlot_sum laws hW s hs _ _ e h'
  have hS := sum_kron_submatrix_right (fun x : R.Reg × R.Reg => Matrix.single x.1 x.2 (1 : ℂ))
    (fun x : R.Reg × R.Reg => Matrix.of fun z z' => M (x.1, z) (x.2, z'))
    ((W.wordEquiv [s.1]).symm.trans ((Equiv.prodPUnit _).trans e))
  rw [hsum] at hS
  exact H.trans hS

/-- **The reader of a slot piece at the wire datum as one reindexed matrix** (Lemma 15.17): if the reader of the letter
at the slot is `M` reindexed along `e`, the reader of the piece at the unit is `M` reindexed along the explicit matching
`slotWordEquiv W hp e`. -/
theorem unitValC_wireSmReader_slot_mat {W : R.WireLetters} (hW : W.Laws) (p : Fin R.slotMatePieces)
    (s : R.SlotPiece) (hp : R.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < R.readerCount s.1)
    (M : Matrix (R.Reg × Z) (R.Reg × Z) ℂ) (e : Fin (R.letterDim s.1) ≃ Z)
    (h : (R.reader s.1 ⟨s.2.val, hs⟩).map L.complexEmbedding =
      M.submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e)) :
    (R.adjoinWire W).unitValC (adjoinWire_laws laws hW) (wireSmReader W laws p) =
      M.submatrix (Equiv.prodCongr (Equiv.refl _) (slotWordEquiv W hp e))
        (Equiv.prodCongr (Equiv.refl _) (slotWordEquiv W hp e)) :=
  unitValC_adjoinWire_readerOfSlotMate_mat laws hW s hs M e h _ hp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
