module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootFrame
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootPass
public import SymPlGH.Evaluation.Frames.FrameOperationsBank
public import SymPlGH.Evaluation.Frames.SlotReadersResolution

/-!
# The readers of the letters, realized with no leg

Lemma 13.19 (a reader which is a natural dagger action of a code splits a strand into the projections
`Θ_i = Σ_c R(γ_j(c)) ⊗ ρ_c`), Lemma 13.28 (the regular projection is central).

At a line placement with a frame: the coaction of the lines of a sort on a one-letter word is a member when it is one at
the letter chart (`LinesPlacement.wordChCoact`), and a frame map beside a word that is a member and commutes with the
range projection of an isometric opening `ι` realizes its compression (`LinePlacement.realized_refWord`).

At the placement of a code family the reader `Θ_i` of a letter `a` at its slot `i`, read in `ℂ` as `Σ_c z_{c,j} ⊗ ρ_c`
(`j` the slot of the reader), is realized by the literal slot reader `Σ_x R(γ_j(e_x)) ⊗ ρ_x` (`realized_reader`): it is
a member when the coaction `(x, y') y ↦ ρ_⟨s,x⟩ y' y` of the letter is, it commutes with the regular projection
(`literalSlotReader_regular`), and its compression is the compression of the reader with the regular slot images
(`compress_regularSlotReader`), which is `Σ_c z_{c,j} ⊗ ρ_c` since the frame product is central for the regular
projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp))

/-- **The coaction of the lines of a sort on a one-letter word is a member** when it is a member at the letter
chart. -/
theorem wordChCoact (a : Fin D.letters) (s : D.sorts)
    (act : Lp.LineX s → Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)
    (hδ : (fun (cy : Lp.LineX s × Fin (D.letterDim a)) y => act cy.1 (cy.2, ()) (y, ())) ∈
      Rp.currentCodeMapBank (shores (Lp.letterWord a)) (Fin.append (shores (Lp.lineWord s)) (shores (Lp.letterWord a)))
        (currents (Lp.letterWord a)) (Fin.append (currents (Lp.lineWord s)) (currents (Lp.letterWord a)))
        (Lp.letterChart a) (orderedProductChart (Lp.lineChart s) (Lp.letterChart a))) :
    coactionMatrix act ∈ Rp.currentCodeMapBank (shores (Lp.wordW [a]))
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.wordW [a]))) (currents (Lp.wordW [a]))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.wordW [a]))) (Lp.wordCh [a])
      (orderedProductChart (Lp.lineChart s) (Lp.wordCh [a])) := by
  have E1 := Rp.currentCodeMapBank_assocOutputRight (Rp.currentCodeMapBank_parallel hδ (Lp.wordCh_wire []))
  have r := Rp.currentCodeMapBank_recastCuts (u' := shores (Lp.wordW [a]))
    (v' := Fin.append (shores (Lp.lineWord s)) (shores (Lp.wordW [a])))
    (p' := currents (Lp.wordW [a]))
    (q' := Fin.append (currents (Lp.lineWord s)) (currents (Lp.wordW [a])))
    (A' := Lp.wordCh [a]) (B' := orderedProductChart (Lp.lineChart s) (Lp.wordCh [a])) E1 rfl rfl
    (shores_tensor _ _).symm (congrArg (Fin.append (shores (Lp.lineWord s))) (shores_tensor _ _).symm)
    (currents_tensor _ _).symm
    (congrArg (Fin.append (currents (Lp.lineWord s))) (currents_tensor _ _).symm)
    (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext ⟨c, y', u⟩ ⟨y, v⟩
  show act c (y', u) (y, v) = act c (y', ()) (y, ()) * (1 : Matrix Unit Unit ℂ) u v
  rw [show u = v from rfl, Matrix.one_apply_eq, mul_one]

end LinesPlacement

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) {ι : Matrix T D.Reg ℂ} (hι : ιᴴ * ι = 1)

include hι in
/-- **A frame map beside a word commuting with the regular projection is realized**: its compression is realized by
it, when it is a member at the frame chart beside the chart of the word. -/
theorem realized_refWord (w : List (Fin D.letters))
    (Lit : Matrix (T × WordIdx D.letterDim w) (T × WordIdx D.letterDim w) ℂ)
    (memLit : Lit ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores (Lp.wordW w)))
      (Fin.append (shores Lp.frameWord) (shores (Lp.wordW w))) (Fin.append (currents Lp.frameWord)
        (currents (Lp.wordW w))) (Fin.append (currents Lp.frameWord) (currents (Lp.wordW w)))
      (orderedProductChart Lp.frameChart (Lp.wordCh w)) (orderedProductChart Lp.frameChart (Lp.wordCh w)))
    (comm : ((ι * ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) * Lit =
      Lit * ((ι * ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))) :
    Lp.Realized ι (.prod .ref (.word w)) (.prod .ref (.word w))
      ((ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) * Lit *
        (ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))) := by
  refine (Lp.realized_compress hι (s := .prod .ref (.word w)) (t := .prod .ref (.word w)) (M := Lit)
    (Or.inr (ResiduePalette.scaledMem_of_mem ?_)) ?_).congr Lp ι ?_
  · exact Rp.currentCodeMapBank_recastCuts memLit rfl rfl (shores_tensor _ _).symm (shores_tensor _ _).symm
      (currents_tensor _ _).symm (currents_tensor _ _).symm (Equiv.refl _) (Equiv.refl _) rfl rfl
  · rw [lineProjR_ref_word]
    exact comm
  · change (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) * Lit *
      (ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]

end LinePlacement

/-! ## The readers at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)

/-- Reindexing the columns of a product reindexes the columns of its right factor. -/
theorem mul_submatrix_id_col {α β γ δ : Type} [Fintype β] (A : Matrix α β ℂ) (B : Matrix β γ ℂ) (f : δ → γ) :
    (A * B).submatrix id f = A * B.submatrix id f := by
  ext i k
  simp [Matrix.mul_apply]

/-- **The compression of a right multiplication on the full frame** is the compressed right multiplication by the
compression of the element. -/
theorem compress_rightMulM (v : F.Tup sort → ℂ) :
    R.ιᴴ * rightMulM (F.frameMul sort) v * R.ι =
      Matrix.of fun i k => ∑ b, F.compMul sort R.ι i (k, b) * (R.ιᴴ *ᵥ v) b := by
  set Vc : Matrix (F.Tup sort) Unit ℂ := Matrix.of fun t _ => v t with hVc
  have hR : R.ιᴴ * F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) =
      R.ιᴴ * F.frameMul sort := by
    rw [Matrix.mul_assoc, SlotResolution.frameMul_regular_right, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso,
      Matrix.one_mul]
  have hrm : rightMulM (F.frameMul sort) v * R.ι =
      F.frameMul sort * (R.ι ⊗ₖ Vc).submatrix id (fun k => (k, ())) := by
    ext t k
    simp only [rightMulM, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, hVc]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * (R.ι ⊗ₖ Vc) =
      (R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ (R.ιᴴ * Vc)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc R.ιᴴ * rightMulM (F.frameMul sort) v * R.ι
      = R.ιᴴ * F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) *
          (R.ι ⊗ₖ Vc).submatrix id (fun k => (k, ())) := by
        rw [hR, Matrix.mul_assoc, hrm, Matrix.mul_assoc]
    _ = F.compMul sort R.ι * ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ (R.ιᴴ * Vc)).submatrix id
          (fun k => (k, ())) := by
        rw [Matrix.mul_assoc, ← mul_submatrix_id_col, h2, mul_submatrix_id_col, ← Matrix.mul_assoc]
        rfl
    _ = _ := by
        ext i k
        rw [Matrix.mul_apply, Fintype.sum_prod_type,
          Fintype.sum_eq_single k (fun a ha => Finset.sum_eq_zero fun b _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha])]
        simp [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, hVc]

/-- The merge of a point into a slot, entrywise: the compressed product by the compressed slot image. -/
theorem slotRight_apply (c : F.Pt) (j : Fin (n + 2)) (k' k : Fin D.rdim) :
    R.slotRight c j k' k =
      ∑ b, F.compMul sort R.ι k' (k, b) * (R.ιᴴ *ᵥ fun t => F.slotImageOn sort j c t ()) b := by
  unfold SlotResolution.slotRight
  rw [← F.compMul_eq_compMulOf sort R.ι]
  simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Fintype.sum_eq_single k (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [hx])]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun b _ => ?_
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (a : Fin D.letters) (ρa : F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hδ : (fun (cy : F.X (D.letterSort a) × Fin (D.letterDim a)) y => ρa ⟨D.letterSort a, cy.1⟩ cy.2 y) ∈
    Rp.currentCodeMapBank (shores (S.letterWord a))
      (Fin.append (shores (S.codeWord (D.letterSort a))) (shores (S.letterWord a))) (currents (S.letterWord a))
      (Fin.append (currents (S.codeWord (D.letterSort a))) (currents (S.letterWord a))) (S.letterChart a)
      (orderedProductChart (S.codeChart (D.letterSort a)) (S.letterChart a)))

/-- The action of the points of the sort of a letter on the coordinates of the one-letter word. -/
def letterAct : F.X (D.letterSort a) → Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ :=
  fun x y' y => ρa ⟨D.letterSort a, x⟩ y'.1 y.1

namespace SlotPlacementData

include hδ in
/-- **The coaction of a letter on its one-letter word is a member.** -/
theorem wordChCoact : coactionMatrix (letterAct a ρa) ∈ Rp.currentCodeMapBank (shores (S.wordW [a]))
    (Fin.append (shores (S.codeWord (D.letterSort a))) (shores (S.wordW [a]))) (currents (S.wordW [a]))
    (Fin.append (currents (S.codeWord (D.letterSort a))) (currents (S.wordW [a]))) (S.wordCh [a])
    (orderedProductChart (S.codeChart (D.letterSort a)) (S.wordCh [a])) :=
  S.toLines.wordChCoact a (D.letterSort a) (letterAct a ρa) hδ

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
