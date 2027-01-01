module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootScaled
public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordShape

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized pieces of the record terms at a placement of the member frame of a merged frame

Lemma 13.28 (slot products, units, adjoints and permutations on the full frame are actual; the
multiplication by a pattern indicator is a central orthogonal projection; the full frame is restricted to the
regular part only at the end), Lemma 13.19 (a word is passed by successive passages; a reader which is a natural
dagger action of a code splits a strand into the projections `Θ_i`), Lemma 13.25 (the coupons and their completions),
Lemma 13.27 (the cable commutes with the regular projection; `π_g = m(I ⊗ α_g)`), Lemma 15.17 and Theorem 15.20.

At a placement `Lp` of the member frame of a merged frame `MF`, the realized pieces of the record terms
(`LinePlacement.RootPieces` at the opening `MF.ι`) come from the ties of the datum with the frame (`MergedTies`), its
slot action (`MergedActionTie`), and members at the placement of operations of the full frame:

* the product: the frame product is a member and the regular projection is central for it, so the compressed frame
  product, which is the product of the datum (`MergedTies.mulMat_map`), is realized;
* the twisted components: a slot exchange of the full frame is a member commuting with the regular projection, so its
  compression `α_{g'}` is realized; and `Π_g (1 ⊗ ·) = π_{g'}^* α_{g'}` (`MergedTies.resUnit_map`) by the unit law of
  the regular part;
* the passages through the words: a passage of the full frame through a word that is a member commuting with the
  regular projection realizes its compression, the passage of the datum; the inverse passage is its adjoint;
* the readers: the literal reader `(β_j ⊗ 1)(1 ⊗ δ)` of a letter at the place `j` of the reader
  (`LinePlacement.mergedReaderMat`: the coaction of the lines of its sort on the letter, then the right merge of the
  line into the place in the full frame) is a member commuting with the regular projection, and its compression is
  `Σ_c z_{c,j} ⊗ ρ_c`, and the reader of the datum is the product of these along its reader word;
* the coupons, as members between the words of the letters.

`LinePlacement.mergedRootPieces` is this statement, with the passages of the full frame through the words given with
their regularity and their compressions; `mergedRootPieces_of_placement` takes passages of the merged frame through
the words and the coupons in the forms of `mergedStateMembers_of_placement`. With the left multiplication by the root
realized (`LinePlacement.mergedRealized_leftMul`, for a root state that is a member up to a nonzero factor), the
values at the unit of the squares of record terms with root insertions are zero or actual
(`LinePlacement.mergedRootTerm_frameAct`).

At the placement of a code family (`SlotPlacementData`) and the merged frame of a slot resolution
(`SlotResolution.toMergedFrame`), with the hypotheses of `SlotPlacementData.root_pieces` and of
`SlotPlacementData.rootTerm_frameAct_of_leftMul`, these give the same conclusions
(`SlotPlacementData.mergedRootPieces`, `SlotPlacementData.mergedRootTerm_frameAct_of_leftMul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.MergedFrame

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- **The full-frame right merge of a line into a place commutes with the regular projection** (Lemma 13.28: the
regular projection is central for the frame product). -/
theorem frameRight_regular (c : MF.P) (j : MF.Q) :
    MF.frameRight c j * (MF.ι * MF.ιᴴ) = MF.ι * MF.ιᴴ * MF.frameRight c j := by
  rw [frameRight, Matrix.mul_assoc, ← kronecker_one_mul_insertRightUnit, ← Matrix.mul_assoc, MF.regular_left,
    Matrix.mul_assoc]

/-- **The full-frame right merge of a line into a place compresses to the merge.** -/
theorem compress_frameRight (c : MF.P) (j : MF.Q) : MF.ιᴴ * MF.frameRight c j * MF.ι = MF.z c j := by
  rw [MF.slotState_right, Matrix.mul_assoc, MF.iso, Matrix.mul_one]

end SymPlGH.Evaluation.Frames.MergedFrame

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## The ties of the datum in the regular coordinates -/

namespace MergedTies

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  {MF : MergedFrame D.sorts slots D.rdim} {slotOf : Fin D.slotWidth → MF.Q}
  {ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ} {rC : Fin D.rdim → ℂ}
  (ties : MergedTies D MF slotOf ρ rC)

include ties in
/-- **The product of the datum read in `ℂ` is the compressed frame product.** -/
theorem mulMat_map : D.mulMat.map L.complexEmbedding = MF.ιᴴ * MF.frameMul * (MF.ι ⊗ₖ MF.ι) := by
  rw [← MF.mul_eq]
  ext i ⟨a, b⟩
  exact ties.mul i a b

include ties in
/-- The unit of the datum read in `ℂ` is the unit of the regular part. -/
theorem unit_map (r : Fin D.rdim) : L.complexEmbedding (D.unit r) = MF.Fr.unit r := by
  rw [ties.unit, MF.unit_eq]

include ties in
/-- **`Π_g (1 ⊗ ·) = π_{g'}^* α_{g'}` in `ℂ`** (Lemma 13.27), when the slot action of the datum at `g` is the action of
the regular part at `g'`: the resolution of the datum is `π_{g'}^* π_{g'}`, and `π_{g'}(1 ⊗ ·) = α_{g'}` by the unit
law of the regular part. -/
theorem resUnit_map (laws : D.Laws) (g : D.Perms) (g' : SlotPerm slots)
    (hα : ∀ r r', L.complexEmbedding (D.slotAction g r r') = MF.Fr.α g' r r') :
    (D.resUnit g).map L.complexEmbedding = (framePi MF.Fr.mul MF.Fr.α g')ᴴ * MF.Fr.α g' := by
  have hres := mergedAction_resolution D laws MF ties.mul g g' hα
  ext ab r
  simp only [Matrix.map_apply, RecordDatum.resUnit, Matrix.of_apply, map_sum, map_mul, ties.unit_map]
  have e1 : ∀ u, L.complexEmbedding (D.resolution g ab (u, r)) = MF.resProj g' ab (u, r) := fun u => by
    rw [← hres]
    rfl
  simp only [e1, MergedFrame.resProj, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [framePi, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hy : ∀ t, ∑ u, MF.Fr.mul i (u, t) * MF.Fr.α g' t r * MF.Fr.unit u =
      (if i = t then 1 else 0) * MF.Fr.α g' t r := by
    intro t
    rw [← MF.Fr.unit_mul i t, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [hy, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include ties in
/-- **The left multiplication by the root of the datum read in `ℂ`** is the compressed left multiplication by `rC`. -/
theorem leftMul_root_map :
    (D.leftMul D.root).map L.complexEmbedding = lineCompLeftMul (MF.ιᴴ * MF.frameMul * (MF.ι ⊗ₖ MF.ι)) rC := by
  rw [← MF.mul_eq]
  ext i b
  simp only [Matrix.map_apply, RecordDatum.leftMul, lineCompLeftMul, Matrix.of_apply, map_sum, map_mul, ties.root]
  exact Finset.sum_congr rfl fun a _ => by rw [ties.mul i a b]

end MergedTies

/-! ## Sums over the lines of a sort -/

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP)

/-- **A sum over the lines vanishing off a sort is the sum over the line coordinates of that sort.** -/
theorem sum_lineX (s : D.sorts) (G : P → ℂ) (hG : ∀ c, sortP c ≠ s → G c = 0) :
    ∑ c, G c = ∑ x : Lc.LineX s, G (Lc.linePt x) := by
  rw [← sum_subtype_of_vanish (fun c => sortP c = s) G hG]
  exact Fintype.sum_equiv (Lc.lineEquiv s) _ _ fun c => by rw [Lc.linePt_lineEquiv]

end LineCoords

/-! ## The literal readers at a placement of the member frame of a merged frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp))

/-- **The literal reader of a letter at a place** (Lemma 13.19): the coaction
`δ y = Σ_x e_x ⊗ ρ_x y` of the lines of the sort `s` on the one-letter word, then the right merge `β_j` of the line
into the place `j` of the full frame, `(β_j ⊗ 1)(1 ⊗ δ)`. -/
def mergedReaderMat (j : MF.Q) (s : D.sorts) (a : Fin D.letters)
    (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) :
    Matrix (MF.T × WordIdx D.letterDim [a]) (MF.T × WordIdx D.letterDim [a]) ℂ :=
  (Lp.rightMergeOf (fun c => MF.frameRight c j) s ⊗ₖ
      (1 : Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)) *
    ((1 : Matrix MF.T MF.T ℂ) ⊗ₖ coactionMatrix (fun (x : Lp.LineX s) (y' y : WordIdx D.letterDim [a]) =>
      ρa (Lp.linePt x) y'.1 y.1)).submatrix (Equiv.prodAssoc _ _ _) id

/-- **The literal reader is `Σ_x β_j(x) ⊗ ρ_x`**: the full-frame right merge of the point of each line coordinate
tensored with its action on the letter. -/
theorem mergedReaderMat_eq (j : MF.Q) (s : D.sorts) (a : Fin D.letters)
    (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) :
    Lp.mergedReaderMat MF j s a ρa = ∑ x : Lp.LineX s, MF.frameRight (Lp.linePt x) j ⊗ₖ
      (Matrix.of fun (y' y : WordIdx D.letterDim [a]) => ρa (Lp.linePt x) y'.1 y.1) := by
  ext ⟨t', y'⟩ ⟨t, y⟩
  rw [Matrix.sum_apply, mergedReaderMat, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y']
    · simp [Matrix.kroneckerMap_apply, coactionMatrix, LineCoords.rightMergeOf]
    · intro y'' _ h
      simp [Matrix.kroneckerMap_apply, Ne.symm h]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y'' _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb]
  · simp

/-- **The literal reader commutes with the regular projection** (Lemma 13.28). -/
theorem mergedReaderMat_regular (j : MF.Q) (s : D.sorts) (a : Fin D.letters)
    (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) :
    ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)) *
        Lp.mergedReaderMat MF j s a ρa =
      Lp.mergedReaderMat MF j s a ρa *
        ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)) := by
  rw [Lp.mergedReaderMat_eq, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    MF.frameRight_regular]

/-- **The compression of the literal reader is `Σ_x z_{x,j} ⊗ ρ_x`.** -/
theorem mergedReaderMat_compress (j : MF.Q) (s : D.sorts) (a : Fin D.letters)
    (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) :
    (MF.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)) * Lp.mergedReaderMat MF j s a ρa *
        (MF.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)) =
      ∑ x : Lp.LineX s, MF.z (Lp.linePt x) j ⊗ₖ
        (Matrix.of fun (y' y : WordIdx D.letterDim [a]) => ρa (Lp.linePt x) y'.1 y.1) := by
  rw [Lp.mergedReaderMat_eq, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    MF.compress_frameRight]

/-- **The literal reader is a member** at the frame chart beside the chart of the one-letter word, when the right
merge of the lines of the sort into the place and the coaction of the lines on the letter are members. -/
theorem mergedReaderMat_mem (j : MF.Q) (s : D.sorts) (a : Fin D.letters)
    (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (merge : Lp.rightMergeOf (fun c => MF.frameRight c j) s ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s))) (shores Lp.frameWord)
      (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s))) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart (Lp.lineChart s)) Lp.frameChart)
    (hδ : (fun (cy : Lp.LineX s × Fin (D.letterDim a)) y => ρa (Lp.linePt cy.1) cy.2 y) ∈
      Rp.currentCodeMapBank (shores (Lp.letterWord a))
        (Fin.append (shores (Lp.lineWord s)) (shores (Lp.letterWord a))) (currents (Lp.letterWord a))
        (Fin.append (currents (Lp.lineWord s)) (currents (Lp.letterWord a))) (Lp.letterChart a)
        (orderedProductChart (Lp.lineChart s) (Lp.letterChart a))) :
    Lp.mergedReaderMat MF j s a ρa ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord) (shores (Lp.wordW [a])))
      (Fin.append (shores Lp.frameWord) (shores (Lp.wordW [a])))
      (Fin.append (currents Lp.frameWord) (currents (Lp.wordW [a])))
      (Fin.append (currents Lp.frameWord) (currents (Lp.wordW [a])))
      (orderedProductChart Lp.frameChart (Lp.wordCh [a])) (orderedProductChart Lp.frameChart (Lp.wordCh [a])) :=
  Rp.currentCodeMapBank_coactionReader Lp.frame_iso (Lp.lineIso s) (Lp.wordCh_iso [a]) Lp.frame_wire
    (Lp.wordCh_wire [a]) merge (Lp.wordChCoact a s _ hδ)

end LinePlacement

/-! ## The realized pieces at a placement of the member frame of a merged frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  {MF : MergedFrame D.sorts slots D.rdim} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp)) {slotOf : Fin D.slotWidth → MF.Q}
  {ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ} {rC : Fin D.rdim → ℂ}

/-- **The passage of the reference through a word is realized** by a passage of the full frame through the word
that is a member commuting with the regular projection and compresses to the passage of the datum. -/
theorem mergedRealized_passage (laws : D.Laws) (w : List (Fin D.letters))
    (FP : Matrix (WordIdx D.letterDim w × MF.T) (MF.T × WordIdx D.letterDim w) ℂ)
    (reg : FP * ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) =
      ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)) * FP)
    (hpass : ∀ y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
        (((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ MF.ιᴴ) * FP *
          (MF.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))) (y'', r) (r', y))
    (passF : FP ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord) (shores (Lp.wordW w))) (Fin.append (shores (Lp.wordW w)) (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord) (currents (Lp.wordW w)))
      (Fin.append (currents (Lp.wordW w)) (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.wordCh w)) (orderedProductChart (Lp.wordCh w) Lp.frameChart)) :
    Lp.Realized MF.ι (.prod .ref (.word w)) (.prod (.word w) .ref)
      ((wordPassage (D.refPassage laws) w).c.map L.complexEmbedding) :=
  (Lp.realized_passage w passF MF.iso reg).congr Lp MF.ι (by
    ext ⟨y'', r⟩ ⟨r', y⟩
    rw [Matrix.map_apply, hpass])

/-- **The inverse passage of the reference through a word is realized**, by the adjoint of the passage of the full
frame, when the palette is closed under adjoints. -/
theorem mergedRealized_passageInv (laws : D.Laws) (adj : Rp.AdjointClosed) (w : List (Fin D.letters))
    (FP : Matrix (WordIdx D.letterDim w × MF.T) (MF.T × WordIdx D.letterDim w) ℂ)
    (reg : FP * ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) =
      ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)) * FP)
    (hpass : ∀ y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
        (((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ MF.ιᴴ) * FP *
          (MF.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))) (y'', r) (r', y))
    (passF : FP ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord) (shores (Lp.wordW w))) (Fin.append (shores (Lp.wordW w)) (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord) (currents (Lp.wordW w)))
      (Fin.append (currents (Lp.wordW w)) (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.wordCh w)) (orderedProductChart (Lp.wordCh w) Lp.frameChart)) :
    Lp.Realized MF.ι (.prod (.word w) .ref) (.prod .ref (.word w))
      ((wordPassage (D.refPassage laws) w).cinv.map L.complexEmbedding) := by
  refine ((Lp.mergedRealized_passage laws w FP reg hpass passF).adjoint Lp MF.iso adj).congr Lp MF.ι ?_
  rw [RecordDatum.wordPassage_cinv_eq_adj laws w]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RecordDatum.adj, Matrix.transpose_apply,
    laws.conj_embedding]
  rfl

/-- **The line reader of a letter at a slot of a sort is realized** by the literal reader at the place of the slot
(Lemma 13.19), when the place has the sort and the right merge into it and the coaction of the lines of
the sort on the letter are members. -/
theorem mergedRealized_lineRd (a : Fin D.letters) (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
    (s : D.sorts) (i : Fin (D.slots s)) (hs : MF.sortQ (slotOf (D.globalSlot ⟨s, i⟩)) = s)
    (merge : Lp.rightMergeOf (fun c => MF.frameRight c (slotOf (D.globalSlot ⟨s, i⟩))) s ∈
      Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s)))
        (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s)))
        (currents Lp.frameWord) (orderedProductChart Lp.frameChart (Lp.lineChart s)) Lp.frameChart)
    (hδ : (fun (cy : Lp.LineX s × Fin (D.letterDim a)) y => ρa (Lp.linePt cy.1) cy.2 y) ∈
      Rp.currentCodeMapBank (shores (Lp.letterWord a))
        (Fin.append (shores (Lp.lineWord s)) (shores (Lp.letterWord a))) (currents (Lp.letterWord a))
        (Fin.append (currents (Lp.lineWord s)) (currents (Lp.letterWord a))) (Lp.letterChart a)
        (orderedProductChart (Lp.lineChart s) (Lp.letterChart a))) :
    Lp.Realized MF.ι (.prod .ref (.word [a])) (.prod .ref (.word [a])) (mergedLineRd D MF slotOf a ρa s i) := by
  refine (Lp.realized_refWord MF.iso [a] _
    (Lp.mergedReaderMat_mem MF (slotOf (D.globalSlot ⟨s, i⟩)) s a ρa merge hδ)
    (Lp.mergedReaderMat_regular MF (slotOf (D.globalSlot ⟨s, i⟩)) s a ρa)).congr Lp MF.ι ?_
  rw [Lp.mergedReaderMat_compress]
  ext ⟨k', y'⟩ ⟨k, y⟩
  rw [mergedLineRd, Matrix.of_apply, Matrix.sum_apply,
    Lp.sum_lineX s _ fun c hc => by
      rw [MF.z_zero c _ (by rw [hs]; exact hc), Matrix.zero_apply, zero_mul]]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.kroneckerMap_apply, Matrix.of_apply]

/-- **The reader of a letter is realized** (Lemma 13.19): it is the product along its reader word of
the line readers at the slots of its legs, each realized by the literal reader at the place of the slot, when the
places have the sorts of their slots and the right merges into them and the coactions of the lines of the sorts of
the reader word on the letter are members. -/
theorem mergedRealized_reader (ties : MergedTies D MF slotOf ρ rC) (a : Fin D.letters) (i : Fin (D.readerCount a))
    (hs : ∀ (s : D.sorts) (j : Fin (D.slots s)), MF.sortQ (slotOf (D.globalSlot ⟨s, j⟩)) = s)
    (mergeR : ∀ (s : D.sorts) (j : MF.Q), MF.sortQ j = s →
      Lp.rightMergeOf (fun c => MF.frameRight c j) s ∈ Rp.currentCodeMapBank
        (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s))) (shores Lp.frameWord)
        (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s))) (currents Lp.frameWord)
        (orderedProductChart Lp.frameChart (Lp.lineChart s)) Lp.frameChart)
    (hδ : ∀ t : Fin (D.readerSys a).w.length,
      (fun (cy : Lp.LineX ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a (Lp.linePt cy.1) cy.2 y) ∈
      Rp.currentCodeMapBank (shores (Lp.letterWord a))
        (Fin.append (shores (Lp.lineWord ((D.readerSys a).w.get t))) (shores (Lp.letterWord a)))
        (currents (Lp.letterWord a))
        (Fin.append (currents (Lp.lineWord ((D.readerSys a).w.get t))) (currents (Lp.letterWord a)))
        (Lp.letterChart a) (orderedProductChart (Lp.lineChart ((D.readerSys a).w.get t)) (Lp.letterChart a))) :
    Lp.Realized MF.ι (.prod .ref (.word [a])) (.prod .ref (.word [a])) ((D.wordReader a i).map L.complexEmbedding) := by
  refine (realized_legProdS Lp MF.ι a (fun s j => mergedLineRd D MF slotOf a (ρ a) s j) (D.readerSys a).w
    ((D.readerSys a).legs i) fun t => Lp.mergedRealized_lineRd a (ρ a) _ _ (hs _ _) (mergeR _ _ (hs _ _))
      (hδ t)).congr Lp MF.ι ?_
  ext ⟨k', y'⟩ ⟨k, y⟩
  exact (ties.reader a i k' y' k y).symm

/-- **The merged-frame producer of the realized pieces of the record terms** (Section 13): at a placement of the
member frame of a merged frame, from the ties of the datum with the frame, the slot action, the sorts of the places
of the readers, passages of the full frame through the words commuting with the regular projection and compressing
to the passages of the datum, and the members: the frame product, the slot exchanges, the passages, the right merges
of the lines into the places of their sorts, the coactions of the readers and the coupons. -/
theorem mergedRootPieces (laws : D.Laws) (adj : Rp.AdjointClosed) (ties : MergedTies D MF slotOf ρ rC)
    (hact : MergedActionTie D MF slotOf)
    (hslotSort : ∀ (s : D.sorts) (i : Fin (D.slots s)), MF.sortQ (slotOf (D.globalSlot ⟨s, i⟩)) = s)
    (FP : ∀ w : List (Fin D.letters), Matrix (WordIdx D.letterDim w × MF.T) (MF.T × WordIdx D.letterDim w) ℂ)
    (reg : ∀ w, FP w * ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) =
      ((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)) * FP w)
    (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
        (((1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ⊗ₖ MF.ιᴴ) * FP w *
          (MF.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))) (y'', r) (r', y))
    (mulF : MF.frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (exchF : ∀ g : SlotPerm slots, MF.slotExch g ∈ Rp.currentCodeMapBank (shores Lp.frameWord)
      (shores Lp.frameWord) (currents Lp.frameWord) (currents Lp.frameWord) Lp.frameChart Lp.frameChart)
    (passF : ∀ w, FP w ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord) (shores (Lp.wordW w))) (Fin.append (shores (Lp.wordW w)) (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord) (currents (Lp.wordW w)))
      (Fin.append (currents (Lp.wordW w)) (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.wordCh w)) (orderedProductChart (Lp.wordCh w) Lp.frameChart))
    (mergeR : ∀ (s : D.sorts) (j : MF.Q), MF.sortQ j = s →
      Lp.rightMergeOf (fun c => MF.frameRight c j) s ∈ Rp.currentCodeMapBank
        (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s))) (shores Lp.frameWord)
        (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s))) (currents Lp.frameWord)
        (orderedProductChart Lp.frameChart (Lp.lineChart s)) Lp.frameChart)
    (hδ : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length),
      (fun (cy : Lp.LineX ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a (Lp.linePt cy.1) cy.2 y) ∈
      Rp.currentCodeMapBank (shores (Lp.letterWord a))
        (Fin.append (shores (Lp.lineWord ((D.readerSys a).w.get t))) (shores (Lp.letterWord a)))
        (currents (Lp.letterWord a))
        (Fin.append (currents (Lp.lineWord ((D.readerSys a).w.get t))) (currents (Lp.letterWord a)))
        (Lp.letterChart a) (orderedProductChart (Lp.lineChart ((D.readerSys a).w.get t)) (Lp.letterChart a)))
    (hcoupon : ∀ k : Fin D.signature.coupons, Lp.ShapeMem (.word (D.signature.input k))
      (.word (D.signature.output k)) ((D.signatureMat k).map L.complexEmbedding)) :
    Lp.RootPieces MF.ι laws where
  mul := (Lp.realized_mul MF.iso mulF MF.regular_left MF.regular_right).congr Lp MF.ι ties.mulMat_map.symm
  twist g := by
    obtain ⟨g', -, hα⟩ := hact g
    refine ⟨MF.Fr.α g', (Lp.realized_exchange MF.iso (MF.slotExch g') (exchF g') (MF.exch_regular g')).congr Lp
      MF.ι (MF.α_eq g').symm, ?_⟩
    rw [ties.mulMat_map, ← MF.mul_eq]
    exact ties.resUnit_map laws g g' hα
  pass w := Lp.mergedRealized_passage laws w (FP w) (reg w) (hpass w) (passF w)
  passInv w := Lp.mergedRealized_passageInv laws adj w (FP w) (reg w) (hpass w) (passF w)
  reader a i := Lp.mergedRealized_reader ties a i hslotSort mergeR (hδ a)
  coupon k := hcoupon k

/-- **The left multiplication by the root is realized** (Lemmas 13.28 and 15.17), the root being the compression of a
frame state that is a member up to a nonzero factor. -/
theorem mergedRealized_leftMul
    (mulF : MF.frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (w₀ : MF.T → ℂ) {c : ℂ} (hc : c ≠ 0)
    (state : c • (Matrix.of fun t (_ : Unit) => w₀ t : Matrix MF.T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart) :
    Lp.Realized MF.ι .ref .ref (lineCompLeftMul (MF.ιᴴ * MF.frameMul * (MF.ι ⊗ₖ MF.ι)) (MF.ιᴴ *ᵥ w₀)) :=
  Lp.realized_leftMul_scaled MF.iso mulF MF.regular_left MF.regular_right w₀ hc state

/-- **The values at the unit of the squares of record terms with root insertions are actual** at a placement of the
member frame of a merged frame (Section 15): read in `ℂ`, the value at the unit of `W^* W`, for every composite
`W` of record terms and root insertions from the unit, is zero or the compression of a frame state on the reference
with the empty block that is a member, from the realized pieces, the realized left multiplication by the root and the
frame unit as a member. -/
theorem mergedRootTerm_frameAct (laws : D.Laws) (adj : Rp.AdjointClosed) (h : Lp.RootPieces MF.ι laws)
    (ties : MergedTies D MF slotOf ρ rC)
    (hL : Lp.Realized MF.ι .ref .ref (lineCompLeftMul (MF.ιᴴ * MF.frameMul * (MF.ι ⊗ₖ MF.ι)) rC))
    (unitF : vecCol MF.frameUnit ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord)
      (currents (.empty : Word (Letter Rp))) (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    {w : List (Fin D.letters)} (W : Matrix (D.Reg × WordIdx D.letterDim w) (D.Reg × WordIdx D.letterDim []) L.K)
    (hW : D.RootTermR laws W) :
    (fun i => L.complexEmbedding (D.gramValue W i)) = 0 ∨
      lineFrameAct Lp.placement MF.ι (fun i => L.complexEmbedding (D.gramValue W i)) :=
  h.rootTerm_frameAct MF.iso adj (hL.congr Lp MF.ι ties.leftMul_root_map.symm) MF.frameUnit ties.unit unitF W hW

end LinePlacement

/-! ## At a placement of the member frame, in the forms of the members of the closure -/

/-- A member beside a word stays a member when the word and its chart are replaced by equal ones. -/
theorem bank_congr_besideWord {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {X : Word (Letter Rp)}
    {I J : Type} [Fintype I] [Fintype J] {w₁ w₂ : Word (Letter Rp)} (hw : w₁ = w₂)
    {χ : Matrix (Fin (len X) → Fin qP ⊕ Fin qP) I ℂ} {A₁ : Matrix (Fin (len w₁) → Fin qP ⊕ Fin qP) J ℂ}
    {A₂ : Matrix (Fin (len w₂) → Fin qP ⊕ Fin qP) J ℂ} (hA : HEq A₁ A₂) {M : Matrix (J × I) (I × J) ℂ}
    (h : M ∈ Rp.currentCodeMapBank (Fin.append (shores X) (shores w₁)) (Fin.append (shores w₁) (shores X))
      (Fin.append (currents X) (currents w₁)) (Fin.append (currents w₁) (currents X))
      (orderedProductChart χ A₁) (orderedProductChart A₁ χ)) :
    M ∈ Rp.currentCodeMapBank (Fin.append (shores X) (shores w₂)) (Fin.append (shores w₂) (shores X))
      (Fin.append (currents X) (currents w₂)) (Fin.append (currents w₂) (currents X))
      (orderedProductChart χ A₂) (orderedProductChart A₂ χ) := by
  subst hw
  cases hA
  exact h

section Placement

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws) {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp)) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMFz" => mergedMemberFrame D MF slotOf typed hslot Lp.ZeroMem

include typed in
/-- The place of a slot has the sort of the slot. -/
theorem mergedReader_sort (s : D.sorts) (i : Fin (D.slots s)) :
    MF.sortQ (slotOf (D.globalSlot ⟨s, i⟩)) = s := by
  refine typed _ _ ?_
  have h := RecordDatum.mem_slotLegs_slotAt D (D.globalSlot ⟨s, i⟩)
  rwa [RecordDatum.slotAt_globalSlot'] at h

/-- **A coupon of the bank member frame, zero or a member, is a member between the word shapes** (Section 13):
the compression of a matrix by the openings of the words reads its entries. -/
theorem shapeMem_word_of_zeroMem {u v : List (Fin D.letters)}
    (Tm : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) ℂ)
    (h : Lp.ZeroMem ((MMFz).toPhysical.physWord (.word u) ()) ((MMFz).toPhysical.physWord (.word v) ())
      (((MMFz).toPhysical.opening (.word v) ())ᴴ *
        (MMFz).toPhysical.withSpectators (s := .word u) (t := .word v)
          (P := 0) (σ := Attach.sorts (MMFz).toPhysical (s := .word u) ())
          (σ' := Attach.sorts (MMFz).toPhysical (s := .word v) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm)) (fun _ => Tm) *
        (MMFz).toPhysical.opening (.word u) ())) :
    Lp.ShapeMem (.word u) (.word v) Tm := by
  rcases h with h0 | hb
  · left
    ext y x
    have e := congrFun (congrFun h0 (((MMFz).wordIdxEquiv v).symm y)) (((MMFz).wordIdxEquiv u).symm x)
    have e2 := MemberFrame.compression_word_apply (MMFz) u v Tm (((MMFz).wordIdxEquiv v).symm y)
      (((MMFz).wordIdxEquiv u).symm x)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e2
    exact e2.symm.trans (e.trans rfl)
  · exact Lp.shapeMem_word_of_bankMem MF slotOf typed hslot Lp.ZeroMem Tm hb

include laws typed in
/-- **The realized pieces at a placement of the member frame of a merged frame** (Section 13), with passages of the
merged frame through the words tied to the passages of the datum and the passages of the full frame through the words
of letters and the coupons as in `mergedStateMembers_of_placement`. -/
theorem mergedRootPieces_of_placement (adj : Rp.AdjointClosed) {rC : Fin D.rdim → ℂ}
    (ties : MergedTies D MF slotOf ρ rC) (hact : MergedActionTie D MF slotOf)
    (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) = (Wp w).pass (y'', r) (r', y))
    (mulF : MF.frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (exchF : ∀ g : SlotPerm slots, MF.slotExch g ∈ Rp.currentCodeMapBank (shores Lp.frameWord)
      (shores Lp.frameWord) (currents Lp.frameWord) (currents Lp.frameWord) Lp.frameChart Lp.frameChart)
    (passF : ∀ w, (Wp w).framePass ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord)
        (shores (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord)
        (currents (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem w) Lp.frameChart))
    (mergeR : ∀ (s : D.sorts) (j : MF.Q), MF.sortQ j = s →
      Lp.rightMergeOf (fun c => MF.frameRight c j) s ∈ Rp.currentCodeMapBank
        (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s))) (shores Lp.frameWord)
        (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s))) (currents Lp.frameWord)
        (orderedProductChart Lp.frameChart (Lp.lineChart s)) Lp.frameChart)
    (hδ : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length),
      (fun (cy : Lp.LineX ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a (Lp.linePt cy.1) cy.2 y) ∈
      Rp.currentCodeMapBank (shores (Lp.letterWord a))
        (Fin.append (shores (Lp.lineWord ((D.readerSys a).w.get t))) (shores (Lp.letterWord a)))
        (currents (Lp.letterWord a))
        (Fin.append (currents (Lp.lineWord ((D.readerSys a).w.get t))) (currents (Lp.letterWord a)))
        (Lp.letterChart a) (orderedProductChart (Lp.lineChart ((D.readerSys a).w.get t)) (Lp.letterChart a)))
    (hcoupon : ∀ k : Fin D.signature.coupons,
      Lp.ZeroMem ((MMFz).toPhysical.physWord (.word (D.signature.input k)) ())
        ((MMFz).toPhysical.physWord (.word (D.signature.output k)) ())
        (((MMFz).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
          (MMFz).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
            (P := 0) (σ := Attach.sorts (MMFz).toPhysical (s := .word (D.signature.input k)) ())
            (σ' := Attach.sorts (MMFz).toPhysical (s := .word (D.signature.output k)) ())
            (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
            (fun _ => (D.signatureMat k).map L.complexEmbedding) *
          (MMFz).toPhysical.opening (.word (D.signature.input k)) ())) :
    Lp.RootPieces MF.ι laws :=
  Lp.mergedRootPieces laws adj ties hact (mergedReader_sort D MF slotOf typed) (fun w => (Wp w).framePass)
    (fun w => (Wp w).pass_regular)
    (fun w y'' r r' y => (hpass w y'' r r' y).trans (by rw [(Wp w).pass_eq]))
    mulF exchF
    (fun w => bank_congr_besideWord (Lp.realize_lettersWord MF slotOf typed hslot Lp.ZeroMem w)
      (Lp.lettersWordChart_heq MF slotOf typed hslot Lp.ZeroMem w) (passF w))
    mergeR hδ
    (fun k => shapeMem_word_of_zeroMem D MF Lp slotOf typed hslot _ (hcoupon k))

end Placement

/-! ## At the placement of a code family and the merged frame of its slot resolution -/

section Copy

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim) (laws : D.Laws)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (hunit : ∀ r, L.complexEmbedding (D.unit r) = (R.ιᴴ *ᵥ F.frameUnit sort) r)
  (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂))
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))
  (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
    L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
      F.compPass (wordCarrier D F P w) sort R.ι (y'', r) (r', y))
  (ρ : ∀ a : Fin D.letters, F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hreader : ∀ (a : Fin D.letters) (i : Fin (D.readerCount a)) (k' : D.Reg) (y' : WordIdx D.letterDim [a])
    (k : D.Reg) (y : WordIdx D.letterDim [a]), L.complexEmbedding (D.wordReader a i (k', y') (k, y)) =
      legProdS (M := Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
        (fun s j => mergedLineRd D (R.toMergedFrame full) slotOf a (ρ a) s j) (D.readerSys a).w
        ((D.readerSys a).legs i) (k', y') (k, y))
  (hslotSort : ∀ (s : D.sorts) (i : Fin (D.slots s)), sort (slotOf (D.globalSlot ⟨s, i⟩)) = s)
  (hact : SlotActionTie D F R slotOf)
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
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
  (adj : Rp.AdjointClosed)
  (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
    (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
    (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
  (hδ : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length),
    (fun (cy : F.X ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a ⟨(D.readerSys a).w.get t, cy.1⟩ cy.2 y) ∈
    Rp.currentCodeMapBank (shores (S.letterWord a))
      (Fin.append (shores (S.codeWord ((D.readerSys a).w.get t))) (shores (S.letterWord a)))
      (currents (S.letterWord a))
      (Fin.append (currents (S.codeWord ((D.readerSys a).w.get t))) (currents (S.letterWord a))) (S.letterChart a)
      (orderedProductChart (S.codeChart ((D.readerSys a).w.get t)) (S.letterChart a)))
  (hcoupon : ∀ k : Fin D.signature.coupons, S.ShapeMem sort (.word (D.signature.input k))
    (.word (D.signature.output k)) ((D.signatureMat k).map L.complexEmbedding))

namespace SlotPlacementData

/-- The right merge of the points of a sort into a slot of that sort in the merged frame of a slot resolution is the
literal slot merge `m (I ⊗ γ_j)`. -/
theorem rightMergeOf_toMergedFrame (j : Fin (n + 2)) :
    (S.toLine sort).rightMergeOf (fun c => (R.toMergedFrame full).frameRight c j) ((R.toMergedFrame full).sortQ j) =
      F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ slotEmbedding (C := fun i => F.X (sort i)) j) := by
  rw [← F.slotColumn_self sort j]
  refine Matrix.ext fun (t' : F.Tup sort) (tx : F.Tup sort × F.X (sort j)) => ?_
  obtain ⟨t, x⟩ := tx
  show (F.frameMul sort * insertRightUnit (frameStateCol (F.pointSlotState sort ⟨sort j, x⟩ j))) t' t =
    (F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ F.slotColumn sort j (sort j))) t' (t, x)
  rw [mul_insertRightUnit_apply]
  symm
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    rfl
  · intro b _ hb
    refine Finset.sum_eq_zero fun u _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb]
  · simp

include hunit hmul hpass hreader hslotSort hact mul cross unitC adj hP hδ hcoupon in
/-- **The realized pieces of the record terms at the placement of a code family**, as an instance of the merged-frame
producer at the merged frame of the slot resolution: the frame product, the slot exchanges, the passages of the frame
through the carriers of the words and the literal slot merges are members by the code inputs. -/
theorem mergedRootPieces : (S.toLine sort).RootPieces R.ι laws :=
  (S.toLine sort).mergedRootPieces (MF := R.toMergedFrame full) (rC := fun i => L.complexEmbedding (D.root i)) laws
    adj { unit := hunit, mul := hmul, reader := hreader, root := fun _ => rfl }
    ((slotActionTie_iff D F R slotOf full).1 hact) hslotSort
    (fun w => F.framePassage (wordCarrier D F P w) sort) (fun w => R.comm (wordCarrier D F P w))
    (fun w y'' r r' y => (hpass w y'' r r' y).trans rfl)
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    (fun g => palette_slotExchange F S.codeWord S.codeChart S.codeIso S.codeWire cross sort g)
    (fun w => S.framePassage_bank sort P hP w)
    (fun s j hj => by
      subst hj
      have h := currentCodeMapBank_slotMerge F S.codeWord S.codeChart S.codeIso S.codeWire unitC mul cross sort j
      rw [← S.rightMergeOf_toMergedFrame sort R full j] at h
      exact h)
    hδ hcoupon

variable (w₀ : F.Tup sort → ℂ) (hL : S.Realized sort R .ref .ref (compLeftMul sort R (R.ιᴴ *ᵥ w₀)))
  (hroot : ∀ i, L.complexEmbedding (D.root i) = (R.ιᴴ *ᵥ w₀) i)

end SlotPlacementData

end Copy

end SymPlGH.Evaluation.Odd.Record
