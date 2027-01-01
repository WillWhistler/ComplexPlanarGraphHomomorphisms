module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Fine.PlacedColumns
public import SymPlGH.Evaluation.Odd.Structure.OuterStepMerges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The step merge at the pair of the cell carries the reading at the cell to the transport (Lemmas 15.17 and 13.19)

Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`, each
with its passage, the `c`-summand being the whole transported lift; in its proof, the base change: the realisation
of a lift at a pair of slots), Lemma 13.19 (opened points: the merges `β_i = m (I ⊗ γ_i)`).

* `Fine.PairOpened.apply_pinDiag`: a matrix opened by the slots before the last two with a matrix of the last two that
  is diagonal in their points is diagonal in the tuples;
* `Fine.frameRight_placeLast_apply`, `Fine.frameRight_placeLast_mul`: when the last two slots cross literally, the
  right multiplication by a placed state is diagonal with the value of the state, and these multiply pointwise;
* `Fine.pinDiag_mul_frameRight`, `Fine.cmp_mul_placedRight`: **a pin-diagonal opened matrix, after the (compressed)
  right multiplication by a state at one pin, is that right multiplication beside the block of the pin**;
* `merge_read_algebra` (matrix algebra): a merge whose columns at each pin carry the pin block;
* `compSlotCols_col_eq`, `stepOne_adjoint_apply`, `compRight_placeLast_mul`: the adjoint of the step merge, read at a
  pair of points, is the compressed right multiplication by the images of the two points;
* `stepOne_lastPair_read`: **at a position pair on the last two slots,
  `(stepOne_xᴴ ⊗ 1) (1 ⊗ f) = cmp M (stepOne_xᴴ ⊗ 1)`** for an opened `M` with a pin-diagonal `f`;
* `RNatCell.stepOne_cellPair_read`: **at the cell, for every actual map `g`,
  `(stepOne_c₀ᴴ ⊗ 1) (1 ⊗ CRY g) = CTY g (stepOne_c₀ᴴ ⊗ 1)`**: the reading at the cell beside the old frame, merged by
  the pair of the cell, is the transport (`exists_cellTransport_whole`, `cellLastRead_offDiag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **A matrix opened by the slots before the last two whose matrix of the last two slots is diagonal in their points
is diagonal in the tuples**, with the block of the points of the last two slots. -/
theorem PairOpened.apply_pinDiag {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (hpo : PairOpened sort M f)
    (hd : ∀ t t' y y', t ≠ t' → f (t, y) (t', y') = 0) (x : F.Tup sort) (y : Yb) (x' : F.Tup sort) (y' : Ya) :
    M (x, y) (x', y') = if x = x' then f (cellTup F sort x, y) (cellTup F sort x, y') else 0 := by
  rw [PairOpened.apply F hpo]
  by_cases hx : x = x'
  · subst hx
    simp
  · simp only [hx, ite_false]
    split_ifs with hb
    · exact hd _ _ _ _ fun hl => hx (tup_eq_of_cellTup F hb hl)
    · rfl

variable (hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)

include hlit in
/-- **The right multiplication of the frame by a placed state is diagonal**, with the value of the state at the
points of the last two slots, when the two last slots cross literally. -/
theorem frameRight_placeLast_apply (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ) (x x' : F.Tup sort) :
    frobeniusRightAction (F.frameMul sort) (placeLast sort w) x x' =
      if x = x' then w (cellTup F sort x) () else 0 := by
  have h := PairOpened.apply F (pairOpened_frameRight sort w) x () x' ()
  simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one] at h
  rw [h, frobeniusRightAction_apply]
  simp only [Record.frameMul_two_literal (lastTwo sort) hlit]
  by_cases hx : x = x'
  · subst hx
    simp
  · simp only [hx, ite_false]
    split_ifs with hb
    · have hl : cellTup F sort x' ≠ cellTup F sort x := fun hl => hx (tup_eq_of_cellTup F hb hl.symm)
      simp [hl]
    · rfl

include hlit in
/-- The right multiplications by placed states multiply as the pointwise product of the states. -/
theorem frameRight_placeLast_mul (w₁ w₂ : Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    frobeniusRightAction (F.frameMul sort) (placeLast sort w₂) *
        frobeniusRightAction (F.frameMul sort) (placeLast sort w₁) =
      frobeniusRightAction (F.frameMul sort) (placeLast sort (Matrix.of fun t u => w₂ t u * w₁ t u)) := by
  ext x x'
  rw [Matrix.mul_apply, frameRight_placeLast_apply hlit, Finset.sum_eq_single x']
  · rw [frameRight_placeLast_apply hlit, frameRight_placeLast_apply hlit]
    by_cases hx : x = x'
    · subst hx; simp
    · simp [hx]
  · intro b _ hb
    rw [frameRight_placeLast_apply hlit (w := w₁) b x']; simp [hb]
  · simp

include hlit in
/-- **A pin-diagonal opened matrix after the right multiplication by a state at one pin** is that right
multiplication beside the block of the pin. -/
theorem pinDiag_mul_frameRight {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (hpo : PairOpened sort M f)
    (hd : ∀ t t' y y', t ≠ t' → f (t, y) (t', y') = 0) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ)
    (p : F.Tup (lastTwo sort)) (hw : ∀ t, t ≠ p → w t () = 0) :
    M * (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ Matrix.of fun y y' => f (p, y) (p, y') := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single y']
    · simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.of_apply,
        PairOpened.apply_pinDiag hpo hd, frameRight_placeLast_apply hlit]
      by_cases hx : x = x'
      · subst hx
        by_cases hp : cellTup F sort x = p
        · rw [hp]; simp only [ite_true]; ring
        · simp [hw _ hp]
      · simp [hx]
    · intro b _ hb
      simp [Matrix.one_apply_ne hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [kroneckerMap_apply, frameRight_placeLast_apply hlit, hb]
  · simp

variable {k : ℕ} (R : F.SlotResolution sort k)

include hlit in
/-- **The compression of a pin-diagonal opened matrix, after the compressed right multiplication by a state at one
pin, is that right multiplication beside the block of the pin** (Lemma 15.17: the summand of a position pair is the
whole transported lift). -/
theorem cmp_mul_placedRight {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (hpo : PairOpened sort M f)
    (hd : ∀ t t' y y', t ≠ t' → f (t, y) (t', y') = 0) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ)
    (p : F.Tup (lastTwo sort)) (hw : ∀ t, t ≠ p → w t () = 0) :
    FrameBank.cmp (R := R) M *
        (frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ⊗ₖ
        Matrix.of fun y y' => f (p, y) (p, y') := by
  set Rw := frobeniusRightAction (F.frameMul sort) (placeLast sort w) with hRw
  have hc := compress_frameRight R (placeLast sort w)
  have hreg : FrameBank.Regular (R := R) (Rw ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    unfold FrameBank.Regular
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, frameRight_regular R (placeLast sort w)]
  have e1 : frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ⊗ₖ (1 : Matrix Ya Ya ℂ) =
      FrameBank.cmp (R := R) (Rw ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    rw [← hc]
    unfold FrameBank.cmp
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [e1, FrameBank.cmp_mul hreg, pinDiag_mul_frameRight hlit hpo hd w p hw, ← hc]
  unfold FrameBank.cmp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section MergeReadAlgebra

variable {T Pp Ya Yb : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Ya] [DecidableEq Ya]
  [Fintype Yb] [DecidableEq Yb]

/-- **A merge carrying each pin block** (matrix algebra): if the columns of `Sd` at the pin `p` are those of `S p`
and `G (S p ⊗ 1) = S p ⊗ f_p` for the blocks `f_p` of a pin-diagonal `f`, then `(Sd ⊗ 1) (1 ⊗ f) = G (Sd ⊗ 1)`. -/
theorem merge_read_algebra (Sd : Matrix T (T × Pp) ℂ) (S : Pp → Matrix T T ℂ) (hS : ∀ t a p, Sd t (a, p) = S p t a)
    (G : Matrix (T × Yb) (T × Ya) ℂ) (f : Matrix (Pp × Yb) (Pp × Ya) ℂ)
    (hd : ∀ p p' y y', p ≠ p' → f (p, y) (p', y') = 0)
    (hG : ∀ p, G * (S p ⊗ₖ (1 : Matrix Ya Ya ℂ)) = S p ⊗ₖ Matrix.of fun y y' => f (p, y) (p, y')) :
    (Sd ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ f).submatrix (Equiv.prodAssoc T Pp Yb) (Equiv.prodAssoc T Pp Ya) =
      G * (Sd ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
  ext ⟨t, y⟩ ⟨⟨a, p⟩, y'⟩
  have hR : (G * (Sd ⊗ₖ (1 : Matrix Ya Ya ℂ))) (t, y) ((a, p), y') =
      (G * (S p ⊗ₖ (1 : Matrix Ya Ya ℂ))) (t, y) (a, y') := by
    simp only [Matrix.mul_apply, kroneckerMap_apply, hS]
  rw [hR, hG p]
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Fintype.sum_prod_type, Matrix.of_apply, hS, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hd b p c y' hb]; simp
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    simp [hb]
  · simp

end MergeReadAlgebra

section StepRead

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- The compressed image of a point at a slot, as a compressed literal slot column. -/
theorem compSlotCols_col_eq (s : Bool) (j : Fin (O.n + 2)) (a : F.X s) :
    (compSlotCols O.res s j).submatrix id (fun _ : Unit => a) =
      O.res.ιᴴ * (F.slotColumn O.sort j s).submatrix id (fun _ : Unit => a) := by
  have e1 : (compSlotCols O.res s j).submatrix id (fun _ : Unit => a) = F.compSlotImage O.sort O.res ⟨s, a⟩ j := by
    ext t u
    exact compSlotCols_apply O.res s j t a
  rw [e1, CodeFamily.compSlotImage, ← CodeFamily.slotImageOn, CodeFamily.slotImageOn_eq_regular, ← O.res.range,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]

/-- **The adjoint of the step merge, read at a pair of points**: the right multiplication by the image of the point of
sort `true` after that of the point of sort `false`. -/
theorem stepOne_adjoint_apply (x : PositionPair F O) (t a : Fin O.k) (p : F.X false × F.X true) :
    (stepOne F O x)ᴴ t (a, p) =
      (frobeniusRightAction (F.compMulOf O.sort O.res.ι)
          ((compSlotCols O.res true (pairSlots F O x).2).submatrix id (fun _ : Unit => p.2)) *
        frobeniusRightAction (F.compMulOf O.sort O.res.ι)
          ((compSlotCols O.res false (pairSlots F O x).1).submatrix id (fun _ : Unit => p.1))) t a := by
  rw [stepOne_adjoint_eq_merges]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
    Fintype.sum_prod_type, Matrix.one_apply, frobeniusRightAction_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp)]
  simp only [ite_true]
  ring

end StepRead

section CellPairRead

variable (F : CodeFamily Bool) (O : OuterOpening F) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb]

/-- **The product of the compressed right multiplications by placed states** is the compressed right multiplication
by their pointwise product, when the two last slots cross literally. -/
theorem compRight_placeLast_mul
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo O.sort 1) (lastTwo O.sort 0)) e i = if e = i then 1 else 0)
    (w₁ w₂ : Matrix (F.Tup (lastTwo O.sort)) Unit ℂ) :
    frobeniusRightAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * placeLast O.sort w₂) *
        frobeniusRightAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * placeLast O.sort w₁) =
      frobeniusRightAction (F.compMulOf O.sort O.res.ι)
        (O.res.ιᴴ * placeLast O.sort (Matrix.of fun t u => w₂ t u * w₁ t u)) := by
  rw [← compress_frameRight O.res, ← compress_frameRight O.res, ← compress_frameRight O.res,
    ← frameRight_placeLast_mul hlit]
  have h := frameRight_regular O.res (placeLast O.sort w₂)
  calc O.res.ιᴴ * frobeniusRightAction (F.frameMul O.sort) (placeLast O.sort w₂) * O.res.ι *
        (O.res.ιᴴ * frobeniusRightAction (F.frameMul O.sort) (placeLast O.sort w₁) * O.res.ι)
      = O.res.ιᴴ * (frobeniusRightAction (F.frameMul O.sort) (placeLast O.sort w₂) * (O.res.ι * O.res.ιᴴ)) *
          frobeniusRightAction (F.frameMul O.sort) (placeLast O.sort w₁) * O.res.ι := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, ← Matrix.mul_assoc O.res.ιᴴ, ← Matrix.mul_assoc O.res.ιᴴ, O.res.iso, Matrix.one_mul]
        simp only [Matrix.mul_assoc]

/-- **The adjoint of the step merge at the pair of the last two slots carries the reading at those slots beside the old
frame to the transport** (Lemma 15.17: at the pair of the cell the transported lift is the whole lift; Lemma 13.19): for
a frame matrix `M` opened by the slots before the last two with a pin-diagonal matrix `f` of the last two slots,
`(stepOne_xᴴ ⊗ 1) (1 ⊗ f) = cmp M (stepOne_xᴴ ⊗ 1)`, the pins read through `e`. -/
theorem stepOne_lastPair_read (x : PositionPair F O)
    (hxl : F.slotAt O.sort false x.1 = Fin.castSucc (Fin.last O.n))
    (hxr : F.slotAt O.sort true x.2 = Fin.last (O.n + 1))
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo O.sort 1) (lastTwo O.sort 0)) e i = if e = i then 1 else 0)
    (e : F.Tup (lastTwo O.sort) ≃ F.X false × F.X true)
    (he0 : ∀ t, (⟨lastTwo O.sort 0, t 0⟩ : F.Pt) = ⟨false, (e t).1⟩)
    (he1 : ∀ t, (⟨lastTwo O.sort 1, t 1⟩ : F.Pt) = ⟨true, (e t).2⟩)
    {M : Matrix (F.Tup O.sort × Yb) (F.Tup O.sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo O.sort) × Yb) (F.Tup (lastTwo O.sort) × Ya) ℂ} (hpo : PairOpened O.sort M f)
    (hd : ∀ t t' y y', t ≠ t' → f (t, y) (t', y') = 0) :
    ((stepOne F O x)ᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ f.submatrix (Prod.map e.symm id) (Prod.map e.symm id)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      FrameBank.cmp (R := O.res) M * ((stepOne F O x)ᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
  set wp : F.X false × F.X true → Matrix (F.Tup (lastTwo O.sort)) Unit ℂ := fun p =>
    Matrix.of fun t u => (F.slotColumn (lastTwo O.sort) 1 true).submatrix id (fun _ : Unit => p.2) t u *
      (F.slotColumn (lastTwo O.sort) 0 false).submatrix id (fun _ : Unit => p.1) t u with hwp
  have hS : ∀ t a p, (stepOne F O x)ᴴ t (a, p) =
      frobeniusRightAction (F.compMulOf O.sort O.res.ι) (O.res.ιᴴ * placeLast O.sort (wp p)) t a := by
    intro t a p
    rw [stepOne_adjoint_apply]
    simp only [pairSlots, hxl, hxr]
    rw [compSlotCols_col_eq, compSlotCols_col_eq, slotColumn_castSucc_eq_placeLast, slotColumn_last_eq_placeLast,
      compRight_placeLast_mul F O hlit]
  have hd' : ∀ p p' (y : Yb) (y' : Ya), p ≠ p' →
      f.submatrix (Prod.map e.symm id) (Prod.map e.symm id) (p, y) (p', y') = 0 :=
    fun p p' y y' h => hd _ _ y y' (e.symm.injective.ne h)
  refine merge_read_algebra _ _ hS _ _ hd' fun p => ?_
  have hw : ∀ t, t ≠ e.symm p → wp p t () = 0 := by
    intro t ht
    simp only [hwp, Matrix.of_apply, Matrix.submatrix_apply, id, CodeFamily.slotColumn]
    by_cases h1 : (⟨lastTwo O.sort 1, t 1⟩ : F.Pt) = ⟨true, p.2⟩
    · by_cases h0 : (⟨lastTwo O.sort 0, t 0⟩ : F.Pt) = ⟨false, p.1⟩
      · exfalso
        apply ht
        rw [Equiv.eq_symm_apply]
        have a0 := (he0 t).symm.trans h0
        have a1 := (he1 t).symm.trans h1
        exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 a0).2) (eq_of_heq (Sigma.mk.inj_iff.1 a1).2)
      · simp [h0]
    · simp [h1]
  exact cmp_mul_placedRight hlit O.res hpo hd (wp p) (e.symm p) hw

end CellPairRead

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.CRY Notation.CTY Notation.YB Notation.CBaseY

/-- The pins of the cell read the points of the last two slots. -/
theorem pinEquiv_fst_sigma (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) :
    (⟨Fine.lastTwo Y.O.sort 0, t 0⟩ : S.outer.Pt) = ⟨false, ((pinEquiv Y) t).1⟩ :=
  Sigma.ext ((Fine.lastTwo_zero Y.O.sort).trans Y.cellLast.1) (cast_heq _ _).symm

/-- The pins of the cell read the points of the last two slots. -/
theorem pinEquiv_snd_sigma (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) :
    (⟨Fine.lastTwo Y.O.sort 1, t 1⟩ : S.outer.Pt) = ⟨true, ((pinEquiv Y) t).2⟩ :=
  Sigma.ext ((Fine.lastTwo_one Y.O.sort).trans Y.cellLast.2) (cast_heq _ _).symm

set_option maxHeartbeats 1100000 in
/-- **The adjoint of the step merge at the pair of the cell carries the reading at the cell beside the old frame to the
transport** (Lemma 15.17: at the pair of the cell the transported lift is the whole lift; Lemma 13.19): for an actual
map `g` over the alphabet of the cell, `(stepOne_c₀ᴴ ⊗ 1) (1 ⊗ CRY g) = CTY g (stepOne_c₀ᴴ ⊗ 1)`, the pins read as the
points of a pair. -/
theorem stepOne_cellPair_read {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          ((CRY) g).submatrix (Prod.map (pinEquiv Y).symm id) (Prod.map (pinEquiv Y).symm id)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      (CTY) g * ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) := by
  have hW := exists_cellTransport_whole Y hg
  obtain ⟨Mb, -, -, hpo, -, hCT⟩ := hW
  have hd := fun t t' y y' (h : t ≠ t') => cellLastRead_offDiag Y hg h y y'
  have h := stepOne_lastPair_read S.outer Y.O (cellPair₀ Y) Y.lastSlotL_spec Y.lastSlotR_spec
    (fun e i => outer_cross_block (cellLastTwo_ne Y) e i) (pinEquiv Y) (pinEquiv_fst_sigma Y)
    (pinEquiv_snd_sigma Y) hpo hd
  rw [hCT]
  exact h

end SymPlGH.Evaluation.Odd.Record.RNatCell
