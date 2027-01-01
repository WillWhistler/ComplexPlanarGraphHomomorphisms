module

public import SymPlGH.Evaluation.Frames.CarrierCoupons
public import SymPlGH.Even.Direct.CarrierReaderSquare

/-!
# The reader of a letter carrier by the class code

Lemmas 13.12, 13.19 and 14.24: on a
letter carrier `Y` whose coordinates are the classes of the code `s` (through an equivalence
`e : X_s ≃ Y`), the diagonal reader `θ(e_j) = E_{e j}` is a reader of the carrier by `s` once the cable of
every code passage restricts to the family's crossing.

* `diagonalReaderOf e`: the diagonal embedding `θ(e_j) = E_{e j}`; its operators are Hermitian, orthogonal
  and sum to `1`, `θ* θ = 1` and `θ 1 = I`.
* `matched_block_reader_comm`: the blocks of a matched class passage commute with the reader,
  `τ_{m j} E_{e j} = E_{e m} τ_{m j}`, both sides `[m = j] E_{e j}` (the diagonal passage, Lemma 13.23).
* `CodeFamily.Reader.ofCableRestriction`: a carrier whose cables satisfy
  `c_t (I ⊗ θ) = (θ ⊗ I) C_{ts}` for every code `t` carries the reader `ρ_x = θ(x)` by `s`
  (`passage_action_square`).
* `CodeFamily.cross_point_of_column`, `CodeFamily.cross_self_diagonal`: the anchors on the family side, a
  point column of `C_{st}` read backwards through `C_{ts} = C_{st}*`, and the copied diagonal fixed by
  `C_{ss}`.
* `FramedProductData.cable_restricts_to_reader`: the cable of a paid letter passage restricts to the
 reader (Lemma 13.12).
* `FramedProductData.readerRestriction_matchedDiagonalOf`: for a class passage with matched blocks the
 restriction to the diagonal reader fixes the copied diagonal (Lemma 14.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The diagonal embedding `θ(e_j) = E_{e j}` of a class code into the matrix host of a letter whose
coordinates are the classes through `e`. -/
def diagonalReaderOf (e : Z ≃ Y) : Matrix (Y × Y) Z ℂ :=
  Matrix.of fun p j => if p.1 = e j ∧ p.2 = e j then 1 else 0

/-- The embedded operator of the diagonal reader at `j` is the matrix unit at `(e j, e j)`. -/
theorem embeddedOperator_diagonalReaderOf (e : Z ≃ Y) (j : Z) (x y : Y) :
    embeddedOperator (diagonalReaderOf e) j x y = if x = e j ∧ y = e j then 1 else 0 := rfl

/-- The embedded operators of the diagonal reader are Hermitian. -/
theorem diagonalReaderOf_hermitian (e : Z ≃ Y) (j : Z) :
    (embeddedOperator (diagonalReaderOf e) j).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embeddedOperator_diagonalReaderOf]
  by_cases hx : x = e j <;> by_cases hy : y = e j <;> simp [hx, hy]

/-- The embedded operators of the diagonal reader are orthogonal idempotents. -/
theorem diagonalReaderOf_orth (e : Z ≃ Y) (j j' : Z) :
    embeddedOperator (diagonalReaderOf e) j * embeddedOperator (diagonalReaderOf e) j' =
      if j = j' then embeddedOperator (diagonalReaderOf e) j else 0 := by
  ext x y
  simp only [Matrix.mul_apply, embeddedOperator_diagonalReaderOf]
  by_cases h : j = j'
  · subst h
    simp only [ite_true]
    rw [Finset.sum_eq_single (e j) (fun b _ hb => by simp [hb]) (by simp)]
    by_cases hx : x = e j <;> by_cases hy : y = e j <;> simp [hx, hy, embeddedOperator_diagonalReaderOf]
  · have ne : e j ≠ e j' := fun h' => h (e.injective h')
    simp only [h, ite_false, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = e j
    · subst hb
      simp [ne]
    · simp [hb]

/-- The embedded operators of the diagonal reader sum to the identity. -/
theorem diagonalReaderOf_sum (e : Z ≃ Y) : ∑ j, embeddedOperator (diagonalReaderOf e) j = 1 := by
  ext x y
  simp only [Matrix.sum_apply, embeddedOperator_diagonalReaderOf, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm x) (fun b _ hb => by
    have : x ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [this]) (by simp)]
  simp only [Equiv.apply_symm_apply, true_and]
  by_cases h : x = y
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The diagonal reader is an isometry. -/
theorem diagonalReaderOf_isometry (e : Z ≃ Y) : (diagonalReaderOf e)ᴴ * diagonalReaderOf e = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagonalReaderOf, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases h : i = i'
  · subst h
    simp [ite_and]
  · have ne : e i ≠ e i' := fun h' => h (e.injective h')
    simp only [h, ite_false]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h2.1) ne
    all_goals simp

/-- The diagonal reader sends the all-ones vector to the entries of the identity matrix. -/
theorem diagonalReaderOf_unit (e : Z ≃ Y) :
    diagonalReaderOf e *ᵥ (fun _ => 1) = entries (1 : Matrix Y Y ℂ) := by
  funext ⟨x, y⟩
  simp only [Matrix.mulVec, dotProduct, diagonalReaderOf, Matrix.of_apply, mul_one, entries,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm x) (fun b _ hb => by
    have : x ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [this]) (by simp)]
  simp only [Equiv.apply_symm_apply, true_and]
  by_cases h : x = y
  · subst h
    simp
  · simp [h, Ne.symm h]

section Matched

variable (e : Z ≃ Y) {τ : Matrix (Y × Z) (Z × Y) ℂ}

/-- The column `e j` of the blocks of a matched class passage, `τ(e_j ⊗ v_{e j}) = v_{e j} ⊗ e_j`. -/
theorem matched_column (matched : ∀ j, τ *ᵥ (Pi.single (j, e j) 1 : Z × Y → ℂ) = Pi.single (e j, j) 1)
    (j m : Z) (x : Y) : passageBlock τ m j x (e j) = if x = e j ∧ m = j then 1 else 0 := by
  have h := congrFun (matched j) (x, m)
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type] at h
  simp only [passageBlock]
  rw [← h]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single (e j) (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The row `e j` of the blocks of a matched class passage with block projections. -/
theorem matched_row (blocks : CheckerboardBlockProjections τ)
    (matched : ∀ j, τ *ᵥ (Pi.single (j, e j) 1 : Z × Y → ℂ) = Pi.single (e j, j) 1)
    (j k : Z) (x : Y) : passageBlock τ j k (e j) x = if k = j ∧ x = e j then 1 else 0 := by
  have rowEntry : passageBlock τ j k x (e j) = if k = j ∧ x = e j then 1 else 0 := by
    by_cases hk : k = j
    · subst hk
      rw [matched_column e matched]
      by_cases hx : x = e k <;> simp [hx]
    · have orth := congrArg (fun M : Matrix Y Y ℂ => M x (e j)) (blocks.rowProduct j k j)
      simp only [ite_eq_right hk, Matrix.zero_apply, Matrix.mul_apply, matched_column e matched] at orth
      simp only [hk, false_and, ite_false]
      rw [Finset.sum_eq_single (e j) (fun b _ hb => by simp [hb]) (by simp)] at orth
      simpa using orth
  have herm := congrArg (fun M : Matrix Y Y ℂ => M (e j) x) (blocks.hermitian j k).eq
  simp only [Matrix.conjTranspose_apply] at herm
  rw [← herm, rowEntry]
  split_ifs <;> simp

end Matched

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The reader of a carrier from cable restrictions** (Section 13): an embedding
`θ` of the code `s` into the matrix host of the carrier, whose operators are Hermitian, orthogonal and
sum to `1`, and to which the cable of every code passage restricts as the family's crossing,
`c_t (I ⊗ θ) = (θ ⊗ I) C_{ts}`, is a reader of the carrier by `s`. -/
def Reader.ofCableRestriction (P : F.Carrier Y) (s : σ) (θ : Matrix (Y × Y) (F.X s) ℂ)
    (herm : ∀ x, (embeddedOperator θ x).IsHermitian)
    (orth : ∀ x x', embeddedOperator θ x * embeddedOperator θ x' =
      if x = x' then embeddedOperator θ x else 0)
    (sum : ∑ x, embeddedOperator θ x = 1)
    (restrict : ∀ t, mixedProbePassage (P.pass t) (P.pass t) * ((1 : Matrix (F.X t) (F.X t) ℂ) ⊗ₖ θ) =
      (θ ⊗ₖ (1 : Matrix (F.X t) (F.X t) ℂ)) * F.cross t s) :
    F.Reader P s where
  proj := embeddedOperator θ
  herm := herm
  orth := orth
  sum := sum
  natural t a c x := by
    rw [passage_action_square (P.magic t) θ (F.cross t s) (restrict t) a c x, Finset.sum_comm]
    rfl

/-- **The diagonal reader of a carrier** (Section 13): with coordinates the classes of `s` through
`e`, the diagonal reader is a reader by `s` once every cable restricts to it as the family's crossing. -/
def Reader.diagonal (P : F.Carrier Y) (s : σ) (e : F.X s ≃ Y)
    (restrict : ∀ t, mixedProbePassage (P.pass t) (P.pass t) *
      ((1 : Matrix (F.X t) (F.X t) ℂ) ⊗ₖ diagonalReaderOf e) =
      (diagonalReaderOf e ⊗ₖ (1 : Matrix (F.X t) (F.X t) ℂ)) * F.cross t s) :
    F.Reader P s :=
  Reader.ofCableRestriction P s (diagonalReaderOf e) (diagonalReaderOf_hermitian e) (diagonalReaderOf_orth e)
    (diagonalReaderOf_sum e) restrict

/-- **A point column read backwards** (Section 13): if the crossing of `s` through `t` sends
`e_a ⊗ e_root` to `e_root ⊗ e_a` for every `a`, the crossing of `t` through `s`, its adjoint, sends
`e_root ⊗ e_a` back to `e_a ⊗ e_root`. -/
theorem cross_point_of_column (F : CodeFamily σ) (s t : σ) (root : F.X t)
    (column : ∀ a, F.cross s t *ᵥ (Pi.single (a, root) 1 : F.X s × F.X t → ℂ) = Pi.single (root, a) 1)
    (a : F.X s) :
    F.cross t s *ᵥ (Pi.single (root, a) 1 : F.X t × F.X s → ℂ) = Pi.single (a, root) 1 := by
  rw [F.opposite s t, ← column a, Matrix.mulVec_mulVec, (F.unitary s t).1, Matrix.one_mulVec]

/-- **The copied diagonal is fixed by a self crossing** (`fixesCopy`). -/
theorem cross_self_diagonal (F : CodeFamily σ) (s : σ) (j : F.X s) :
    F.cross s s *ᵥ (Pi.single (j, j) 1 : F.X s × F.X s → ℂ) = Pi.single (j, j) 1 := by
  have copy : copyMatrix (F.X s) *ᵥ (Pi.single j 1 : F.X s → ℂ) = Pi.single (j, j) 1 := by
    funext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, copyMatrix, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
  rw [← copy, Matrix.mulVec_mulVec, F.fixesCopy]

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I U X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {t : Fin b → D.residuePalette.PortCurrent}

/-- **The cable restricts to the reader** (Section 13): for a paid code passage `f` through a letter
and a placed isometric reader `θ` of a code cut with `θ 1 = I`, the cable of `f` satisfies
`c (I ⊗ θ) = (θ ⊗ I) r` with `r` the restriction to the reader. -/
theorem cable_restricts_to_reader
    {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u 0 U}
    {L : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v t X}
    {Dc : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w 0 Y}
    {f : Matrix (X × U) (U × X) ℂ} {θ : Matrix (X × X) Y ℂ}
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (blocks : CheckerboardBlockProjections f)
    (θIn : Dc.PaidMap (L.tensor L.dual) θ) (θOut : (L.tensor L.dual).PaidMap Dc θᴴ)
    (θiso : θᴴ * θ = 1) (unitD : θ *ᵥ (fun _ => 1) = entries (1 : Matrix X X ℂ))
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    mixedProbePassage f f * ((1 : Matrix U U ℂ) ⊗ₖ θ) = (θ ⊗ₖ (1 : Matrix U U ℂ)) * readerRestriction f θ := by
  have identity : (θ * θᴴ) *ᵥ entries (1 : Matrix X X ℂ) = entries (1 : Matrix X X ℂ) := by
    rw [← unitD, Matrix.mulVec_mulVec, Matrix.mul_assoc, θiso, Matrix.mul_one]
  exact restriction_of_commuting _ θ θiso
    (D.letterReader_cableCommutes control F blocks (θOut.series θIn) θiso identity finite)

omit [Nonempty U] [Nonempty X] in
/-- **The copied diagonal passes the restriction** (Section 13), classes read through `e`: for a class
passage with matched blocks, `τ(e_j ⊗ v_{e j}) = v_{e j} ⊗ e_j`, the restriction of its cable to the
diagonal reader fixes every `e_j ⊗ e_j`. -/
theorem readerRestriction_matchedDiagonalOf (e : Z ≃ Y) {τ : Matrix (Y × Z) (Z × Y) ℂ}
    (blocks : CheckerboardBlockProjections τ)
    (matched : ∀ j, τ *ᵥ (Pi.single (j, e j) 1 : Z × Y → ℂ) = Pi.single (e j, j) 1) (j : Z) :
    readerRestriction τ (diagonalReaderOf e) *ᵥ (Pi.single (j, j) 1 : Z × Z → ℂ) = Pi.single (j, j) 1 := by
  have column : ∀ m x, passageBlock τ m j x (e j) = if x = e j ∧ m = j then 1 else 0 :=
    matched_column e matched j
  have rowEntry' : ∀ k x, passageBlock τ j k (e j) x = if k = j ∧ x = e j then 1 else 0 :=
    matched_row e blocks matched j
  have diag : diagonalReaderOf e *ᵥ (Pi.single j 1 : Z → ℂ) = Pi.single (e j, e j) 1 := by
    funext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, diagonalReaderOf, Matrix.of_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
  have cable : mixedProbePassage τ τ *ᵥ tensorVec (Pi.single j 1) (diagonalReaderOf e *ᵥ Pi.single j 1) =
      tensorVec (diagonalReaderOf e *ᵥ Pi.single j 1) (Pi.single j 1) := by
    rw [diag]
    funext ⟨⟨x, y⟩, k⟩
    simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, mixedProbePassage_apply,
      Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single (e j) (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single (e j) (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, and_self]
    rw [Finset.sum_eq_single j]
    · rw [column, rowEntry']
      by_cases hx : x = e j <;> by_cases hy : y = e j <;> by_cases hk : k = j <;> simp [hx, hy, hk]
    · intro m _ hm
      rw [column]
      simp [hm]
    · simp
  have single : (Pi.single (j, j) 1 : Z × Z → ℂ) = tensorVec (Pi.single j 1) (Pi.single j 1) := by
    funext ⟨p, q⟩
    by_cases hp : p = j <;> by_cases hq : q = j <;> simp [tensorVec, hp, hq]
  rw [single, readerRestriction, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_tensorVec,
    Matrix.one_mulVec, cable, kron_mulVec_tensorVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    diagonalReaderOf_isometry, Matrix.one_mulVec]

end SymPlGH.TwoSorted.FramedProductData
