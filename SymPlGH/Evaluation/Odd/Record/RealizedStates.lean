module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTerm
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules

@[expose] public section

attribute [local simp] Function.swap

/-!
# States realized by members, and the left multiplication by a state (Section 44)

Section 44 (a bimodule map `u : L_g → F(T)` is determined by `r = u(η)`, since `u(k) = kr`),
Lemma 13.19 (the regular projection is central for the frame product).

At a placement of the record:

* `SlotPlacementData.StateMem`: **a state realized by a member**: a vector of the regular coordinates of a shape that
  is the opening of a matrix from the empty word, zero or a member up to a nonzero factor; no range condition is asked
  of the member;
* `StateMem.of_realized`: a realized map takes realized states to realized states; `StateMem.kron`: the product of two
  realized states is realized; `stateMem_unit`: the unit of the reference beside the empty word is a realized state;
* `leftMulState`, `realized_leftMulState`: **the left multiplication of the reference on a realized state is
  realized**: its member is the frame product with the member state on the right, which commutes with the range
  projections because the regular projection is central for the frame product, whether or not the state is regular.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)

namespace SlotPlacementData

/-- **A state realized by a member**: a vector of the regular coordinates of a shape that is the opening of a matrix
from the empty word, zero or a member up to a nonzero factor. -/
def StateMem (t : Shape D.letters) (v : Matrix (RIdx t) (WordIdx D.letterDim []) ℂ) : Prop :=
  ∃ z : Matrix (PIdx F sort t) (WordIdx D.letterDim []) ℂ, S.ShapeMem sort (.word []) t z ∧ openR sort R t * z = v

variable {sort S R}

/-- State membership is preserved along equality of the vectors. -/
theorem StateMem.congr {t : Shape D.letters} {v v' : Matrix (RIdx t) (WordIdx D.letterDim []) ℂ}
    (hv : S.StateMem sort R t v) (h : v = v') : S.StateMem sort R t v' := h ▸ hv

/-- **A realized map takes a realized state to a realized state.** -/
theorem StateMem.of_realized {s t : Shape D.letters} {T : Matrix (RIdx t) (RIdx s) ℂ}
    {v : Matrix (RIdx s) (WordIdx D.letterDim []) ℂ} (hT : S.Realized sort R s t T) (hv : S.StateMem sort R s v) :
    S.StateMem sort R t (T * v) := by
  obtain ⟨M, hM, fM, -⟩ := hT
  obtain ⟨z, hz, fz⟩ := hv
  exact ⟨M * z, S.shapeMem_comp sort hz hM, by rw [← Matrix.mul_assoc, fM, Matrix.mul_assoc, fz]⟩

/-- **The product of two realized states is a realized state.** -/
theorem StateMem.kron {s t : Shape D.letters} {v : Matrix (RIdx s) (WordIdx D.letterDim []) ℂ}
    {v' : Matrix (RIdx t) (WordIdx D.letterDim []) ℂ} (hv : S.StateMem sort R s v) (hv' : S.StateMem sort R t v') :
    S.StateMem sort R (.prod s t) (Matrix.of fun p q => v p.1 q * v' p.2 q) := by
  obtain ⟨z, hz, fz⟩ := hv
  obtain ⟨z', hz', fz'⟩ := hv'
  have hsplit := S.shapeMem_append sort [] []
  refine ⟨(z ⊗ₖ z') * (1 : Matrix (WordIdx D.letterDim ([] ++ [])) (WordIdx D.letterDim ([] ++ [])) ℂ).submatrix
    (appendEquiv D.letterDim [] []).symm id, S.shapeMem_comp sort hsplit (S.shapeMem_kron sort hz hz'), ?_⟩
  ext ⟨i, j⟩ ⟨⟩
  change ((openR sort R s ⊗ₖ openR sort R t) * ((z ⊗ₖ z') *
    (1 : Matrix (WordIdx D.letterDim ([] ++ [])) (WordIdx D.letterDim ([] ++ [])) ℂ).submatrix
      (appendEquiv D.letterDim [] []).symm id)) (i, j) () = v i () * v' j ()
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, fz, fz', Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Fintype.sum_eq_single () (fun x hx => absurd (Subsingleton.elim x ()) hx),
    Fintype.sum_eq_single () (fun x hx => absurd (Subsingleton.elim x ()) hx)]
  simp

variable (R) in
/-- The unit of the reference beside the empty word. -/
def unitState : Matrix (D.Reg × WordIdx D.letterDim []) (WordIdx D.letterDim []) ℂ :=
  Matrix.of fun p _ => R.unitCol p.1 ()

variable (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))

include unitC in
/-- **The unit of the reference beside the empty word is a realized state**: the opening of the frame unit. -/
theorem stateMem_unit : S.StateMem sort R (.prod .ref (.word [])) (unitState R) := by
  refine ⟨Matrix.of fun _ _ => 1, Or.inr (ResiduePalette.scaledMem_of_mem (S.frameUnitCol_mem sort unitC)), ?_⟩
  ext ⟨i, ⟨⟩⟩ ⟨⟩
  change ((R.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Matrix.of fun (_ : F.Tup sort × Unit) (_ : Unit) => (1 : ℂ))
    (i, ()) () = (R.ιᴴ *ᵥ F.frameUnit sort) i
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, CodeFamily.frameUnit,
    Matrix.kroneckerMap_apply]

variable (sort R) in
/-- **The left multiplication of the reference on a vector of an opened word**: `x ↦ x · v`. -/
def leftMulState {w : List (Fin D.letters)} (v : Matrix (D.Reg × WordIdx D.letterDim w) (WordIdx D.letterDim []) ℂ) :
    Matrix (D.Reg × WordIdx D.letterDim w) (D.Reg × WordIdx D.letterDim []) ℂ :=
  Matrix.of fun p q => ∑ a, F.compMul sort R.ι p.1 (q.1, a) * v (a, p.2) q.2

/-- **The left multiplication on a state, applied to the unit, is the state.** -/
theorem leftMulState_mul_unitState {w : List (Fin D.letters)}
    (v : Matrix (D.Reg × WordIdx D.letterDim w) (WordIdx D.letterDim []) ℂ) :
    leftMulState sort R v * unitState R = v := by
  ext ⟨i, y⟩ u
  have hu : (default : WordIdx D.letterDim []) = u := Subsingleton.elim _ _
  have h : ∀ a, ∑ j, F.compMul sort R.ι i (j, a) * v (a, y) u * (R.ιᴴ *ᵥ F.frameUnit sort) j =
      (if i = a then 1 else 0) * v (a, y) u := by
    intro a
    rw [← SlotResolution.compMulOf_unit_mul R i a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F.compMul_eq_compMulOf sort R.ι]
    ring
  calc (leftMulState sort R v * unitState R) (i, y) u
      = ∑ j, ∑ a, F.compMul sort R.ι i (j, a) * v (a, y) u * (R.ιᴴ *ᵥ F.frameUnit sort) j := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_unique]
        simp only [leftMulState, unitState, SlotResolution.unitCol, Matrix.of_apply, hu, Finset.sum_mul]
    _ = ∑ a, (if i = a then 1 else 0) * v (a, y) u := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => h a
    _ = v (i, y) u := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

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

/-- The compression of the frame product: `ιᴴ m = m_ι (ιᴴ ⊗ ιᴴ)`. -/
theorem ιadj_frameMul : R.ιᴴ * F.frameMul sort = F.compMul sort R.ι * (R.ιᴴ ⊗ₖ R.ιᴴ) := by
  rw [CodeFamily.compMul, Matrix.mul_assoc _ (R.ι ⊗ₖ R.ι), ← Matrix.mul_kronecker_mul, Matrix.mul_assoc,
    frameMul_regular_both sort R, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]

variable (sort) in
/-- The frame product with a frame state on the right. -/
def frameMulState {W : Type} (z : Matrix (F.Tup sort × W) (WordIdx D.letterDim []) ℂ) :
    Matrix (F.Tup sort × W) (F.Tup sort × WordIdx D.letterDim []) ℂ :=
  Matrix.of fun p q => ∑ b, F.frameMul sort p.1 (q.1, b) * z (b, p.2) q.2

/-- The frame product applied to a vector is the frame product state. -/
theorem frameMulState_eq {W : Type} [Fintype W] [DecidableEq W]
    (z : Matrix (F.Tup sort × W) (WordIdx D.letterDim []) ℂ) :
    (F.frameMul sort ⊗ₖ (1 : Matrix W W ℂ)) *
      ((1 : Matrix (F.Tup sort × (F.Tup sort × W)) (F.Tup sort × (F.Tup sort × W)) ℂ).submatrix
        (Equiv.prodAssoc _ _ _) id * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ z)) = frameMulState sort z := by
  ext ⟨t₁, y⟩ ⟨t, u⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [submatrixOne_mul_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, frameMulState,
    Matrix.of_apply]
  rw [Finset.sum_eq_single t (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y' _ => by
    rw [Matrix.one_apply_ne ha]; ring) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single y (fun y' _ hy' => by rw [Matrix.one_apply_ne (Ne.symm hy')]; ring) (by simp),
    Matrix.one_apply_eq, Matrix.one_apply_eq]
  ring

include mul cross in
/-- **The left multiplication of the reference on a realized state is realized** (Section 44:
`u(k) = k u(η)`): the frame
product with the member state on the right; the range projection on the output is the regular projection on the left
factor of the product, since the regular projection is central for the frame product. -/
theorem realized_leftMulState {w : List (Fin D.letters)}
    {v : Matrix (D.Reg × WordIdx D.letterDim w) (WordIdx D.letterDim []) ℂ}
    (hv : S.StateMem sort R (.prod .ref (.word w)) v) :
    S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word w)) (leftMulState sort R v) := by
  obtain ⟨z, hz, fz⟩ := hv
  have hmul : S.ShapeMem sort (.prod .ref .ref) .ref (F.frameMul sort) :=
    Or.inr (ResiduePalette.scaledMem_of_mem (S.frameMul_bank sort mul cross))
  have hM := S.shapeMem_comp sort (S.shapeMem_comp sort
    (S.shapeMem_kron sort (S.shapeMem_one sort .ref) hz) (S.shapeMem_assoc_symm sort .ref .ref (.word w)))
    (S.shapeMem_kron sort hmul (S.shapeMem_one sort (.word w)))
  have hM' : S.ShapeMem sort (.prod .ref (.word [])) (.prod .ref (.word w)) (frameMulState sort z) := by
    rw [← frameMulState_eq]
    exact hM
  have hv : ∀ b y u, v (b, y) u = ∑ s, R.ιᴴ b s * z (s, y) u := by
    intro b y u
    rw [← fz]
    change ((R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) * z) (b, y) u = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne
      (Ne.symm hy')]) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  refine ⟨frameMulState sort z, hM', ?_, ?_⟩
  · have key : ∀ i t s, ∑ t', R.ιᴴ i t' * F.frameMul sort t' (t, s) =
        ∑ a, ∑ c, F.compMul sort R.ι i (a, c) * R.ιᴴ a t * R.ιᴴ c s := by
      intro i t s
      have h := congrFun (congrFun (ιadj_frameMul (sort := sort) (R := R)) i) (t, s)
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type] at h
      rw [h]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    ext ⟨i, y⟩ ⟨t, u⟩
    change ((R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) * frameMulState sort z)
        (i, y) (t, u) =
      (leftMulState sort R v * (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim []) (WordIdx D.letterDim []) ℂ)))
        (i, y) (t, u)
    have lhs : ((R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) * frameMulState sort z)
        (i, y) (t, u) = ∑ a, ∑ c, F.compMul sort R.ι i (a, c) * R.ιᴴ a t * v (c, y) u := by
      have e1 : ∀ t', ∑ y', (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) (i, y) (t', y') *
          frameMulState sort z (t', y') (t, u) = R.ιᴴ i t' * ∑ b, F.frameMul sort t' (t, b) * z (b, y) u := by
        intro t'
        rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne
          (Ne.symm hy')]) (by simp)]
        simp [Matrix.kroneckerMap_apply, frameMulState]
      calc _ = ∑ t', R.ιᴴ i t' * ∑ b, F.frameMul sort t' (t, b) * z (b, y) u := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun t' _ => e1 t'
        _ = ∑ b, (∑ t', R.ιᴴ i t' * F.frameMul sort t' (t, b)) * z (b, y) u := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t' _ => by ring
        _ = ∑ b, (∑ a, ∑ c, F.compMul sort R.ι i (a, c) * R.ιᴴ a t * R.ιᴴ c b) * z (b, y) u := by
              simp only [key]
        _ = ∑ a, ∑ c, F.compMul sort R.ι i (a, c) * R.ιᴴ a t * ∑ b, R.ιᴴ c b * z (b, y) u := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by simp only [hv]
    have rhs : (leftMulState sort R v *
        (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim []) (WordIdx D.letterDim []) ℂ))) (i, y) (t, u) =
        ∑ a, ∑ c, F.compMul sort R.ι i (a, c) * R.ιᴴ a t * v (c, y) u := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_unique]
      simp only [leftMulState, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hu : (default : WordIdx D.letterDim []) = u := Subsingleton.elim _ _
      simp only [hu, ite_true, mul_one]
      ring
    rw [lhs, rhs]
  · rw [projR_ref_word sort R w, projR_ref_word sort R []]
    have hreg := R.frameMul_regular_left
    ext ⟨t₁, y⟩ ⟨t, u⟩
    have lhs : (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) *
        frameMulState sort z) (t₁, y) (t, u) =
        ∑ b, (R.ι * R.ιᴴ * F.frameMul sort) t₁ (t, b) * z (b, y) u := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have e1 : ∀ t', ∑ y', ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))
          (t₁, y) (t', y') * frameMulState sort z (t', y') (t, u) =
          (R.ι * R.ιᴴ) t₁ t' * ∑ b, F.frameMul sort t' (t, b) * z (b, y) u := by
        intro t'
        rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne
          (Ne.symm hy')]) (by simp)]
        simp [Matrix.kroneckerMap_apply, frameMulState]
      simp only [e1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t' _ => by ring
    have rhs : (frameMulState sort z *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim []) (WordIdx D.letterDim []) ℂ))) (t₁, y) (t, u) =
        ∑ b, (F.frameMul sort * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ))) t₁ (t, b) *
          z (b, y) u := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have e1 : ∀ t'', ∑ u', frameMulState sort z (t₁, y) (t'', u') *
          ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim []) (WordIdx D.letterDim []) ℂ)) (t'', u') (t, u) =
          (∑ b, F.frameMul sort t₁ (t'', b) * z (b, y) u) * (R.ι * R.ιᴴ) t'' t := by
        intro t''
        rw [Fintype.sum_unique]
        have hu : (default : WordIdx D.letterDim []) = u := Subsingleton.elim _ _
        simp [Matrix.kroneckerMap_apply, frameMulState, hu]
      simp only [e1, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t'' _ => ?_
      rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hb'])
        (by simp)]
      simp [Matrix.kroneckerMap_apply]
      ring
    rw [lhs, rhs, hreg]


/-- A product with a reindexed identity on the right reads the columns through the equivalence. -/
private theorem mul_submatrixOne_apply {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] (N : Matrix Z Y ℂ)
    (e : Y ≃ X) (i : Z) (j : X) : (N * (1 : Matrix X X ℂ).submatrix e id) i j = N i (e.symm j) := by
  rw [Matrix.mul_submatrix_one]
  rfl

/-- **A frame passage through a word that is a member and commutes with the regular projection is realized** by its
compression. -/
theorem realized_framePassage {u : List (Fin D.letters)}
    (FP : Matrix (WordIdx D.letterDim u × F.Tup sort) (F.Tup sort × WordIdx D.letterDim u) ℂ)
    (hFP : S.ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref) FP)
    (reg : FP * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)) =
      ((1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * FP) :
    S.Realized sort R (.prod .ref (.word u)) (.prod (.word u) .ref)
      (((1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ) ⊗ₖ R.ιᴴ) * FP *
        (R.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ))) :=
  ((S.toLine sort).realized_compress R.iso ((S.shapeMem_iff sort _ _ _).mp hFP)
    (by rw [lineProjR_word_ref, lineProjR_ref_word]; exact reg.symm)).congr
    (S.toLine sort) R.ι (by
      change ((1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ) ⊗ₖ R.ιᴴ) * FP *
        (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ))ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one])

include mul cross in
/-- **The multiplication map of two opened words is realized** (Lemma 13.25, the tensor rule;
`Record.jt`): the passage of
the reference of the first word past the first word, the product of the two references, and the passage back, when the
passage through the first word is realized. -/
theorem realized_jt (adj : Rp.AdjointClosed) {u v : List (Fin D.letters)} (A : Record.RegAlgebra D.Reg ℂ)
    (hA : A.mul = F.compMul sort R.ι) (Pu : Record.RefPassage D.Reg (WordIdx D.letterDim u) ℂ)
    (hPu : Pu.cᴴ * Pu.c = 1) (hc : S.Realized sort R (.prod .ref (.word u)) (.prod (.word u) .ref) Pu.c) :
    S.Realized sort R (.prod (.prod .ref (.word u)) (.prod .ref (.word v))) (.prod .ref (.prod (.word u) (.word v)))
      (Record.jt A Pu (WordIdx D.letterDim v)) := by
  have hfac : Record.jt A Pu (WordIdx D.letterDim v) = (Fine.passInMat Pu.c (WordIdx D.letterDim v))ᴴ *
      (((1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ) ⊗ₖ
        Fine.leftMultMat A (WordIdx D.letterDim v)) * Fine.passFirstMat Pu.c (WordIdx D.letterDim v)) := by
    rw [← Fine.passInMat_mul_jt, ← Matrix.mul_assoc, Fine.passInMat_adj_mul _ hPu, Matrix.one_mul]
  have ha : S.Realized sort R (.prod (.prod .ref (.word u)) (.prod .ref (.word v)))
      (.prod (.word u) (.prod .ref (.prod .ref (.word v)))) (Fine.passFirstMat Pu.c (WordIdx D.letterDim v)) := by
    refine ((hc.kron sort S R (Realized.one sort S R (.prod .ref (.word v)))).comp sort S R
      (S.realized_assoc sort R (.word u) .ref (.prod .ref (.word v)))).congr sort S R ?_
    ext ⟨z, x, x', y⟩ ⟨⟨x₁, z₁⟩, ⟨x₂, y₂⟩⟩
    rw [submatrixOne_mul_apply]
    rfl
  have hl : S.Realized sort R (.prod .ref (.prod .ref (.word v))) (.prod .ref (.word v))
      (Fine.leftMultMat A (WordIdx D.letterDim v)) := by
    refine ((S.realized_assoc_symm sort R .ref .ref (.word v)).comp sort S R
      ((S.realized_mul sort R mul cross).kron sort S R (Realized.one sort S R (.word v)))).congr sort S R ?_
    ext ⟨x, y⟩ ⟨x₁, x₂, y₂⟩
    rw [mul_submatrixOne_apply]
    simp only [Fine.leftMultMat, Matrix.of_apply, hA, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply]
  have hb := (Realized.one sort S R (.word u)).kron sort S R hl
  have hin : S.Realized sort R (.prod .ref (.prod (.word u) (.word v))) (.prod (.word u) (.prod .ref (.word v)))
      (Fine.passInMat Pu.c (WordIdx D.letterDim v)) := by
    refine (((S.realized_assoc_symm sort R .ref (.word u) (.word v)).comp sort S R
      (hc.kron sort S R (Realized.one sort S R (.word v)))).comp sort S R
      (S.realized_assoc sort R (.word u) .ref (.word v))).congr sort S R ?_
    ext ⟨z, x, y⟩ ⟨x₁, z₁, y₁⟩
    rw [submatrixOne_mul_apply, mul_submatrixOne_apply]
    rfl
  rw [hfac]
  exact (ha.comp sort S R hb).comp sort S R (hin.adjoint sort S R adj)

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
