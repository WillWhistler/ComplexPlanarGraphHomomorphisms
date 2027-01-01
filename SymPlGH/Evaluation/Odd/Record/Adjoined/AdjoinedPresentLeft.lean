module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairCarried
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameSlotRight
public import SymPlGH.Evaluation.Odd.Record.MergeCoordLeft
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPatternCentral
public import SymPlGH.Evaluation.Odd.Fine.CopyLeftLinear

/-!
# The left multiplications of the adjoined frame carried by the presentation (Section 15)

Lemma 15.17 and Section 13 (the frame word is an
associative algebra under the slotwise product).

* `FrameChain.PresentLeft`: an element of `K′` whose left multiplication beside the cell word is carried by the
  presentation `i` to an operator of the frame code fixed by the identity of the frame word and commuting with every
  right multiplication of the frame word; carried elements are closed under sums, scalars and the frame product and
  contain the unit;
* `FrameChain.presentLeft_old`, `FrameChain.presentLeft_pairElem`: the points at the old slots and the functions of a
  pair are carried, by left multiplications of the frame word at their places (as for `PresentCarried`), which commute
  with the right multiplications by associativity;
* `FrameChain.presentLeft_all`: **every element of the adjoined frame is carried**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section MergeLeft

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- A projection central for a product on the right factor commutes with its left multiplications. -/
theorem leftMulM_commute_of_central {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ) (P : Matrix G G ℂ)
    (central : m * ((1 : Matrix G G ℂ) ⊗ₖ P) = P * m) (x : G → ℂ) :
    P * leftMulM m x = leftMulM m x * P := by
  ext i j
  have e : ∀ a, ∑ k, m i (a, k) * P k j = ∑ k, P i k * m k (a, j) := by
    intro a
    have h := congrFun (congrFun central i) (a, j)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_comm] at h
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [leftMulM, Matrix.of_apply]
  calc ∑ k, P i k * ∑ a, m k (a, j) * x a = ∑ a, x a * ∑ k, P i k * m k (a, j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ a, x a * ∑ k, m i (a, k) * P k j := by simp only [e]
    _ = ∑ k, (∑ a, m i (a, k) * x a) * P k j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

/-- **A left multiplication carried by the adjoints of all the merges to one vector splits over the merges**:
`ι′ᴴ L_w ι′ = Σ_c m_c (ιᴴ L_v ι) m_cᴴ`. -/
theorem adjoinedIota_leftMulM_merges (J : Type) [Fintype J] [DecidableEq J] (eJ : J ≃ Fin (Fintype.card J))
    (w : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ) (v : F.Tup O.sort → ℂ)
    (hw : ∀ c, (rawAdjoinedMerge F O J eJ c)ᴴ *ᵥ w = v) :
    (adjoinedIota F O J eJ)ᴴ * leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w * adjoinedIota F O J eJ =
      ∑ c, mergeCoord F O J eJ c * (O.res.ιᴴ * leftMulM (F.frameMul O.sort) v * O.res.ι) *
        (mergeCoord F O J eJ c)ᴴ := by
  set X := (adjoinedIota F O J eJ)ᴴ * leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w *
    adjoinedIota F O J eJ with hX
  set B := O.res.ιᴴ * leftMulM (F.frameMul O.sort) v * O.res.ι with hB
  have hm : ∀ c, mergeCoord F O J eJ c = (adjoinedIota F O J eJ)ᴴ * rawAdjoinedMerge F O J eJ c * O.res.ι := by
    intro c
    rw [mergeCoord, Matrix.mul_assoc, adjoinedMerge_mul_iota, ← Matrix.mul_assoc]
  have hreg : ∀ c, adjoinedIota F O J eJ * mergeCoord F O J eJ c = rawAdjoinedMerge F O J eJ c * O.res.ι := by
    intro c
    rw [hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rawAdjoinedMerge_regular, Matrix.mul_assoc, Matrix.mul_assoc,
      O.res.iso, Matrix.mul_one]
  have hcomm : O.res.ι * O.res.ιᴴ * leftMulM (F.frameMul O.sort) v =
      leftMulM (F.frameMul O.sort) v * (O.res.ι * O.res.ιᴴ) :=
    leftMulM_commute_of_central _ _ (CodeFamily.SlotResolution.frameMul_regular_right O.res) v
  have hblock : ∀ c c', (mergeCoord F O J eJ c)ᴴ * X * mergeCoord F O J eJ c' = if c = c' then B else 0 := by
    intro c c'
    have e1 : (mergeCoord F O J eJ c)ᴴ * X * mergeCoord F O J eJ c' =
        O.res.ιᴴ * (rawAdjoinedMerge F O J eJ c)ᴴ * leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w *
          (rawAdjoinedMerge F O J eJ c' * O.res.ι) := by
      have h1 : (mergeCoord F O J eJ c)ᴴ * (adjoinedIota F O J eJ)ᴴ = O.res.ιᴴ * (rawAdjoinedMerge F O J eJ c)ᴴ := by
        rw [← conjTranspose_mul, hreg, conjTranspose_mul]
      rw [hX, ← hreg c']
      simp only [← Matrix.mul_assoc]
      rw [h1]
    have e2 : (rawAdjoinedMerge F O J eJ c)ᴴ * leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w =
        leftMulM (F.frameMul O.sort) v * (rawAdjoinedMerge F O J eJ c)ᴴ := by
      rw [leftMulM_intertwine _ _ _ (rawAdjoinedMerge_adjoint_mul_frameMul F O J eJ c) w, hw]
    rw [e1, Matrix.mul_assoc (O.res.ιᴴ), e2]
    by_cases hc : c = c'
    · subst hc
      simp only [↓reduceIte]
      rw [hB, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (rawAdjoinedMerge F O J eJ c)ᴴ,
        rawAdjoinedMerge_adjoint_mul_self, Matrix.one_mul, ← Matrix.mul_assoc]
    · simp only [hc, ↓reduceIte]
      have horth : O.res.ιᴴ * (rawAdjoinedMerge F O J eJ c)ᴴ * (rawAdjoinedMerge F O J eJ c' * O.res.ι) = 0 := by
        have h := mergeCoord_adjoint_mul F O J eJ c c'
        simp only [hc, ↓reduceIte] at h
        have h1 : O.res.ιᴴ * (rawAdjoinedMerge F O J eJ c)ᴴ = (mergeCoord F O J eJ c)ᴴ * (adjoinedIota F O J eJ)ᴴ := by
          rw [← conjTranspose_mul, ← hreg, conjTranspose_mul]
        rw [h1, ← hreg c', Matrix.mul_assoc, ← Matrix.mul_assoc (adjoinedIota F O J eJ)ᴴ, adjoinedIota_iso,
          Matrix.one_mul, h]
      have hι : O.res.ιᴴ * leftMulM (F.frameMul O.sort) v =
          O.res.ιᴴ * leftMulM (F.frameMul O.sort) v * O.res.ι * O.res.ιᴴ := by
        rw [Matrix.mul_assoc _ O.res.ι, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          O.res.iso, Matrix.one_mul]
      rw [← Matrix.mul_assoc O.res.ιᴴ, hι]
      simp only [Matrix.mul_assoc] at horth ⊢
      rw [horth, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
  have hsum := mergeCoord_sum F O J eJ
  calc X = (∑ c, mergeCoord F O J eJ c * (mergeCoord F O J eJ c)ᴴ) * X *
        (∑ c', mergeCoord F O J eJ c' * (mergeCoord F O J eJ c')ᴴ) := by rw [hsum, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ c, ∑ c', mergeCoord F O J eJ c * ((mergeCoord F O J eJ c)ᴴ * X * mergeCoord F O J eJ c') *
          (mergeCoord F O J eJ c')ᴴ := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [Matrix.mul_assoc]
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · rw [hblock]
          simp only [↓reduceIte]
        · intro c' _ hc'
          rw [hblock]
          simp only [Ne.symm hc', ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h

end MergeLeft

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

/-- **Left and right multiplications of an associative product commute.** -/
theorem leftMulM_rightMulM_comm_of_assoc {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ)
    (hassoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)) (b y : H → ℂ) :
    leftMulM m b * rightMulM m y = rightMulM m y * leftMulM m b := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, rightMulM, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  have e : ∀ a t, ∑ j, m k' (a, j) * b a * (m j (k, t) * y t) = ∑ j, m k' (j, t) * y t * (m j (a, k) * b a) := by
    intro a t
    calc ∑ j, m k' (a, j) * b a * (m j (k, t) * y t) = b a * y t * ∑ j, m k' (a, j) * m j (k, t) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = b a * y t * ∑ j, m k' (j, t) * m j (a, k) := by rw [hassoc]
      _ = ∑ j, m k' (j, t) * y t * (m j (a, k) * b a) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  calc ∑ j, ∑ t, ∑ a, m k' (a, j) * b a * (m j (k, t) * y t)
      = ∑ t, ∑ a, ∑ j, m k' (a, j) * b a * (m j (k, t) * y t) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t, ∑ a, ∑ j, m k' (j, t) * y t * (m j (a, k) * b a) :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => e a t
    _ = _ := Finset.sum_comm.trans ((Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm)

namespace FrameChain

section PresentLeft

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **An element of the adjoined frame carried by the presentation to a map commuting with the right
multiplications**: its left multiplication beside the cell word is carried by  to an operator of the frame code
fixed by the identity of the frame word and commuting with every right multiplication of the frame word. -/
def PresentLeft (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) : Prop :=
  ∃ X : Matrix C.frameCode.H C.frameCode.H ℂ,
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        presentFrame F G M C O Pcar emb lw eI = presentFrame F G M C O Pcar emb lw eI * X ∧
      frameDiagMat C (𝟙 _) * X = X ∧ (∀ z, X * rightMulM C.fullMul z = rightMulM C.fullMul z * X) ∧
      C.frameCode.P * X = X * C.frameCode.P

/-- A left multiplication of the frame code on the identity of the frame word commutes with the right
multiplications. -/
theorem leftMulM_proj_comm_right (x : C.frameCode.H → ℂ) (z : C.frameCode.H → ℂ) :
    leftMulM C.fullMul x * frameDiagMat C (𝟙 _) * rightMulM C.fullMul z =
      rightMulM C.fullMul z * (leftMulM C.fullMul x * frameDiagMat C (𝟙 _)) := by
  have ha := Record.assoc_apply_of_laws C.fullMul_laws
  rw [show frameDiagMat C (𝟙 _) = leftMulM C.fullMul (fun g => C.fullUnit g ()) from wordProj_eq_leftMulM C,
    Matrix.mul_assoc, leftMulM_rightMulM_comm_of_assoc _ ha, ← Matrix.mul_assoc,
    leftMulM_rightMulM_comm_of_assoc _ ha, Matrix.mul_assoc]

/-- The projection of the frame code commutes with the left multiplications of the full product. -/
theorem frameP_comm_leftMulM (x : C.frameCode.H → ℂ) :
    C.frameCode.P * leftMulM C.fullMul x = leftMulM C.fullMul x * C.frameCode.P := by
  ext i j
  have e : ∀ a, ∑ k, C.fullMul i (a, k) * C.frameCode.P k j = ∑ k, C.frameCode.P i k * C.fullMul k (a, j) := by
    intro a
    have h := congrFun (congrFun C.fullMul_mul_one_kronecker_P i) (a, j)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_comm] at h
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [leftMulM, Matrix.of_apply]
  calc ∑ k, C.frameCode.P i k * ∑ a, C.fullMul k (a, j) * x a
      = ∑ a, x a * ∑ k, C.frameCode.P i k * C.fullMul k (a, j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ a, x a * ∑ k, C.fullMul i (a, k) * C.frameCode.P k j := by
        simp only [e]
    _ = ∑ k, (∑ a, C.fullMul i (a, k) * x a) * C.frameCode.P k j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

/-- The projection of the frame code commutes with a left multiplication followed by the frame diagonal of the
identity. -/
theorem leftMulM_proj_comm_P (x : C.frameCode.H → ℂ) :
    C.frameCode.P * (leftMulM C.fullMul x * frameDiagMat C (𝟙 _)) =
      leftMulM C.fullMul x * frameDiagMat C (𝟙 _) * C.frameCode.P := by
  rw [show frameDiagMat C (𝟙 _) = leftMulM C.fullMul (fun g => C.fullUnit g ()) from wordProj_eq_leftMulM C,
    ← Matrix.mul_assoc, frameP_comm_leftMulM, Matrix.mul_assoc, frameP_comm_leftMulM, Matrix.mul_assoc]

variable {F G M C O Pcar emb lw eI}

/-- Points whose left multiplication is carried by the presentation are closed under addition. -/
theorem PresentLeft.add {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (h : PresentLeft F G M C O Pcar emb lw eI y) (h' : PresentLeft F G M C O Pcar emb lw eI y') :
    PresentLeft F G M C O Pcar emb lw eI (y + y') := by
  obtain ⟨X, h1, h2, h3, h4⟩ := h
  obtain ⟨X', h1', h2', h3', h4'⟩ := h'
  refine ⟨X + X', ?_, ?_, fun z => ?_, ?_⟩
  · rw [leftMulM_add, add_kronecker, Matrix.add_mul, h1, h1', Matrix.mul_add]
  · rw [Matrix.mul_add, h2, h2']
  · rw [Matrix.add_mul, Matrix.mul_add, h3, h3']
  · rw [Matrix.add_mul, Matrix.mul_add, h4, h4']

/-- Points whose left multiplication is carried by the presentation are closed under scalar multiplication. -/
theorem PresentLeft.smul {y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ} (c : ℂ)
    (h : PresentLeft F G M C O Pcar emb lw eI y) : PresentLeft F G M C O Pcar emb lw eI (c • y) := by
  obtain ⟨X, h1, h2, h3, h4⟩ := h
  refine ⟨c • X, ?_, ?_, fun z => ?_, ?_⟩
  · rw [leftMulM_smul, smul_kronecker, Matrix.smul_mul, h1, Matrix.mul_smul]
  · rw [Matrix.mul_smul, h2]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h3]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h4]

/-- Points whose left multiplication is carried by the presentation are closed under the product of the frame. -/
theorem PresentLeft.mul {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (h : PresentLeft F G M C O Pcar emb lw eI y) (h' : PresentLeft F G M C O Pcar emb lw eI y') :
    PresentLeft F G M C O Pcar emb lw eI
      (F.frameProd (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) y y') := by
  obtain ⟨X, h1, h2, h3, h4⟩ := h
  obtain ⟨X', h1', h2', h3', h4'⟩ := h'
  refine ⟨X * X', ?_, ?_, fun z => ?_, ?_⟩
  · rw [leftMulM_frameProd, ← Matrix.one_mul (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
        (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ), mul_kronecker_mul, Matrix.mul_assoc, h1', ← Matrix.mul_assoc,
      h1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h2]
  · rw [Matrix.mul_assoc, h3', ← Matrix.mul_assoc, h3, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, h4', Matrix.mul_assoc]

/-- The left multiplication by the unit of the adjoined frame is carried by the presentation. -/
theorem presentLeft_unit :
    PresentLeft F G M C O Pcar emb lw eI (F.frameUnit (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) := by
  refine ⟨frameDiagMat C (𝟙 _), ?_, ?_, fun z => ?_, ?_⟩
  · rw [leftMulM_frameUnit, one_kronecker_one, Matrix.one_mul]
    exact (adjoinedPresent_wordProj F G M C O Pcar emb lw eI).symm
  · show mat (𝟙 _ ≫ 𝟙 _) = _
    rw [Category.id_comp]
  · have h := leftMulM_proj_comm_right F G M C (fun g => C.fullUnit g ()) z
    rwa [show leftMulM C.fullMul (fun g => C.fullUnit g ()) = frameDiagMat C (𝟙 _) from
      (wordProj_eq_leftMulM C).symm, show frameDiagMat C (𝟙 _) * frameDiagMat C (𝟙 _) = frameDiagMat C (𝟙 _) from
      by show mat (𝟙 _ ≫ 𝟙 _) = _; rw [Category.id_comp]] at h
  · have h := leftMulM_proj_comm_P F G M C (fun g => C.fullUnit g ())
    rwa [show leftMulM C.fullMul (fun g => C.fullUnit g ()) = frameDiagMat C (𝟙 _) from
      (wordProj_eq_leftMulM C).symm, show frameDiagMat C (𝟙 _) * frameDiagMat C (𝟙 _) = frameDiagMat C (𝟙 _) from
      by show mat (𝟙 _ ≫ 𝟙 _) = _; rw [Category.id_comp]] at h

variable (F G M C O Pcar emb lw eI)

/-- The left multiplication by a point at an old slot is carried by the presentation. -/
theorem presentLeft_old
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : (k : ℕ) < O.n + 2)
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    PresentLeft F G M C O Pcar emb lw eI
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) := by
  have hu : (k : ℕ) < (oldWord τ O.sort).length := by
    rw [sortWord_length]
    exact hk
  have hku : (k : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]
    omega
  have hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) ⟨k, hk⟩).trans
      (congrArg Sum.inl (adjoinedSort_old F O _ k hk k.isLt).symm)
  have hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (placesOld_symm_get F G M C O ⟨k, hku⟩).trans hcu
  obtain ⟨x, hX⟩ : ∃ x, (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
      (pointInd (oldPoint F G M _ a)) = leftMulM C.fullMul x * frameDiagMat C (𝟙 _) :=
    ⟨_, (F.toFrob.sum G M).placeMul_eq_leftMulM _ _ _ _ _⟩
  refine ⟨(F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
    (pointInd (oldPoint F G M _ a)), ?_, (F.toFrob.sum G M).wordProj_mul_placeMul _ _ _ _ _, ?_, ?_⟩
  · rw [leftMulM_adjoined_old F G M O _ _ k hu hc a]
    unfold presentFrame adjoinedPresent
    refine (kron_submatrix_mul _ _ _).trans (Eq.trans ?_ (submatrix_id_mul_right _ _ _).symm)
    congr 1
    rw [adjoinedPresentProd_eq_pre, ← Matrix.mul_assoc, presentPre_old_comm]
    rw [Matrix.mul_assoc, ← permDiag_old_comm F G M C O k hu hku _ hc hcu hfw]
    exact (Matrix.mul_assoc _ _ _).symm
  · intro z
    rw [hX]
    exact leftMulM_proj_comm_right F G M C x z
  · rw [hX]
    exact leftMulM_proj_comm_P F G M C x


/-- The left multiplication by a point at a new pair slot is carried by the presentation, given the left, crossing and
mixing relations of the pairs. -/
theorem presentLeft_pairElem
    {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (hP : ∀ t, (G.code t).P * rel t = rel t) (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))))
    (hB : B (newPoint F G M C jj).1) (ζ : F.X false × F.X true → ℂ) :
    PresentLeft F G M C O Pcar emb lw eI
      (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)) := by
  have hjn : (jj : ℕ) < (newWord F G M C).length := by
    rw [List.length_ofFn]
    exact jj.isLt
  have hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]
    omega
  have hn : (newWord F G M C).get ⟨jj, hjn⟩ = Sum.inr (newPoint F G M C jj).1 := by
    rw [List.get_ofFn]
    rfl
  have h : (oldWord τ O.sort ++ newWord F G M C).get ⟨jj + (oldWord τ O.sort).length, hq⟩ =
      Sum.inr (newPoint F G M C jj).1 := (get_append_add _ _ _ hq hjn).trans hn
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1 := (placesOld_symm_get F G M C O _).trans h
  obtain ⟨x, hX⟩ : ∃ x, (F.toFrob.sum G M).placeMul C.frameWord
      ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) _ hfw
      (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)) =
        leftMulM C.fullMul x * frameDiagMat C (𝟙 _) :=
    ⟨_, (F.toFrob.sum G M).placeMul_eq_leftMulM _ _ _ _ _⟩
  refine ⟨(F.toFrob.sum G M).placeMul C.frameWord
      ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) _ hfw
      (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)), ?_,
    (F.toFrob.sum G M).wordProj_mul_placeMul _ _ _ _ _, ?_, ?_⟩
  · rw [eq_submatrix_symm_submatrix (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
      (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)))
      (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum)]
    unfold presentFrame adjoinedPresent
    refine (kron_submatrix_mul _ _ _).trans (Eq.trans ?_ (submatrix_id_mul_right _ _ _).symm)
    congr 1
    exact adjoinedPresentProd_pairElem F G M C O Pcar emb lw eI rel hRL hRC hRM hP jj hB ζ hq h hfw
  · intro z
    rw [hX]
    exact leftMulM_proj_comm_right F G M C x z
  · rw [hX]
    exact leftMulM_proj_comm_P F G M C x

/-! ### Maps of the adjoined frame carried to maps commuting with the right multiplications -/

/-- **A map of the adjoined frame carried by the presentation to a map commuting with the right multiplications**:
`(A ⊗ 1) i = i X` with `X` commuting with the right multiplications of the frame word and with its projection. -/
def PresentLeftM (Am : Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (F.Tup (adjoinedSort F
    O (Fintype.card (Σ t, C.X (Sum.inr t))))) ℂ) : Prop :=
  ∃ X : Matrix C.frameCode.H C.frameCode.H ℂ,
    (Am ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        presentFrame F G M C O Pcar emb lw eI = presentFrame F G M C O Pcar emb lw eI * X ∧
      (∀ z, X * rightMulM C.fullMul z = rightMulM C.fullMul z * X) ∧ C.frameCode.P * X = X * C.frameCode.P

variable {F G M C O Pcar emb lw eI}

/-- A point whose left multiplication is carried gives a carried left multiplication matrix. -/
theorem presentLeftM_of {y : (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) → ℂ} (h : PresentLeft F
    G M C O Pcar emb lw eI y) :
    PresentLeftM F G M C O Pcar emb lw eI (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr
        t))))) y) := by
  obtain ⟨X, h1, -, h3, h4⟩ := h
  exact ⟨X, h1, h3, h4⟩

/-- Carried left multiplication matrices are closed under addition. -/
theorem PresentLeftM.add {A B : Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (F.Tup
    (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) ℂ} (h : PresentLeftM F G M C O Pcar emb lw eI A)
    (h' : PresentLeftM F G M C O Pcar emb lw eI B) : PresentLeftM F G M C O Pcar emb lw eI (A + B) := by
  obtain ⟨X, h1, h3, h4⟩ := h
  obtain ⟨X', h1', h3', h4'⟩ := h'
  refine ⟨X + X', ?_, fun z => ?_, ?_⟩
  · rw [add_kronecker, Matrix.add_mul, h1, h1', Matrix.mul_add]
  · rw [Matrix.add_mul, Matrix.mul_add, h3, h3']
  · rw [Matrix.add_mul, Matrix.mul_add, h4, h4']

/-- Carried left multiplication matrices are closed under scalar multiplication. -/
theorem PresentLeftM.smul {A : Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (F.Tup
    (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) ℂ} (t : ℂ) (h : PresentLeftM F G M C O Pcar emb lw eI A) :
    PresentLeftM F G M C O Pcar emb lw eI (t • A) := by
  obtain ⟨X, h1, h3, h4⟩ := h
  refine ⟨t • X, ?_, fun z => ?_, ?_⟩
  · rw [smul_kronecker, Matrix.smul_mul, h1, Matrix.mul_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h3]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h4]

/-- Carried left multiplication matrices are closed under products. -/
theorem PresentLeftM.mul {A B : Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) (F.Tup
    (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) ℂ} (h : PresentLeftM F G M C O Pcar emb lw eI A)
    (h' : PresentLeftM F G M C O Pcar emb lw eI B) : PresentLeftM F G M C O Pcar emb lw eI (A * B) := by
  obtain ⟨X, h1, h3, h4⟩ := h
  obtain ⟨X', h1', h3', h4'⟩ := h'
  refine ⟨X * X', ?_, fun z => ?_, ?_⟩
  · rw [← Matrix.one_mul (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C
      lw)) ℂ), mul_kronecker_mul, Matrix.mul_assoc, h1', ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, h3', ← Matrix.mul_assoc, h3, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, h4', Matrix.mul_assoc]

/-- The identity matrix is carried by the presentation. -/
theorem presentLeftM_one : PresentLeftM F G M C O Pcar emb lw eI 1 := by
  have h := presentLeftM_of (presentLeft_unit (F := F) (G := G) (M := M) (C := C) (O := O) (Pcar := Pcar)
    (emb := emb) (lw := lw) (eI := eI))
  rwa [leftMulM_frameUnit] at h

variable (F G M C O Pcar emb lw eI)

/-- **A map of the adjoined frame carried by the presentation is carried, in the regular coordinates, to a map of
the regular frame commuting with its right multiplications** (Section 15): `(ι′ᴴ A ι′ ⊗ 1) i_R = i_R Z` with
`Z = ιᴴ X ι`. -/
theorem presentReg_leftM {k' : ℕ} (R'' : C.FrameResolution k')
    {Am : Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
      (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) ℂ}
    (h : PresentLeftM F G M C O Pcar emb lw eI Am) :
    ∃ Z : Matrix (Fin k') (Fin k') ℂ,
      (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ *
          Am *
          adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentReg F G M C O Pcar emb lw eI R'' = adjoinedPresentReg F G M C O Pcar emb lw eI R'' * Z ∧
      ∀ v : Matrix (Fin k') Unit ℂ, Z * Fine.frobRight (C.compMul R''.ι) v = Fine.frobRight (C.compMul R''.ι) v * Z :=
          by
  obtain ⟨X, h1, h3, h4⟩ := h
  have hJ : Jw F G M C R'' = R''.ι := rfl
  have hreg : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
      C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' =
      adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' := by
    rw [adjoinedPresent_oldReg, Matrix.mul_assoc, oldRegDiag_mul_Jw]
  have hX : C.frameCode.P * X * R''.ι = X * R''.ι := by
    rw [h4, Matrix.mul_assoc, R''.P_mul_ι]
  have hreg' : (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
      C.newEnum)ᴴ) ⊗ₖ (1 :
      Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * presentFrame F
      G M C O Pcar emb lw eI * R''.ι = presentFrame F G M C O Pcar emb lw eI * R''.ι := hreg
  refine ⟨R''.ιᴴ * X * R''.ι, ?_, fun v => ?_⟩
  · show (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * Am * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
      C.newEnum)) ⊗ₖ (1 : Matrix
      (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (((adjoinedIota F O (Σ
      t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl
          (newCellWord F G
      M C lw)) ℂ)) * presentFrame F G M C O Pcar emb lw eI * R''.ι) =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
          (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * presentFrame F G M C O Pcar emb lw eI * R''.ι * (R''.ιᴴ * X
          * R''.ι)
    have e1 : (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * Am * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
        C.newEnum)) ⊗ₖ (1 :
        Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
        (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
        ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
            (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (Am ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C
            lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum) *
            (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C
                lw))
            (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
      simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    calc (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * Am * (adjoinedIota F O (Σ t, C.X (Sum.inr t))
        C.newEnum)) ⊗ₖ (1 : Matrix
        (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * (((adjoinedIota F O
        (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl
            (newCellWord
        F G M C lw)) ℂ)) * presentFrame F G M C O Pcar emb lw eI * R''.ι)
        = ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
            (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * ((Am ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C
            lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * ((((adjoinedIota F O (Σ t, C.X (Sum.inr t))
                C.newEnum) *
            (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C
                lw))
            (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * presentFrame F G M C O Pcar emb lw eI * R''.ι)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1]; simp only [Matrix.mul_assoc]
      _ = ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
          (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) * presentFrame F G M C O Pcar emb lw eI * (X * R''.ι) := by
          rw [hreg']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Am ⊗ₖ (1 : Matrix (Fine.wordTy Yl
              (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)), h1]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← hX, ← R''.range]; simp only [Matrix.mul_assoc]
  · have hP : C.frameCode.P * rightMulM C.fullMul (R''.ι *ᵥ fun i => v i ()) =
        rightMulM C.fullMul (R''.ι *ᵥ fun i => v i ()) * C.frameCode.P :=
      rightMulM_commute _ _ C.fullMul_mul_P_kronecker_one _
    rw [show Fine.frobRight (C.compMul R''.ι) v = rightMulM (C.compMul R''.ι) (fun i => v i ()) from rfl,
      R''.rightMulM_compMul]
    calc R''.ιᴴ * X * R''.ι * (R''.ιᴴ * rightMulM C.fullMul (R''.ι *ᵥ fun i => v i ()) * R''.ι)
        = R''.ιᴴ * X * (C.frameCode.P * rightMulM C.fullMul (R''.ι *ᵥ fun i => v i ())) * R''.ι := by
          rw [← R''.range]; simp only [Matrix.mul_assoc]
      _ = R''.ιᴴ * (X * rightMulM C.fullMul (R''.ι *ᵥ fun i => v i ())) * R''.ι := by
          rw [hP]; simp only [Matrix.mul_assoc]; rw [R''.P_mul_ι]
      _ = R''.ιᴴ * rightMulM C.fullMul (R''.ι *ᵥ fun i => v i ()) * (C.frameCode.P * X * R''.ι) := by
          rw [h3, hX]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← R''.range]; simp only [Matrix.mul_assoc]


/-- The left multiplication of the old reference beside the pairs, through the coordinates of the frame with the pairs:
`ι′ (L_a ⊗ 1) = (Lv beside the pairs) ι′`, `Lv` the left multiplication by `ι a`. -/
theorem adjoinedIota_besidePairs (a : Matrix (Fin O.k) Unit ℂ) :
    (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
        ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) =
      (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * besidePairs F O (Σ t, C.X (Sum.inr t)) C.newEnum
          (leftMulM (F.frameMul O.sort) (O.res.ι *ᵥ Fine.colVec a)) *
        adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum := by
  set ι := O.res.ι
  set Lv := leftMulM (F.frameMul O.sort) (ι *ᵥ Fine.colVec a) with hLv
  have hL : frobeniusLeftAction (F.compMulOf O.sort ι) a = ιᴴ * Lv * ι :=
    Fine.leftAction_compMulOf ι a
  have hQ : Lv * (ι * ιᴴ) = ι * ιᴴ * Lv := Fine.frameLeft_regular_right O.res (ι *ᵥ Fine.colVec a)
  have hI : adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * ((ιᴴ * Lv * ι) ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t))
      → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) =
      besidePairs F O (Σ t, C.X (Sum.inr t)) C.newEnum Lv * adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum := by
    have e1 : adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * ((ιᴴ * Lv * ι) ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr
        t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) =
        ((ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X
            true) ℂ)) * ((ιᴴ * Lv * ι) ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X
            (Sum.inr t)) → F.X false × F.X true) ℂ))).submatrix
          (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id :=
      submatrix_id_mul_right _ _ _
    have e2 : besidePairs F O (Σ t, C.X (Sum.inr t)) C.newEnum Lv * adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum =
        ((Lv ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X
            true) ℂ)) * (ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) →
            F.X false × F.X true) ℂ))).submatrix
          (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id :=
      Matrix.submatrix_mul_equiv _ _ _ _ _
    have hiso : ιᴴ * ι = 1 := O.res.iso
    have e3 : ι * (ιᴴ * Lv * ι) = Lv * ι := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hQ, Matrix.mul_assoc Lv, Matrix.mul_assoc ι, hiso,
        Matrix.mul_one]
    rw [e1, e2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, e3]
  rw [hL]
  calc (ιᴴ * Lv * ι) ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X
      false × F.X true) ℂ)
      = (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum *
          ((ιᴴ * Lv * ι) ⊗ₖ (1 :
          Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)))
          := by
        rw [← Matrix.mul_assoc, adjoinedIota_iso, Matrix.one_mul]
    _ = _ := by rw [hI, Matrix.mul_assoc]

/-- **The merged left multiplication of the old reference is the left multiplication beside the pairs**:
`Σ_c m_c L_a m_cᴴ = L_a ⊗ 1`. -/
theorem mergedLeft_mergeCoord (a : Matrix (Fin O.k) Unit ℂ) :
    Fine.mergedLeft (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum) (frobeniusLeftAction (F.compMulOf O.sort
        O.res.ι) a) =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X
          true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ) := by
  unfold Fine.mergedLeft
  have e : ∀ c, mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c * frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a *
      (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c)ᴴ =
      mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c * (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c)ᴴ *
        (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X
            true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ)) := by
    intro c
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mergeCoord_adjoint_leftAction F G M O (Σ t, C.X (Sum.inr t)) C.newEnum c a]
  simp only [e]
  rw [← Matrix.sum_mul, mergeCoord_sum, Matrix.one_mul]

end PresentLeft

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
