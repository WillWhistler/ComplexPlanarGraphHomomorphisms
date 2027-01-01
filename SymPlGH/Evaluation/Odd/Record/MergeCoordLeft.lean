module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedLeftOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergePoints
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeLeft
public import SymPlGH.Evaluation.Odd.Fine.RestrictReference

/-!
# The adjoints of the merges commute with the left multiplications of the old reference (Lemma 15.17)

Lemma 15.17 (m_A : K → A is a coisometric algebra map, and the `c`-summand of `F_R(X_)`
is the transported `X^c` over `R`), Lemma 13.19 (opened points: the merges copy slots into new wires and
intertwine both actions).

For a code family `F` on two sorts with an outer opening `O` and pairs `J` adjoined at the position pairs `c`:

* `rawAdjoinedMerge_adjoint_leftMulM`: **the adjoint of the raw merge carries the left multiplication of the old
  frame by `v`, beside the identity of the pairs, to the left multiplication by `v`**, by induction over the frame
  from the points at single slots: at an old slot the left multiplication of the frame with the pairs is that of the
  old word beside the identity of the pairs (`leftMulM_adjoined_old`), and the adjoint of the merge is multiplicative
  and keeps the point (`rawAdjoinedMerge_adjoint_mulVec_point`);
* `mergeCoord_adjoint_leftAction`, `mergeCoordOn_adjoint_leftAction`: in the coordinates,
  `m_cᴴ (L_a ⊗ 1) = L_a m_cᴴ` for every `a` of the old reference;
* `mergeCoordOn_adjoint_col`: hence `m_cᴴ (a ⊗ y) = L_a m_cᴴ (η ⊗ y)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section MergeLeft

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J]
  (eJ : J ≃ Fin (Fintype.card J))

/-- A matrix of the old frame beside the identity of the pairs `J`, on the tuples of the frame with the pairs. -/
abbrev besidePairs (A : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card J))) (F.Tup (adjoinedSort F O (Fintype.card J))) ℂ :=
  (A ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)).submatrix
    (adjoinedTupEquivOf F O J eJ) (adjoinedTupEquivOf F O J eJ)

/-- The extension beside the pairs is multiplicative. -/
theorem besidePairs_mul (A B : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) :
    besidePairs F O J eJ (A * B) = besidePairs F O J eJ A * besidePairs F O J eJ B := by
  unfold besidePairs
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The extension beside the pairs is additive. -/
theorem besidePairs_add (A B : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) :
    besidePairs F O J eJ (A + B) = besidePairs F O J eJ A + besidePairs F O J eJ B := by
  unfold besidePairs
  rw [Matrix.add_kronecker]
  rfl

/-- The extension beside the pairs commutes with scalar multiplication. -/
theorem besidePairs_smul (t : ℂ) (A : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) :
    besidePairs F O J eJ (t • A) = t • besidePairs F O J eJ A := by
  unfold besidePairs
  rw [Matrix.smul_kronecker]
  rfl

/-- The extension beside the pairs sends the identity to the identity. -/
theorem besidePairs_one : besidePairs F O J eJ (1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) = 1 := by
  unfold besidePairs
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The left multiplication by the point of an old code at a place, along an equality of the sorts. -/
theorem placeMul_old_heq (l : List (Bool ⊕ τ)) (p : Fin l.length) {b b' : Bool} (e : b = b')
    (hc : l.get p = Sum.inl b) (hc' : l.get p = Sum.inl b') (a : F.X b) (a' : F.X b') (ha : HEq a a') :
    (F.toFrob.sum G M).placeMul l p (Sum.inl b) hc (pointInd (oldPoint F G M b a)) =
      (F.toFrob.sum G M).placeMul l p (Sum.inl b') hc' (pointInd (oldPoint F G M b' a')) := by
  subst e
  cases ha
  rfl

include G M in
/-- **The left multiplication of the frame with the pairs by the point at an old slot is the left multiplication
of the old frame by that point beside the identity of the pairs.** -/
theorem leftMulM_adjoined_slotPoint (k : Fin (O.n + 2)) (a : F.X (O.sort k)) :
    ∃ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y =
        besidePairs F O J eJ (leftMulM (F.frameMul O.sort) (slotPoint F O.sort k a)) ∧
      ∀ c : J → PositionPair F O, (rawAdjoinedMerge F O J eJ c)ᴴ *ᵥ y = slotPoint F O.sort k a := by
  set k' : Fin (O.n + 2 * Fintype.card J + 2) := ⟨k, by omega⟩ with hk'
  have hsort : adjoinedSort F O (Fintype.card J) k' = O.sort k := adjoinedSort_old F O _ k k.isLt k'.isLt
  have hu : (k' : ℕ) < (oldWord τ O.sort).length := by
    rw [sortWord_length]
    exact k.isLt
  have hc : (oldWord τ O.sort).get ⟨k', hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card J) k') :=
    (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) k).trans (congrArg Sum.inl hsort.symm)
  have hc0 : (oldWord τ O.sort).get ⟨k', hu⟩ = Sum.inl (O.sort k) :=
    sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) k
  set a' : F.X (adjoinedSort F O (Fintype.card J) k') := cast (congrArg F.X hsort.symm) a with ha'
  have hheq : HEq a' a := cast_heq _ _
  refine ⟨slotPoint F (adjoinedSort F O (Fintype.card J)) k' a', ?_, fun c => ?_⟩
  · rw [leftMulM_adjoined_old F G M O J eJ k' hu hc a', leftMulM_frameMul_slotPoint F G M O.sort k hu hc0 a,
      placeMul_old_heq F G M _ _ hsort hc hc0 a' a hheq]
  · rw [slotPoint_eq_tupSlotPoint, slotPoint_eq_tupSlotPoint]
    have hpt : (⟨adjoinedSort F O (Fintype.card J) k', a'⟩ : F.Pt) = ⟨O.sort k, a⟩ := Sigma.ext hsort hheq
    rw [hpt]
    exact rawAdjoinedMerge_adjoint_mulVec_point F O J eJ c k k.isLt ⟨O.sort k, a⟩

include G M in
/-- **The adjoint of the raw merge carries the left multiplication of the old frame beside the identity of the
pairs to the left multiplication of the old frame.** -/
theorem rawAdjoinedMerge_adjoint_leftMulM (c : J → PositionPair F O) (v : F.Tup O.sort → ℂ) :
    (rawAdjoinedMerge F O J eJ c)ᴴ * besidePairs F O J eJ (leftMulM (F.frameMul O.sort) v) =
      leftMulM (F.frameMul O.sort) v * (rawAdjoinedMerge F O J eJ c)ᴴ := by
  refine frame_induction F O.sort (fun v => (rawAdjoinedMerge F O J eJ c)ᴴ *
      besidePairs F O J eJ (leftMulM (F.frameMul O.sort) v) =
      leftMulM (F.frameMul O.sort) v * (rawAdjoinedMerge F O J eJ c)ᴴ) ?_ ?_ ?_ ?_ ?_ v
  · intro k a
    obtain ⟨y, hy, hm⟩ := leftMulM_adjoined_slotPoint F G M O J eJ k a
    rw [← hy, leftMulM_intertwine (rawAdjoinedMerge F O J eJ c)ᴴ _ _ (rawAdjoinedMerge_adjoint_mul_frameMul F O J eJ
        c) y,
      hm c]
  · simp only [leftMulM_frameUnit, besidePairs_one, Matrix.mul_one, Matrix.one_mul]
  · intro v w hv hw
    simp only [leftMulM_add, besidePairs_add, Matrix.mul_add, Matrix.add_mul, hv, hw]
  · intro t v hv
    simp only [leftMulM_smul, besidePairs_smul, Matrix.mul_smul, Matrix.smul_mul, hv]
  · intro v w hv hw
    rw [leftMulM_frameProd, besidePairs_mul, ← Matrix.mul_assoc, hv, Matrix.mul_assoc, hw, Matrix.mul_assoc]

include G M in
/-- **The adjoint of the merge of the pairs `J` commutes with the left multiplications of the old reference**:
`m_cᴴ (L_a ⊗ 1) = L_a m_cᴴ`. -/
theorem mergeCoord_adjoint_leftAction (c : J → PositionPair F O) (a : Matrix (Fin O.k) Unit ℂ) :
    (mergeCoord F O J eJ c)ᴴ * (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
        (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)) =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a * (mergeCoord F O J eJ c)ᴴ := by
  set ι := O.res.ι
  set Lv := leftMulM (F.frameMul O.sort) (ι *ᵥ Fine.colVec a) with hLv
  have hm : mergeCoord F O J eJ c = (adjoinedIota F O J eJ)ᴴ * rawAdjoinedMerge F O J eJ c * ι := by
    rw [mergeCoord, Matrix.mul_assoc, adjoinedMerge_mul_iota, ← Matrix.mul_assoc]
  have hL : frobeniusLeftAction (F.compMulOf O.sort ι) a = ιᴴ * Lv * ι :=
    Fine.leftAction_compMulOf ι a
  have hQ : Lv * (ι * ιᴴ) = ι * ιᴴ * Lv := Fine.frameLeft_regular_right O.res (ι *ᵥ Fine.colVec a)
  have hI : adjoinedIota F O J eJ * ((ιᴴ * Lv * ι) ⊗ₖ
      (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)) =
      besidePairs F O J eJ Lv * adjoinedIota F O J eJ := by
    have e1 : adjoinedIota F O J eJ * ((ιᴴ * Lv * ι) ⊗ₖ
        (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)) =
        ((ι ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)) * ((ιᴴ * Lv * ι) ⊗ₖ
          (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ))).submatrix
          (adjoinedTupEquivOf F O J eJ) id :=
      submatrix_id_mul_right _ _ _
    have e2 : besidePairs F O J eJ Lv * adjoinedIota F O J eJ =
        ((Lv ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)) *
          (ι ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ))).submatrix
          (adjoinedTupEquivOf F O J eJ) id :=
      Matrix.submatrix_mul_equiv _ _ _ _ _
    have hiso : ιᴴ * ι = 1 := O.res.iso
    have e3 : ι * (ιᴴ * Lv * ι) = Lv * ι := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hQ, Matrix.mul_assoc Lv, Matrix.mul_assoc ι, hiso,
        Matrix.mul_one]
    rw [e1, e2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, e3]
  have hreg : (rawAdjoinedMerge F O J eJ c)ᴴ * (adjoinedIota F O J eJ * (adjoinedIota F O J eJ)ᴴ) =
      (ι * ιᴴ) * (rawAdjoinedMerge F O J eJ c)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg conjTranspose (rawAdjoinedMerge_regular F O J eJ c)
  have hR := rawAdjoinedMerge_adjoint_leftMulM F G M O J eJ c (ι *ᵥ Fine.colVec a)
  rw [← hLv] at hR
  rw [hm, hL, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc ιᴴ * ((rawAdjoinedMerge F O J eJ c)ᴴ * adjoinedIota F O J eJ) * ((ιᴴ * Lv * ι) ⊗ₖ
        (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ))
      = ιᴴ * ((rawAdjoinedMerge F O J eJ c)ᴴ * besidePairs F O J eJ Lv) * adjoinedIota F O J eJ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hI]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * Lv * ((rawAdjoinedMerge F O J eJ c)ᴴ * adjoinedIota F O J eJ) := by
        rw [hR]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * Lv * ((rawAdjoinedMerge F O J eJ c)ᴴ * (adjoinedIota F O J eJ * (adjoinedIota F O J eJ)ᴴ) *
          adjoinedIota F O J eJ) := by
        rw [Matrix.mul_assoc _ (adjoinedIota F O J eJ * _), Matrix.mul_assoc (adjoinedIota F O J eJ),
          adjoinedIota_iso, Matrix.mul_one]
    _ = ιᴴ * (Lv * (ι * ιᴴ)) * ((rawAdjoinedMerge F O J eJ c)ᴴ * adjoinedIota F O J eJ) := by
        rw [hreg]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * Lv * ι * (ιᴴ * ((rawAdjoinedMerge F O J eJ c)ᴴ * adjoinedIota F O J eJ)) := by
        simp only [Matrix.mul_assoc]

include G M in
/-- **The adjoint of the merge of `p` numbered pairs commutes with the left multiplications of the old reference**:
`m_cᴴ (L_a ⊗ 1) = L_a m_cᴴ`. -/
theorem mergeCoordOn_adjoint_leftAction (p : ℕ) (c : Fin p → PositionPair F O) (a : Matrix (Fin O.k) Unit ℂ) :
    (mergeCoordOn F O p c)ᴴ * (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
        (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) =
      frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a * (mergeCoordOn F O p c)ᴴ := by
  set L := frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a
  have key : ∀ c'' : Fin (Fintype.card (Fin p)) → PositionPair F O,
      (mergeCoordOn F O (Fintype.card (Fin p)) c'')ᴴ * (L ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin p)) →
        F.X false × F.X true) (Fin (Fintype.card (Fin p)) → F.X false × F.X true) ℂ)) =
      L * (mergeCoordOn F O (Fintype.card (Fin p)) c'')ᴴ := by
    intro c''
    set e := Fintype.equivFin (Fin p)
    set σ : (Fin p → F.X false × F.X true) ≃ (Fin (Fintype.card (Fin p)) → F.X false × F.X true) :=
      e.arrowCongr (Equiv.refl _)
    have H := mergeCoord_adjoint_leftAction F G M O (Fin p) e (c'' ∘ e) a
    have hc : (c'' ∘ e) ∘ e.symm = c'' := by
      funext i
      simp
    rw [mergeCoord_eq, hc, Matrix.conjTranspose_submatrix] at H
    set τ' := (Equiv.refl (Fin O.k)).prodCongr σ with hτ'
    set A := (mergeCoordOn F O (Fintype.card (Fin p)) c'')ᴴ
    have hK : (L ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) =
        (L ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin p)) → F.X false × F.X true)
          (Fin (Fintype.card (Fin p)) → F.X false × F.X true) ℂ)).submatrix τ' τ' := by
      ext ⟨i, f⟩ ⟨j, g⟩
      simp [τ', kroneckerMap_apply, Matrix.one_apply, σ.injective.eq_iff]
    have hl : A.submatrix id τ' * (L ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true)
        (Fin p → F.X false × F.X true) ℂ)) =
        (A * (L ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin p)) → F.X false × F.X true)
          (Fin (Fintype.card (Fin p)) → F.X false × F.X true) ℂ))).submatrix id τ' := by
      rw [hK]
      exact Matrix.submatrix_mul_equiv _ _ _ _ _
    have hr : L * A.submatrix id τ' = (L * A).submatrix id τ' := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [hl, hr] at H
    ext i j
    have h1 := congrFun (congrFun H i) (τ'.symm j)
    simp only [Matrix.submatrix_apply, id, Equiv.apply_symm_apply] at h1
    exact h1
  have h := Fintype.card_fin p
  generalize Fintype.card (Fin p) = q at key h
  subst h
  exact key c

end MergeLeft

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
