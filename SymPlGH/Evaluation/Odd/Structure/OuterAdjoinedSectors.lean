module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPairs
public import SymPlGH.Evaluation.Frames.FusedSlotCopySorts

/-!
# The frame with adjoined pairs in the fused frame (Section 13, Lemma 15.17)

Section 13 (the frame on `sort` is the sector of the fused frame), Lemma 15.17
(independent products and identified slots).

For a code family `F` on two sorts and an outer opening `O` with `p` adjoined pairs (`adjoinedSort O p`), the fused
cable of `O.n + 2 * p + 2` wires splits into the `O.n + 2` old wires and the `2 p` wires of the pairs (`splitCable`):

* `pairSorts p`, `pairCable p`: the sorts and the points of the pairs on their wires, pair `j` on the wires `2 j`
  (sort `false`) and `2 j + 1` (sort `true`); `pairCable` is injective;
* `splitCable_adjoinedSort`: the sorts split into `O.sort` and `pairSorts p`;
* `splitCable_sectorEmb_adjoined`: the fused tuple of a tuple of the frame splits into the fused old tuple and the
  points of the pairs, as `adjoinedTupEquiv` splits it;
* `sectorMat_localize_adjoined`: on the sector, an operator on the old wires is its reading on the sector of `O.sort`
  beside the identity on the pairs;
* `localize_castLE_sortProjection`: an operator on the first wires commuting with their sort projection commutes with
  the sort projection of the cable;
* `adjoinedIotaOn O p`: the coordinates `O.res.ι ⊗ 1` of the frame with `p` pairs (`adjoinedIota` with the pairs
  numbered, `adjoinedIota_eq`), and in the fused frame `fusedAdjoinedIota O p`, an isometry
  (`fusedAdjoinedIota_iso`) with range the sort projection of `adjoinedSort O p` times the regular projection of the
  old wires (`fusedAdjoinedIota_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition CodeFamilyTuples
open scoped Kronecker

variable (F : CodeFamily Bool)

/-- **The sorts of `p` pairs on their wires**: `false` on the even wires, `true` on the odd wires. -/
def pairSorts (p : ℕ) : Fin (2 * p) → Bool := fun k => decide (k.val % 2 = 1)

/-- **The points of `p` pairs on their `2 p` wires**: the point of sort `false` of pair `j` on the wire `2 j`, its
point of sort `true` on the wire `2 j + 1`. -/
def pairCable (p : ℕ) (f : Fin p → F.X false × F.X true) : Fin (2 * p) → F.Pt := fun k =>
  if k.val % 2 = 0 then ⟨false, (f ⟨k.val / 2, by omega⟩).1⟩ else ⟨true, (f ⟨k.val / 2, by omega⟩).2⟩

/-- The pair cable map is injective. -/
theorem pairCable_injective (p : ℕ) : Function.Injective (pairCable F p) := by
  intro f f' h
  funext j
  have h0 := congrFun h ⟨2 * j.val, by omega⟩
  have h1 := congrFun h ⟨2 * j.val + 1, by omega⟩
  have e0 : (2 * j.val) % 2 = 0 := by omega
  have e1 : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
  have q0 : (⟨2 * j.val / 2, by omega⟩ : Fin p) = j := Fin.ext (by simp only; omega)
  have q1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin p) = j := Fin.ext (by simp only; omega)
  simp only [pairCable, e0, e1, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, q0, q1] at h0 h1
  exact Prod.ext h0 h1

/-- **The sorts of the frame with `p` pairs split** into the old sorts and the sorts of the pairs. -/
theorem splitCable_adjoinedSort (O : OuterOpening F) (p : ℕ) :
    splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (adjoinedSort F O p) = (O.sort, pairSorts p) := by
  induction p with
  | zero => exact Prod.ext (funext fun i => rfl) (funext fun j => (Nat.not_lt_zero _ j.isLt).elim)
  | succ p ih =>
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · change Fin.append (adjoinedSort F O p) ![false, true] (Fin.castAdd 2 ⟨i, by omega⟩) = O.sort i
      rw [Fin.append_left]
      exact congrFun (congrArg Prod.fst ih) i
    · by_cases hk : k.val < 2 * p
      · change Fin.append (adjoinedSort F O p) ![false, true] (Fin.castAdd 2 ⟨O.n + 2 + k, by omega⟩) =
          pairSorts (p + 1) k
        rw [Fin.append_left]
        exact congrFun (congrArg Prod.snd ih) ⟨k, hk⟩
      · have hk' : (⟨O.n + 2 + k, by omega⟩ : Fin (O.n + 2 * p + 2 + 2)) =
            Fin.natAdd (O.n + 2 * p + 2) ⟨k.val - 2 * p, by omega⟩ := Fin.ext (by simp only [Fin.natAdd]; omega)
        change Fin.append (adjoinedSort F O p) ![false, true] ⟨O.n + 2 + k, by omega⟩ = pairSorts (p + 1) k
        rw [hk', Fin.append_right]
        rcases (by omega : k.val = 2 * p ∨ k.val = 2 * p + 1) with h | h
        · have h0 : (⟨k.val - 2 * p, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [h0, Matrix.cons_val_zero]
          exact (decide_eq_false (by omega)).symm
        · have h1 : (⟨k.val - 2 * p, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
          rw [h1, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact (decide_eq_true (by omega)).symm

/-- **The fused tuple of a tuple of the frame with `p` pairs splits** into the fused old tuple and the points of the
pairs, as `adjoinedTupEquiv` splits the tuple. -/
theorem splitCable_sectorEmb_adjoined (O : OuterOpening F) (p : ℕ) (t : F.Tup (adjoinedSort F O p)) :
    splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (F.sectorEmb (adjoinedSort F O p) t) =
      (F.sectorEmb O.sort (adjoinedTupEquiv F O p t).1, pairCable F p (adjoinedTupEquiv F O p t).2) := by
  induction p with
  | zero => exact Prod.ext (funext fun i => rfl) (funext fun j => (Nat.not_lt_zero _ j.isLt).elim)
  | succ p ih =>
    have key : adjoinedTupEquiv F O (p + 1) t =
        ((adjoinedTupEquiv F O p (tupAppendEquiv F (adjoinedSort F O p) ![false, true] t).1).1,
          Fin.snoc (adjoinedTupEquiv F O p (tupAppendEquiv F (adjoinedSort F O p) ![false, true] t).1).2
            (pairTupEquiv' F (tupAppendEquiv F (adjoinedSort F O p) ![false, true] t).2)) := rfl
    have ih₁ := ih (tupAppendEquiv F (adjoinedSort F O p) ![false, true] t).1
    rw [key]
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · rw [← congrFun (congrArg Prod.fst ih₁) i]
      change (⟨Fin.append (adjoinedSort F O p) ![false, true] (Fin.castAdd 2 ⟨i, by omega⟩),
          t (Fin.castAdd 2 ⟨i, by omega⟩)⟩ : F.Pt) =
        ⟨adjoinedSort F O p ⟨i, by omega⟩, cast (congrArg F.X (Fin.append_left (adjoinedSort F O p) ![false, true]
          ⟨i, by omega⟩)) (t (Fin.castAdd 2 ⟨i, by omega⟩))⟩
      exact Sigma.ext (Fin.append_left _ _ _) (cast_heq _ _).symm
    · by_cases hk : k.val < 2 * p
      · have step := congrFun (congrArg Prod.snd ih₁) ⟨k, hk⟩
        have lhs : (splitCable (O.n + 2) (2 * (p + 1)) (O.n + 2 * (p + 1) + 2) (by omega)
            (F.sectorEmb (adjoinedSort F O (p + 1)) t)).2 k =
            (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega)
              (F.sectorEmb (adjoinedSort F O p) (tupAppendEquiv F (adjoinedSort F O p) ![false, true] t).1)).2
              ⟨k, hk⟩ := by
          change (⟨Fin.append (adjoinedSort F O p) ![false, true] (Fin.castAdd 2 ⟨O.n + 2 + k, by omega⟩),
              t (Fin.castAdd 2 ⟨O.n + 2 + k, by omega⟩)⟩ : F.Pt) =
            ⟨adjoinedSort F O p ⟨O.n + 2 + k, by omega⟩, cast (congrArg F.X (Fin.append_left
              (adjoinedSort F O p) ![false, true] ⟨O.n + 2 + k, by omega⟩)) (t (Fin.castAdd 2 ⟨O.n + 2 + k, by omega⟩))⟩
          exact Sigma.ext (Fin.append_left _ _ _) (cast_heq _ _).symm
        rw [lhs, step]
        have e : (⟨k.val / 2, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨k.val / 2, by omega⟩ := rfl
        simp only [pairCable, e, Fin.snoc_castSucc]
      · have hk' : (⟨O.n + 2 + k, by omega⟩ : Fin (O.n + 2 * p + 2 + 2)) =
            Fin.natAdd (O.n + 2 * p + 2) ⟨k.val - 2 * p, by omega⟩ := Fin.ext (by simp only [Fin.natAdd]; omega)
        have hl : (⟨k.val / 2, by omega⟩ : Fin (p + 1)) = Fin.last p := Fin.ext (by simp only [Fin.val_last]; omega)
        change (⟨Fin.append (adjoinedSort F O p) ![false, true] ⟨O.n + 2 + k, by omega⟩, t ⟨O.n + 2 + k, by omega⟩⟩ :
          F.Pt) = _
        rw [show (⟨Fin.append (adjoinedSort F O p) ![false, true] ⟨O.n + 2 + k, by omega⟩,
            t ⟨O.n + 2 + k, by omega⟩⟩ : F.Pt) =
            ⟨Fin.append (adjoinedSort F O p) ![false, true] (Fin.natAdd (O.n + 2 * p + 2) ⟨k.val - 2 * p, by omega⟩),
              t (Fin.natAdd (O.n + 2 * p + 2) ⟨k.val - 2 * p, by omega⟩)⟩ from by rw [hk']]
        simp only [pairCable, hl, Fin.snoc_last]
        rcases (by omega : k.val = 2 * p ∨ k.val = 2 * p + 1) with h | h
        · have h0 : (⟨k.val - 2 * p, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          simp only [show k.val % 2 = 0 by omega, ↓reduceIte]
          rw [h0]
          exact Sigma.ext (Fin.append_right (adjoinedSort F O p) ![false, true] 0) (cast_heq _ _).symm
        · have h1 : (⟨k.val - 2 * p, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
          simp only [show ¬ (k.val % 2 = 0) by omega, ↓reduceIte]
          rw [h1]
          exact Sigma.ext (Fin.append_right (adjoinedSort F O p) ![false, true] 1) (cast_heq _ _).symm

/-- **On the sector of the frame with `p` pairs, an operator on the old wires** is its reading on the sector of
`O.sort` beside the identity on the pairs. -/
theorem sectorMat_localize_adjoined (O : OuterOpening F) (p : ℕ)
    (X : Matrix (Fin (O.n + 2) → F.Pt) (Fin (O.n + 2) → F.Pt) ℂ) :
    (F.sectorMat (adjoinedSort F O p))ᴴ * localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) X *
        F.sectorMat (adjoinedSort F O p) =
      (((F.sectorMat O.sort)ᴴ * X * F.sectorMat O.sort) ⊗ₖ
        (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)).submatrix
        (adjoinedTupEquiv F O p) (adjoinedTupEquiv F O p) := by
  have read {N : ℕ} (s : Fin N → Bool) (A : Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ) (x y : F.Tup s) :
      ((F.sectorMat s)ᴴ * A * F.sectorMat s) x y = A (F.sectorEmb s x) (F.sectorEmb s y) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, CodeFamily.sectorMat, of_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ext t t'
  rw [read, localizeMatrix_castLE_apply (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega),
    splitCable_sectorEmb_adjoined, splitCable_sectorEmb_adjoined, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    read, Matrix.one_apply]
  simp only [(pairCable_injective F p).eq_iff]

/-- **An operator on the first wires commuting with their sort projection** commutes with the sort projection of the
cable. -/
theorem localize_castLE_sortProjection (a w N : ℕ) (h : a + w = N) (X : Matrix (Fin a → F.Pt) (Fin a → F.Pt) ℂ)
    (v : Fin N → Bool) (hX : X * F.sortProjection (splitCable a w N h v).1 =
      F.sortProjection (splitCable a w N h v).1 * X) :
    localizeMatrix (Fin.castLEEmb (by omega : a ≤ N)) X * F.sortProjection v =
      F.sortProjection v * localizeMatrix (Fin.castLEEmb (by omega : a ≤ N)) X := by
  rw [localizeMatrix_castLE_eq w h, F.sortProjection_splitCable a w N h v]
  unfold withSpectators
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hX, Matrix.one_mul, Matrix.mul_one]

/-- **The coordinates of the frame with `p` numbered pairs**: the regular coordinates `O.res.ι` of the old slots
beside all the points of the pairs. -/
def adjoinedIotaOn (O : OuterOpening F) (p : ℕ) :
    Matrix (F.Tup (adjoinedSort F O p)) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ :=
  (O.res.ι ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)).submatrix
    (adjoinedTupEquiv F O p) id

/-- **The coordinates of the frame with the pairs `J` are those of the numbered pairs**, the pairs numbered by
`e`. -/
theorem adjoinedIota_eq (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) :
    adjoinedIota F O J e = (adjoinedIotaOn F O (Fintype.card J)).submatrix id
      ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _))) := by
  have hsymm : (e.symm.arrowCongr (Equiv.refl (F.X false × F.X true))).symm =
      e.arrowCongr (Equiv.refl _) := by
    rw [Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.refl_symm]
  ext t ⟨k, g⟩
  simp only [adjoinedIota, adjoinedIotaOn, adjoinedTupEquivOf, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id, Matrix.one_apply, ← hsymm,
    Equiv.eq_symm_apply]

/-- **The coordinates of the frame with `p` pairs in the fused frame.** -/
def fusedAdjoinedIota (O : OuterOpening F) (p : ℕ) :
    Matrix (Fin (O.n + 2 * p + 2) → F.Pt) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ :=
  F.sectorMat (adjoinedSort F O p) * adjoinedIotaOn F O p

/-- The inclusion of the frame with adjoined pairs is an isometry. -/
theorem adjoinedIotaOn_iso (O : OuterOpening F) (p : ℕ) : (adjoinedIotaOn F O p)ᴴ * adjoinedIotaOn F O p = 1 := by
  unfold adjoinedIotaOn
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (adjoinedTupEquiv F O p),
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, O.res.iso, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.submatrix_id_id]

/-- The coordinates of the frame with `p` pairs are an isometry into the fused frame. -/
theorem fusedAdjoinedIota_iso (O : OuterOpening F) (p : ℕ) :
    (fusedAdjoinedIota F O p)ᴴ * fusedAdjoinedIota F O p = 1 := by
  unfold fusedAdjoinedIota
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.sectorMat _)ᴴ, F.sectorMat_iso,
    Matrix.one_mul, adjoinedIotaOn_iso]

/-- **The range of the coordinates of the frame with `p` pairs** is the sector of `adjoinedSort O p` in the regular
summand of the old wires. -/
theorem fusedAdjoinedIota_range (O : OuterOpening F) (p : ℕ) :
    fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ =
      F.sortProjection (adjoinedSort F O p) *
        localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) (F.fQ O.n) := by
  have range' : adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ =
      (F.sectorMat (adjoinedSort F O p))ᴴ *
        localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) (F.fQ O.n) *
          F.sectorMat (adjoinedSort F O p) := by
    rw [sectorMat_localize_adjoined]
    unfold adjoinedIotaOn
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, O.res.range,
      Matrix.one_mul]
    rfl
  have comm := localize_castLE_sortProjection F (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (F.fQ O.n)
    (adjoinedSort F O p) (by rw [splitCable_adjoinedSort]; exact F.fusedRegular_sortProjection O.n O.sort)
  unfold fusedAdjoinedIota
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (adjoinedIotaOn F O p), range']
  simp only [← Matrix.mul_assoc]
  rw [F.sectorMat_range, Matrix.mul_assoc _ (F.sectorMat _), F.sectorMat_range, Matrix.mul_assoc, comm,
    ← Matrix.mul_assoc, F.sortProjection_idem]

end SymPlGH.Evaluation.Odd
