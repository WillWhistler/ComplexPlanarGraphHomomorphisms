module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit
public import SymPlGH.Evaluation.Odd.Structure.OuterStepSpectators
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeZero

/-!
# The merges of the pairs in the sorted numbering split into the merges of the two parts (Lemma 15.17)

Lemma 15.17 (with several independent pairs the merges are made one pair at a time; the
other slots are passed literally).

For `p = pB + pD` pairs the merge at the position pairs `c` is the merge of the last `pD` pairs followed by the merge
of the first `pB` pairs beside the identity on the points of the last pairs (the later pairs are spectators of every
step merge, `stepCoord_eq_spectators`):

* `mergeCoordOn_congr`: the merges along an equality of the numbers of pairs;
* `mergeCoordOn_add_apply`: **the merge of `pB + pD` pairs, entrywise, is the sum over the old coordinates of the
  merge of the first `pB` pairs times the merge of the last `pD` pairs**;
* `mergeCoord_sorted_apply`, `mergeCoord_sorted`: for a type of pairs `J` numbered with the pairs of `P` first
  (`sortedEnum P`), the merge of `J` read through `sortedColEquiv` is `(m_(c|P) ⊗ 1) m_(c|¬P)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- The merges along an equality of the numbers of pairs, entrywise. -/
theorem mergeCoordOn_congr {p p' : ℕ} (h : p = p') (c : Fin p → PositionPair F O) (c' : Fin p' → PositionPair F O)
    (hc : ∀ i, c i = c' (Fin.cast h i)) (a : Fin O.k) (f : Fin p → F.X false × F.X true)
    (f' : Fin p' → F.X false × F.X true) (hf : ∀ i, f i = f' (Fin.cast h i)) (b : Fin O.k) :
    mergeCoordOn F O p c (a, f) b = mergeCoordOn F O p' c' (a, f') b := by
  subst h
  have e1 : c = c' := funext fun i => hc i
  have e2 : f = f' := funext fun i => hf i
  rw [e1, e2]

/-- **The merge of `pB + pD` pairs is the merge of the last `pD` pairs followed by that of the first `pB` pairs**,
entrywise: `m_c (a, f) b = Σ_a' m_(c|first) (a, f|first) a' · m_(c|last) (a', f|last) b`. -/
theorem mergeCoordOn_add_apply (pB : ℕ) : ∀ {p pD : ℕ} (hp : p = pB + pD) (c : Fin p → PositionPair F O)
    (a : Fin O.k) (f : Fin p → F.X false × F.X true) (b : Fin O.k),
    mergeCoordOn F O p c (a, f) b =
      ∑ a' : Fin O.k, mergeCoordOn F O pB (fun i => c (Fin.cast hp.symm (Fin.castAdd pD i)))
          (a, fun i => f (Fin.cast hp.symm (Fin.castAdd pD i))) a' *
        mergeCoordOn F O pD (fun j => c (Fin.cast hp.symm (Fin.natAdd pB j)))
          (a', fun j => f (Fin.cast hp.symm (Fin.natAdd pB j))) b := by
  induction pB with
  | zero =>
    intro p pD hp c a f b
    simp only [mergeCoordOn_zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine mergeCoordOn_congr F O (p' := pD) (by omega) _ _ (fun i => congrArg c (Fin.ext ?_)) a _ _
      (fun i => congrArg f (Fin.ext ?_)) b
    · simp
    · simp
  | succ pB ih =>
    intro p pD hp c a f b
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨pB + pD, by omega⟩
    have hq : q = pB + pD := by omega
    rw [mergeCoordOn_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [stepCoord_apply_spectators, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp only [ih hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [mergeCoordOn_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [stepCoord_apply_spectators, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    have e0 : c 0 = c (Fin.cast hp.symm (Fin.castAdd pD 0)) := congrArg c (Fin.ext (by simp))
    have f0 : f 0 = f (Fin.cast hp.symm (Fin.castAdd pD 0)) := congrArg f (Fin.ext (by simp))
    have eB : (fun i : Fin pB => (fun j : Fin q => c j.succ) (Fin.cast hq.symm (Fin.castAdd pD i))) =
        fun i => c (Fin.cast hp.symm (Fin.castAdd pD i.succ)) :=
      funext fun i => congrArg c (Fin.ext (by simp))
    have fB : (fun i : Fin pB => Fin.tail f (Fin.cast hq.symm (Fin.castAdd pD i))) =
        Fin.tail fun i => f (Fin.cast hp.symm (Fin.castAdd pD i)) :=
      funext fun i => congrArg f (Fin.ext (by simp))
    have eD : (fun j : Fin pD => (fun j : Fin q => c j.succ) (Fin.cast hq.symm (Fin.natAdd pB j))) =
        fun j => c (Fin.cast hp.symm (Fin.natAdd (pB + 1) j)) :=
      funext fun j => congrArg c (Fin.ext (by simp; omega))
    have fD : (fun j : Fin pD => Fin.tail f (Fin.cast hq.symm (Fin.natAdd pB j))) =
        fun j => f (Fin.cast hp.symm (Fin.natAdd (pB + 1) j)) :=
      funext fun j => congrArg f (Fin.ext (by simp; omega))
    rw [eB, fB, eD, fD, ← e0, ← f0, mul_assoc]

section Sorted

variable {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop) [DecidablePred P]

/-- The sorted numbering sends the `i`-th index of the first block to the `i`-th element satisfying `P`. -/
theorem sortedEnum_symm_castAdd (i : Fin (Fintype.card {a // P a})) :
    (sortedEnum P).symm (Fin.cast (card_sorted_add P) (Fin.castAdd _ i)) =
      ((Fintype.equivFin {a // P a}).symm i).val := by
  apply (sortedEnum P).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [sortedEnum_val_pos P _ ((Fintype.equivFin {a // P a}).symm i).2]
  simp

/-- The sorted numbering sends the `j`-th index of the second block to the `j`-th element not satisfying `P`. -/
theorem sortedEnum_symm_natAdd (j : Fin (Fintype.card {a // ¬ P a})) :
    (sortedEnum P).symm (Fin.cast (card_sorted_add P) (Fin.natAdd _ j)) =
      ((Fintype.equivFin {a // ¬ P a}).symm j).val := by
  apply (sortedEnum P).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [sortedEnum_val_neg P _ ((Fintype.equivFin {a // ¬ P a}).symm j).2]
  simp

/-- **The merge of the pairs `J` in the sorted numbering**, entrywise: the sum over the old coordinates of the merge of
the pairs of `P` times the merge of the other pairs. -/
theorem mergeCoord_sorted_apply (c : J → PositionPair F O) (a : Fin O.k) (f : J → F.X false × F.X true)
    (b : Fin O.k) :
    mergeCoord F O J (sortedEnum P) c (a, f) b =
      ∑ a' : Fin O.k, mergeCoord F O {a // P a} (Fintype.equivFin _) (fun x => c x.1) (a, fun x => f x.1) a' *
        mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) (fun x => c x.1) (a', fun x => f x.1) b := by
  simp only [mergeCoord_eq, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id]
  rw [mergeCoordOn_add_apply F O (Fintype.card {a // P a}) (card_sorted_add P).symm]
  refine Finset.sum_congr rfl fun a' _ => congrArg₂ (· * ·)
    (mergeCoordOn_congr F O rfl _ _ (fun i => ?_) _ _ _ (fun i => ?_) _)
    (mergeCoordOn_congr F O rfl _ _ (fun j => ?_) _ _ _ (fun j => ?_) _)
  · simp only [Fin.cast_eq_self, Function.comp_apply]
    exact congrArg c (sortedEnum_symm_castAdd P i)
  · simp only [Fin.cast_eq_self, Equiv.arrowCongr_apply]
    exact congrArg f (sortedEnum_symm_castAdd P i)
  · simp only [Fin.cast_eq_self, Function.comp_apply]
    exact congrArg c (sortedEnum_symm_natAdd P j)
  · simp only [Fin.cast_eq_self, Equiv.arrowCongr_apply]
    exact congrArg f (sortedEnum_symm_natAdd P j)

/-- **The merge of the pairs `J` in the sorted numbering** is the merge of the pairs outside `P` followed by the merge
of the pairs of `P` beside the identity on the points of the other pairs: `m_c = (m_(c|P) ⊗ 1) m_(c|¬P)`, read
through `sortedColEquiv`. -/
theorem mergeCoord_sorted (c : J → PositionPair F O) :
    (mergeCoord F O J (sortedEnum P) c).submatrix (sortedColEquiv P (F.X false × F.X true) O.k).symm id =
      (mergeCoord F O {a // P a} (Fintype.equivFin _) (fun x => c x.1) ⊗ₖ
          (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)) *
        mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) (fun x => c x.1) := by
  ext ⟨⟨a, g⟩, h⟩ b
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, id]
  rw [mergeCoord_sorted_apply]
  refine Finset.sum_congr rfl fun a' _ => ?_
  congr 3
  · funext x
    simp [sortedColEquiv, x.2]
  · funext x
    simp [sortedColEquiv, x.2]


/-! ### Partial merges of a cable over the pairs outside `P` -/

variable {W Y Xh : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype Xh] [DecidableEq Xh]

/-- The position pairs of `J` from those of the pairs of `P` and of the other pairs. -/
def sortedJoin (cB : {a // P a} → PositionPair F O) (cD : {a // ¬ P a} → PositionPair F O) :
    J → PositionPair F O :=
  fun a => if h : P a then cB ⟨a, h⟩ else cD ⟨a, h⟩

/-- The coordinates of the frame with the pairs of `P` beside the points of the other pairs and two words, as those of
the frame with all the pairs `J` beside the two words. -/
def sortedCableEquiv (W Y : Type) :
    (Fin O.k × ({a // P a} → F.X false × F.X true)) × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ≃
      (Fin O.k × (J → F.X false × F.X true)) × (W × Y) :=
  ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ W Y)).trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((sortedColEquiv P (F.X false × F.X true) O.k).symm.prodCongr (Equiv.refl _)))

/-- The old coordinates beside the points of the pairs outside `P` and two words, regrouped. -/
def sortedTailWordEquiv (W Y : Type) :
    Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ≃
      (Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) × (W × Y) :=
  ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ W Y)).trans (Equiv.prodAssoc _ _ _).symm

/-- **The merge of the pairs outside `P` at `cD`**, beside two words, with the points of those pairs in the word. -/
def sortedTailMerge (W Y : Type) [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    (cD : {a // ¬ P a} → PositionPair F O) :
    Matrix (Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)) (Fin O.k × (W × Y)) ℂ :=
  (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)).submatrix
    (sortedTailWordEquiv F O P W Y) id

/-- **The partial merge at `cB` of copies of a cable**: the copies at the position pairs `(cB, cD)` merged back over
the pairs outside `P`, `Σ_(cD) ((m_(cD) ⊗ 1) ⊗ 1) Old_(cB, cD) (1 ⊗ (m_(cD) ⊗ 1))ᴴ`. -/
def sortedCopy (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (cB : {a // P a} → PositionPair F O) :
    Matrix ((Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)) × Xh)
      (Xh × (Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y))) ℂ :=
  ∑ cD, (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old (sortedJoin F O P cB cD) *
    ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)ᴴ
/-- A finite sum of matrices tensored with an identity is the sum tensored with the identity. -/
theorem mergeSum_kron_one {ι A B Z : Type} [Fintype Z] [DecidableEq Z] (s : Finset ι) (M : ι → Matrix A B ℂ) :
    ∑ i ∈ s, (M i ⊗ₖ (1 : Matrix Z Z ℂ)) = (∑ i ∈ s, M i) ⊗ₖ (1 : Matrix Z Z ℂ) := by
  ext ⟨a, z⟩ ⟨b, z'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- An identity tensored with a finite sum of matrices is the sum of the tensor products. -/
theorem one_kron_mergeSum {ι A B Z : Type} [Fintype Z] [DecidableEq Z] (s : Finset ι) (M : ι → Matrix A B ℂ) :
    ∑ i ∈ s, ((1 : Matrix Z Z ℂ) ⊗ₖ M i) = (1 : Matrix Z Z ℂ) ⊗ₖ ∑ i ∈ s, M i := by
  ext ⟨z, a⟩ ⟨z', b⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- The merges of the pairs of `P` beside the identity, after the merge of the other pairs, are the merges of all the
pairs `J`, read through `sortedCableEquiv`. -/
theorem mergeCoord_kron_sortedTailMerge (cB : {a // P a} → PositionPair F O) (cD : {a // ¬ P a} → PositionPair F O) :
    (mergeCoord F O {a // P a} (Fintype.equivFin _) cB ⊗ₖ
        (1 : Matrix ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)
          ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ℂ)) * sortedTailMerge F O P W Y cD =
      (mergeCoord F O J (sortedEnum P) (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)).submatrix
        (sortedCableEquiv F O P W Y) id := by
  ext ⟨kb, ⟨d, w⟩, y⟩ ⟨a, w', y'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [sortedTailMerge, sortedTailWordEquiv, sortedCableEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id]
  rw [mergeCoord_sorted_apply]
  have e1 : (fun x : {a // P a} => sortedJoin F O P cB cD x.1) = cB := funext fun x => by simp [sortedJoin, x.2]
  have e2 : (fun x : {a // ¬ P a} => sortedJoin F O P cB cD x.1) = cD := funext fun x => by simp [sortedJoin, x.2]
  have e3 : (fun x : {a // P a} => ((sortedColEquiv P (F.X false × F.X true) O.k).symm (kb, d)).2 x.1) = kb.2 :=
    funext fun x => by simp [sortedColEquiv, x.2]
  have e4 : (fun x : {a // ¬ P a} => ((sortedColEquiv P (F.X false × F.X true) O.k).symm (kb, d)).2 x.1) = d :=
    funext fun x => by simp [sortedColEquiv, x.2]
  have e5 : ((sortedColEquiv P (F.X false × F.X true) O.k).symm (kb, d)).1 = kb.1 := rfl
  rw [e1, e2, e3, e4, e5, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Prod.mk.eta, mul_assoc]

/-- The ranges of the merges of the pairs outside `P` sum to the identity. -/
theorem sortedTailMerge_sum :
    ∑ cD : {a // ¬ P a} → PositionPair F O, sortedTailMerge F O P W Y cD * (sortedTailMerge F O P W Y cD)ᴴ =
      (1 : Matrix (Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y))
        (Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)) ℂ) := by
  have h := mergeCoord_sum F O {a // ¬ P a} (Fintype.equivFin _)
  have term : ∀ cD, sortedTailMerge F O P W Y cD * (sortedTailMerge F O P W Y cD)ᴴ =
      ((mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD * (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD)ᴴ)
        ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)).submatrix (sortedTailWordEquiv F O P W Y)
          (sortedTailWordEquiv F O P W Y) := by
    intro cD
    unfold sortedTailMerge
    rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  simp only [term]
  rw [← submatrix_finsetSum, mergeSum_kron_one, h, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **A cable carrying the merges of all the pairs to copies carries the merges of the pairs of `P` to the partial
merges of the copies** (Lemma 15.17 at the bundle pairs): read with the points of the other pairs in the
word (`sortedCableEquiv`), `Old′ (1 ⊗ (m_(cB) ⊗ 1)) = ((m_(cB) ⊗ 1) ⊗ 1) Old_(cB)`, `Old_(cB)` the partial merge
`sortedCopy Old cB`. -/
theorem sortedCable_merge
    (Old' : Matrix (((Fin O.k × (J → F.X false × F.X true)) × (W × Y)) × Xh)
      (Xh × ((Fin O.k × (J → F.X false × F.X true)) × (W × Y))) ℂ)
    (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (merge : ∀ c : J → PositionPair F O,
      Old' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ (mergeCoord F O J (sortedEnum P) c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ))) =
        ((mergeCoord F O J (sortedEnum P) c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old c)
    (cB : {a // P a} → PositionPair F O) :
    Old'.submatrix ((sortedCableEquiv F O P W Y).prodCongr (Equiv.refl Xh))
        ((Equiv.refl Xh).prodCongr (sortedCableEquiv F O P W Y)) *
        ((1 : Matrix Xh Xh ℂ) ⊗ₖ (mergeCoord F O {a // P a} (Fintype.equivFin _) cB ⊗ₖ
          (1 : Matrix ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)
            ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ℂ))) =
      ((mergeCoord F O {a // P a} (Fintype.equivFin _) cB ⊗ₖ
          (1 : Matrix ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)
            ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ℂ)) ⊗ₖ (1 : Matrix Xh Xh ℂ)) *
        sortedCopy F O P Old cB := by
  set mB := mergeCoord F O {a // P a} (Fintype.equivFin _) cB ⊗ₖ
    (1 : Matrix ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)
      ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ℂ) with hmB
  set T := sortedTailMerge F O P W Y with hT
  set σ := sortedCableEquiv F O P W Y with hσ
  have hone : ((1 : Matrix Xh Xh ℂ) ⊗ₖ mB) =
      ∑ cD : {a // ¬ P a} → PositionPair F O,
        ((1 : Matrix Xh Xh ℂ) ⊗ₖ (mB * T cD)) * ((1 : Matrix Xh Xh ℂ) ⊗ₖ T cD)ᴴ := by
    rw [eq_comm]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [one_kron_mergeSum, ← Matrix.mul_sum, sortedTailMerge_sum, Matrix.mul_one]
  have hterm : ∀ cD, Old'.submatrix (σ.prodCongr (Equiv.refl Xh)) ((Equiv.refl Xh).prodCongr σ) *
      ((1 : Matrix Xh Xh ℂ) ⊗ₖ (mB * T cD)) = (mB ⊗ₖ (1 : Matrix Xh Xh ℂ)) * ((T cD ⊗ₖ (1 : Matrix Xh Xh ℂ)) *
        Old (sortedJoin F O P cB cD)) := by
    intro cD
    have k := mergeCoord_kron_sortedTailMerge F O P (W := W) (Y := Y) cB cD
    rw [← hmB, ← hT] at k
    have e1 : ((1 : Matrix Xh Xh ℂ) ⊗ₖ (mB * T cD)) = ((1 : Matrix Xh Xh ℂ) ⊗ₖ
        (mergeCoord F O J (sortedEnum P) (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ))).submatrix
          ((Equiv.refl Xh).prodCongr σ) id := by
      rw [k]
      ext ⟨x, i⟩ ⟨x', j⟩
      rfl
    have e2 : ((mB * T cD) ⊗ₖ (1 : Matrix Xh Xh ℂ)) =
        ((mergeCoord F O J (sortedEnum P) (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) ⊗ₖ
          (1 : Matrix Xh Xh ℂ)).submatrix (σ.prodCongr (Equiv.refl Xh)) id := by
      rw [k]
      ext ⟨i, x⟩ ⟨j, x'⟩
      rfl
    rw [e1, Matrix.submatrix_mul_equiv, merge, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, e2,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  rw [hone, Matrix.mul_sum]
  unfold sortedCopy
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun cD _ => ?_
  rw [← Matrix.mul_assoc, hterm cD]
  simp only [Matrix.mul_assoc]
  rfl
end Sorted

end SymPlGH.Evaluation.Odd.Codes
