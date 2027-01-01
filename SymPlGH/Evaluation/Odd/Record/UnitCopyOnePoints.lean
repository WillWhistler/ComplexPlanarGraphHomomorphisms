module

public import SymPlGH.Evaluation.Odd.Record.UnitCopyCons
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeNewPoints
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedColumns
public import SymPlGH.Evaluation.Odd.Fine.ChainSlotExchange
public import SymPlGH.Evaluation.Frames.FrameRestrict

/-!
# The unit copy of a code at a position pair is the frame product of the points of the pair (Lemma 15.17)

Lemma 15.17 (F_R(X_) is the direct sum over the position pairs c of the transported X^c),
Lemma 13.19 (the merges copy slots into new wires), Lemma 13.27 (the slot exchanges).

For a code family `F` on two sorts with an outer opening `O`:

* `mulVec_frameProd_of_mul`: an algebra map of the frames carries frame products to frame products;
  `frameProd_tupSlotPoints`: the frame product of the points at two slots, the earlier first, is their pointwise
  product;
* `mergeCoordOn_adjoint_mulVec_unit`: **the adjoint of the merges `m_c` on the unit of the old reference beside the
  points `f` of the pairs** is the compression of the adjoint of the raw merges on the indicator of `f`;
* `mergeCoordOn_zero_adjoint_apply`: with no pairs the merge is the identity of the coordinates;
* `stepOne_adjoint_unit`: **the adjoint of the step merge at `x` on the unit beside the point `f₀` of the pair** is the
  compression of `pairPoint x f₀`, the frame product of the points of `f₀` at the slots of `x`;
* `unitCopyOne_eq_pointsBeside`: hence the unit copy of a code at `x` is the compression of the points of the pair at
  `x` beside the isometry of the code;
* `slotExchange_mulVec_pairPoint`: a slot exchange moving the slots of `x₀` to those of `x` moves the points of the
  pair at `x₀` to those at `x`;
* `PairOpened.mul_cellCol`: a matrix opened by the slots before the last two fixes a column depending only on the
  labels of the last two slots when its matrix of the last two slots fixes that column;
* `kronConj_cmp_unitCopyOne`: **the slot conjugate `α_g (ιᴴ Mb ι) α_gᴴ` of the compression of a regular matrix
  `Mb` opened by the slots before the last two fixes the unit copy at `x`**, when `g` moves the last two slots to the
  slots of `x` and the matrix of the last two slots fixes the reading of the code there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix Kronecker

namespace FrameChain

section Products

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **An algebra map of the frames carries frame products to frame products.** -/
theorem mulVec_frameProd_of_mul {N N' : ℕ} {s : Fin N → σ} {s' : Fin N' → σ} (A : Matrix (F.Tup s) (F.Tup s') ℂ)
    (h : A * F.frameMul s' = F.frameMul s * (A ⊗ₖ A)) (v w : F.Tup s' → ℂ) :
    A *ᵥ F.frameProd s' v w = F.frameProd s (A *ᵥ v) (A *ᵥ w) := by
  have hk : (A ⊗ₖ A) *ᵥ (fun q : F.Tup s' × F.Tup s' => v q.1 * w q.2) =
      fun q => (A *ᵥ v) q.1 * (A *ᵥ w) q.2 := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [F.frameProd_eq_mulVec, F.frameProd_eq_mulVec, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hk]

end Products

section TupPoints

variable (F : CodeFamily Bool)

/-- The point at a slot of a point of another sort is zero. -/
theorem tupSlotPoint_eq_zero {N : ℕ} (s : Fin N → Bool) (k : Fin N) (t : F.Pt) (h : t.1 ≠ s k) :
    tupSlotPoint F s k t = 0 := by
  funext x
  simp only [tupSlotPoint, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  intro e
  exact h (congrArg Sigma.fst e).symm

/-- **The frame product of the points at two slots, the earlier first**, is their pointwise product. -/
theorem frameProd_tupSlotPoints {N : ℕ} (s : Fin N → Bool) {k₁ k₂ : Fin N} (hk : k₁ < k₂) (t₁ t₂ : F.Pt) :
    F.frameProd s (tupSlotPoint F s k₁ t₁) (tupSlotPoint F s k₂ t₂) =
      fun z => tupSlotPoint F s k₁ t₁ z * tupSlotPoint F s k₂ t₂ z := by
  obtain ⟨b₁, a₁⟩ := t₁
  obtain ⟨b₂, a₂⟩ := t₂
  by_cases h₁ : b₁ = s k₁
  · by_cases h₂ : b₂ = s k₂
    · subst h₁ h₂
      rw [← slotPoint_eq_tupSlotPoint, ← slotPoint_eq_tupSlotPoint]
      exact frameProd_slotPoints F s k₁ k₂ hk a₁ a₂
    · rw [tupSlotPoint_eq_zero F s k₂ _ h₂]
      funext z
      simp [CodeFamily.frameProd]
  · rw [tupSlotPoint_eq_zero F s k₁ _ h₁]
    funext z
    simp [CodeFamily.frameProd]

/-- The points at one slot sum to the unit. -/
theorem sum_tupSlotPoint {N : ℕ} (s : Fin N → Bool) (k : Fin N) :
    ∑ t : F.Pt, tupSlotPoint F s k t = fun _ => 1 := by
  funext x
  simp [Finset.sum_apply, tupSlotPoint]

variable (O : OuterOpening F)

/-- **The adjoint of the raw merges keeps the unit.** -/
theorem rawAdjoinedMergeOn_adjoint_mulVec_ones (p : ℕ) (c : Fin p → PositionPair F O) :
    (rawAdjoinedMergeOn F O p c)ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [← sum_tupSlotPoint F (adjoinedSort F O p) ⟨0, by omega⟩, Matrix.mulVec_sum]
  simp only [rawAdjoinedMergeOn_adjoint_mulVec_point F O p c 0 (by omega)]
  exact sum_tupSlotPoint F O.sort ⟨0, by omega⟩

/-- **The adjoint of the merges on the unit of the old reference beside the points `f` of the pairs** is the
compression of the adjoint of the raw merges on the indicator of the points `f` of the pairs. -/
theorem mergeCoordOn_adjoint_mulVec_unit (p : ℕ) (c : Fin p → PositionPair F O)
    (f : Fin p → F.X false × F.X true) :
    (mergeCoordOn F O p c)ᴴ *ᵥ (fun q => (O.res.ιᴴ *ᵥ F.frameUnit O.sort) q.1 * if q.2 = f then 1 else 0) =
      O.res.ιᴴ *ᵥ ((rawAdjoinedMergeOn F O p c)ᴴ *ᵥ
        fun t => if (adjoinedTupEquiv F O p t).2 = f then 1 else 0) := by
  have hm : mergeCoordOn F O p c = (adjoinedIotaOn F O p)ᴴ * rawAdjoinedMergeOn F O p c * O.res.ι := by
    rw [mergeCoordOn, Matrix.mul_assoc, adjoinedMergeOn_mul_iota, ← Matrix.mul_assoc]
  have hB : (adjoinedIotaOn F O p)ᴴ *ᵥ (fun t => if (adjoinedTupEquiv F O p t).2 = f then (1 : ℂ) else 0) =
      fun q => (O.res.ιᴴ *ᵥ F.frameUnit O.sort) q.1 * if q.2 = f then 1 else 0 := by
    funext ⟨a, g⟩
    simp only [Matrix.mulVec, dotProduct, adjoinedIotaOn, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id,
      Matrix.kroneckerMap_apply, Matrix.one_apply, CodeFamily.frameUnit]
    rw [← (adjoinedTupEquiv F O p).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, star_mul', apply_ite star, star_one, star_zero, mul_one, mul_zero]
    by_cases hg : g = f
    · subst hg
      simp only [ite_true, mul_one]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_eq_single g (fun g' _ hg' => by simp [hg']) (by simp)]
      simp
    · simp only [hg, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun g' _ => ?_
      by_cases h' : g' = g
      · subst h'
        simp [hg]
      · simp [h']
  have hreg : (rawAdjoinedMergeOn F O p c)ᴴ * (adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ) =
      (O.res.ι * O.res.ιᴴ) * (rawAdjoinedMergeOn F O p c)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg conjTranspose (rawAdjoinedMergeOn_regular F O p c)
  rw [← hB, hm, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (O.res.ιᴴ * ((rawAdjoinedMergeOn F O p c)ᴴ * adjoinedIotaOn F O p)) *ᵥ ((adjoinedIotaOn F O p)ᴴ *ᵥ
        fun t => if (adjoinedTupEquiv F O p t).2 = f then (1 : ℂ) else 0)
      = O.res.ιᴴ *ᵥ (((rawAdjoinedMergeOn F O p c)ᴴ * (adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ)) *ᵥ
          fun t => if (adjoinedTupEquiv F O p t).2 = f then (1 : ℂ) else 0) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (O.res.ιᴴ * O.res.ι * O.res.ιᴴ) *ᵥ ((rawAdjoinedMergeOn F O p c)ᴴ *ᵥ
          fun t => if (adjoinedTupEquiv F O p t).2 = f then (1 : ℂ) else 0) := by
        rw [hreg]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = _ := by rw [O.res.iso, Matrix.one_mul]

/-- **With one pair, the indicator of the point `f₀` of the pair** is the pointwise product of the points of `f₀` at
the two slots of the pair. -/
theorem adjoinedTupEquiv_one_ind (t : F.Tup (adjoinedSort F O 1)) (f₀ : F.X false × F.X true) :
    (if (adjoinedTupEquiv F O 1 t).2 = (fun _ => f₀) then (1 : ℂ) else 0) =
      tupSlotPoint F (adjoinedSort F O 1) ⟨O.n + 2, by omega⟩ ⟨false, f₀.1⟩ t *
        tupSlotPoint F (adjoinedSort F O 1) ⟨O.n + 3, by omega⟩ ⟨true, f₀.2⟩ t := by
  have hs := splitCable_sectorEmb_adjoined F O 1 t
  have h0 : F.sectorEmb (adjoinedSort F O 1) t ⟨O.n + 2, by omega⟩ =
      ⟨false, ((adjoinedTupEquiv F O 1 t).2 0).1⟩ := congrFun (congrArg Prod.snd hs) 0
  have h1 : F.sectorEmb (adjoinedSort F O 1) t ⟨O.n + 3, by omega⟩ =
      ⟨true, ((adjoinedTupEquiv F O 1 t).2 0).2⟩ := congrFun (congrArg Prod.snd hs) 1
  have key : ∀ g : Fin 1 → F.X false × F.X true, g = (fun _ => f₀) ↔ (g 0).1 = f₀.1 ∧ (g 0).2 = f₀.2 := by
    intro g
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨e1, e2⟩
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact Prod.ext e1 e2
  simp only [tupSlotPoint, h0, h1, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  by_cases e1 : ((adjoinedTupEquiv F O 1 t).2 0).1 = f₀.1 <;>
    by_cases e2 : ((adjoinedTupEquiv F O 1 t).2 0).2 = f₀.2 <;> simp [key, e1, e2]

/-- **The points of a pair at a position pair**: the frame product of the point of sort `false` at the slot of `x` of
that sort with the point of sort `true` at the other. -/
def pairPoint (x : PositionPair F O) (f₀ : F.X false × F.X true) : F.Tup O.sort → ℂ :=
  F.frameProd O.sort (tupSlotPoint F O.sort (pairSlots F O x).1 ⟨false, f₀.1⟩)
    (tupSlotPoint F O.sort (pairSlots F O x).2 ⟨true, f₀.2⟩)

/-- **The adjoint of the raw merge of one pair at `x`** carries the indicator of the point `f₀` of the pair to the
points of `f₀` at the slots of `x`. -/
theorem rawAdjoinedMergeOn_one_adjoint_ind (x : PositionPair F O) (f₀ : F.X false × F.X true) :
    (rawAdjoinedMergeOn F O 1 (fun _ => x))ᴴ *ᵥ
        (fun t => if (adjoinedTupEquiv F O 1 t).2 = (fun _ => f₀) then (1 : ℂ) else 0) = pairPoint F O x f₀ := by
  have hind : (fun t => if (adjoinedTupEquiv F O 1 t).2 = (fun _ => f₀) then (1 : ℂ) else 0) =
      F.frameProd (adjoinedSort F O 1) (tupSlotPoint F (adjoinedSort F O 1) ⟨O.n + 2, by omega⟩ ⟨false, f₀.1⟩)
        (tupSlotPoint F (adjoinedSort F O 1) ⟨O.n + 3, by omega⟩ ⟨true, f₀.2⟩) := by
    rw [frameProd_tupSlotPoints F (adjoinedSort F O 1) (Fin.mk_lt_mk.mpr (by omega))]
    funext t
    exact adjoinedTupEquiv_one_ind F O t f₀
  have hpts := rawAdjoinedMergeOn_adjoint_mulVec_first F O 0 (fun _ => x)
  rw [hind, mulVec_frameProd_of_mul F _ (rawAdjoinedMergeOn_adjoint_mul_frameMul F O 1 (fun _ => x))]
  exact congrArg₂ (F.frameProd O.sort) (hpts ⟨false, f₀.1⟩).1 (hpts ⟨true, f₀.2⟩).2

end TupPoints

section Exchange

variable (F : CodeFamily Bool) {n : ℕ} (sort : Fin (n + 2) → Bool)

/-- **A slot exchange moves the point at a slot along the permutation of the slots.** -/
theorem slotExchange_mulVec_tupSlotPoint (g : SlotPerm (F.slotCount sort)) (i : Fin (n + 2)) (t : F.Pt) :
    F.slotExchange sort g *ᵥ tupSlotPoint F sort i t = tupSlotPoint F sort (slotPerm sort g i) t := by
  have e : (F.sectorMat sort)ᴴ * F.fρ n (slotPerm sort g) * F.sectorMat sort * (F.sectorMat sort)ᴴ =
      (F.sectorMat sort)ᴴ * F.fρ n (slotPerm sort g) := by
    rw [Matrix.mul_assoc _ (F.sectorMat sort), F.sectorMat_range, Matrix.mul_assoc,
      F.fρ_slotPerm_sortProjection sort g, ← Matrix.mul_assoc, sectorMat_adjoint_mul_sortProjection]
  rw [tupSlotPoint_eq_sector, tupSlotPoint_eq_sector, Fine.slotExchange_eq_exchOn, Fine.exchOn,
    Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec,
    physicalExchangeRepresentation_mulVec_wirePoint F.fR F.fR_square F.fR_braid F.fR_flip]

/-- **A slot exchange is an algebra map of the frame.** -/
theorem slotExchange_mul_frameMul (g : SlotPerm (F.slotCount sort)) :
    F.slotExchange sort g * F.frameMul sort = F.frameMul sort * (F.slotExchange sort g ⊗ₖ F.slotExchange sort g) :=
  (CodeFamily.ExchangeCopy.exchange (F := F) (m := n) (slotPerm sort g) sort sort
    (funext fun i => by rw [← map_inv]; exact (sort_slotPerm sort g⁻¹ i).symm)).sectorConj_mul_frameMul

/-- The adjoint of a slot exchange is the exchange of the inverse permutation. -/
theorem slotExchange_conjTranspose (g : SlotPerm (F.slotCount sort)) :
    (F.slotExchange sort g)ᴴ = F.slotExchange sort g⁻¹ := by
  rw [Fine.slotExchange_eq_exchOn, Fine.slotExchange_eq_exchOn, Fine.exchOn, Fine.exchOn, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, F.fusedExchange_adjoint, map_inv (slotPerm sort) g,
    Matrix.mul_assoc]

/-- **A slot exchange moves the frame product of the points at two slots** to that of the points at the moved
slots. -/
theorem slotExchange_mulVec_frameProd_points (g : SlotPerm (F.slotCount sort)) (i j : Fin (n + 2)) (t u : F.Pt) :
    F.slotExchange sort g *ᵥ F.frameProd sort (tupSlotPoint F sort i t) (tupSlotPoint F sort j u) =
      F.frameProd sort (tupSlotPoint F sort (slotPerm sort g i) t) (tupSlotPoint F sort (slotPerm sort g j) u) := by
  rw [mulVec_frameProd_of_mul F _ (slotExchange_mul_frameMul F sort g), slotExchange_mulVec_tupSlotPoint,
    slotExchange_mulVec_tupSlotPoint]

end Exchange

section Pairs

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **A slot exchange moving the slots of `x₀` to those of `x` moves the points of the pair at `x₀` to those at
`x`**, and its adjoint moves them back. -/
theorem slotExchange_mulVec_pairPoint (x x₀ : PositionPair F O) (g : SlotPerm (F.slotCount O.sort))
    (hg₁ : slotPerm O.sort g (pairSlots F O x₀).1 = (pairSlots F O x).1)
    (hg₂ : slotPerm O.sort g (pairSlots F O x₀).2 = (pairSlots F O x).2) (f₀ : F.X false × F.X true) :
    F.slotExchange O.sort g *ᵥ pairPoint F O x₀ f₀ = pairPoint F O x f₀ ∧
      (F.slotExchange O.sort g)ᴴ *ᵥ pairPoint F O x f₀ = pairPoint F O x₀ f₀ := by
  have hi₁ : slotPerm O.sort g⁻¹ (pairSlots F O x).1 = (pairSlots F O x₀).1 := by
    rw [map_inv, ← hg₁]
    exact (slotPerm O.sort g).symm_apply_apply _
  have hi₂ : slotPerm O.sort g⁻¹ (pairSlots F O x).2 = (pairSlots F O x₀).2 := by
    rw [map_inv, ← hg₂]
    exact (slotPerm O.sort g).symm_apply_apply _
  refine ⟨?_, ?_⟩
  · unfold pairPoint
    rw [slotExchange_mulVec_frameProd_points, hg₁, hg₂]
  · unfold pairPoint
    rw [slotExchange_conjTranspose, slotExchange_mulVec_frameProd_points, hi₁, hi₂]

/-- The label of a point at the last two slots, as the indicator of a pair of points. -/
def cellPairInd (τ' : F.Tup (Fine.lastTwo O.sort)) (f₀ : F.X false × F.X true) : ℂ :=
  if F.sectorEmb (Fine.lastTwo O.sort) τ' 0 = ⟨false, f₀.1⟩ ∧ F.sectorEmb (Fine.lastTwo O.sort) τ' 1 = ⟨true, f₀.2⟩
  then 1 else 0

/-- **The reading at the last two slots** of a matrix with rows indexed by the pairs of points. -/
def cellPairRead {W H : Type} (E : Matrix ((F.X false × F.X true) × W) H ℂ) :
    Matrix (F.Tup (Fine.lastTwo O.sort) × W) H ℂ :=
  Matrix.of fun q h => ∑ f₀, cellPairInd F O q.1 f₀ * E (f₀, q.2) h

/-- **At the pair of the last two slots, the points of a pair are the indicator of its labels there.** -/
theorem pairPoint_last (x₀ : PositionPair F O)
    (h₀ : pairSlots F O x₀ = (Fin.castSucc (Fin.last O.n), Fin.last (O.n + 1))) (f₀ : F.X false × F.X true)
    (ρ : F.Tup O.sort) : pairPoint F O x₀ f₀ ρ = cellPairInd F O (Fine.cellTup F O.sort ρ) f₀ := by
  have e0 : F.sectorEmb O.sort ρ (pairSlots F O x₀).1 =
      F.sectorEmb (Fine.lastTwo O.sort) (Fine.cellTup F O.sort ρ) 0 := by
    rw [Fine.sectorEmb_cellTup, h₀]
    exact congrArg (F.sectorEmb O.sort ρ) (Fin.ext rfl)
  have e1 : F.sectorEmb O.sort ρ (pairSlots F O x₀).2 =
      F.sectorEmb (Fine.lastTwo O.sort) (Fine.cellTup F O.sort ρ) 1 := by
    rw [Fine.sectorEmb_cellTup, h₀]
    exact congrArg (F.sectorEmb O.sort ρ) (Fin.ext rfl)
  have hlt : (pairSlots F O x₀).1 < (pairSlots F O x₀).2 := by
    rw [h₀]
    exact Fin.castSucc_lt_last _
  unfold pairPoint
  rw [frameProd_tupSlotPoints F O.sort hlt]
  simp only [tupSlotPoint, cellPairInd, e0, e1]
  split_ifs <;> simp_all

end Pairs

section Columns

variable {T P W H : Type} [Fintype T] [DecidableEq T] [Fintype P] [Fintype W] [DecidableEq W]

/-- **The points `v f₀` beside the rows `E (f₀, ·)`**, summed over the labels `f₀`. -/
def pointsBeside (v : P → T → ℂ) (E : Matrix (P × W) H ℂ) : Matrix (T × W) H ℂ :=
  Matrix.of fun q h => ∑ f₀, v f₀ q.1 * E (f₀, q.2) h

/-- A matrix of the points beside the identity acts on the points. -/
theorem kron_one_mul_pointsBeside {T' : Type} [Fintype T'] (A : Matrix T' T ℂ) (v : P → T → ℂ)
    (E : Matrix (P × W) H ℂ) :
    (A ⊗ₖ (1 : Matrix W W ℂ)) * pointsBeside v E = pointsBeside (fun f₀ => A *ᵥ v f₀) E := by
  ext ⟨ρ, w⟩ h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have e : ∀ ρ', ∑ w', (A ⊗ₖ (1 : Matrix W W ℂ)) (ρ, w) (ρ', w') * pointsBeside v E (ρ', w') h =
      A ρ ρ' * pointsBeside v E (ρ', w) h := by
    intro ρ'
    rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [Matrix.one_apply, Ne.symm hw']) (by simp)]
    simp [Matrix.one_apply]
  rw [Finset.sum_congr rfl fun ρ' _ => e ρ']
  simp only [pointsBeside, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Columns

section Opened

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {W H : Type} [Fintype W] [DecidableEq W]

/-- **A matrix opened by the slots before the last two fixes a column depending only on the labels of the last two
slots** when its matrix of the last two slots fixes that column. -/
theorem PairOpened.mul_cellCol {n : ℕ} {sort : Fin (n + 2) → σ} {Mb : Matrix (F.Tup sort × W) (F.Tup sort × W) ℂ}
    {f : Matrix (F.Tup (Fine.lastTwo sort) × W) (F.Tup (Fine.lastTwo sort) × W) ℂ} (hop : Fine.PairOpened sort Mb f)
    (r : Matrix (F.Tup (Fine.lastTwo sort) × W) H ℂ) (hr : f * r = r) :
    Mb * (Matrix.of fun q h => r (Fine.cellTup F sort q.1, q.2) h : Matrix (F.Tup sort × W) H ℂ) =
      (Matrix.of fun q h => r (Fine.cellTup F sort q.1, q.2) h : Matrix (F.Tup sort × W) H ℂ) := by
  ext ⟨ρ, w⟩ h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.of_apply]
  rw [Finset.sum_congr rfl fun w' _ => hop.sum_cellTup ρ w w' (fun τ' => r (τ', w') h), Finset.sum_comm]
  have e := congrFun (congrFun hr (Fine.cellTup F sort ρ, w)) h
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  exact e

end Opened

section Fix

variable (F : CodeFamily Bool) (O : OuterOpening F) {W H : Type} [Fintype W] [DecidableEq W]

/-- **The slot conjugate of the compression of a regular matrix opened by the slots before the last two fixes the
compressed points of the pair at `x` beside the rows `E`**: when the slot permutation `g` moves the last two slots
(the slots of `x₀`) to the slots of `x`, the matrix commutes with the regular projection, and its matrix of the last
two slots fixes the reading of `E` there. -/
theorem kronConj_cmp_points (x x₀ : PositionPair F O)
    (h₀ : pairSlots F O x₀ = (Fin.castSucc (Fin.last O.n), Fin.last (O.n + 1)))
    (g : SlotPerm (F.slotCount O.sort)) (hg₁ : slotPerm O.sort g (pairSlots F O x₀).1 = (pairSlots F O x).1)
    (hg₂ : slotPerm O.sort g (pairSlots F O x₀).2 = (pairSlots F O x).2) (E : Matrix ((F.X false × F.X true) × W) H ℂ)
    (Mb : Matrix (F.Tup O.sort × W) (F.Tup O.sort × W) ℂ)
    (f : Matrix (F.Tup (Fine.lastTwo O.sort) × W) (F.Tup (Fine.lastTwo O.sort) × W) ℂ)
    (hreg : Fine.FrameBank.Regular (R := O.res) Mb) (hop : Fine.PairOpened O.sort Mb f)
    (hf : f * cellPairRead F O E = cellPairRead F O E) :
    Fine.kronConj (O.res.α g) (Fine.FrameBank.cmp (R := O.res) Mb) *
        ((O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * pointsBeside (pairPoint F O x) E) =
      (O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * pointsBeside (pairPoint F O x) E := by
  have hS := fun f₀ => slotExchange_mulVec_pairPoint F O x x₀ g hg₁ hg₂ f₀
  have hS0 : (F.slotExchange O.sort g ⊗ₖ (1 : Matrix W W ℂ))ᴴ * pointsBeside (pairPoint F O x) E =
      pointsBeside (pairPoint F O x₀) E := by
    rw [conjTranspose_kronecker, conjTranspose_one, kron_one_mul_pointsBeside]
    exact congrArg (fun v => pointsBeside v E) (funext fun f₀ => (hS f₀).2)
  have hS1 : (F.slotExchange O.sort g ⊗ₖ (1 : Matrix W W ℂ)) * pointsBeside (pairPoint F O x₀) E =
      pointsBeside (pairPoint F O x) E := by
    rw [kron_one_mul_pointsBeside]
    exact congrArg (fun v => pointsBeside v E) (funext fun f₀ => (hS f₀).1)
  have hZ0 : pointsBeside (pairPoint F O x₀) E =
      (Matrix.of fun q h => cellPairRead F O E (Fine.cellTup F O.sort q.1, q.2) h : Matrix (F.Tup O.sort × W) H ℂ) := by
    ext ⟨ρ, w⟩ h
    simp only [pointsBeside, cellPairRead, Matrix.of_apply, pairPoint_last F O x₀ h₀]
  have hM : Mb * pointsBeside (pairPoint F O x₀) E = pointsBeside (pairPoint F O x₀) E := by
    rw [hZ0]
    exact PairOpened.mul_cellCol hop _ hf
  have hN : Fine.slotConj g Mb * pointsBeside (pairPoint F O x) E = pointsBeside (pairPoint F O x) E := by
    unfold Fine.slotConj
    rw [Matrix.mul_assoc, hS0, Matrix.mul_assoc, hM, hS1]
  have hNr := Fine.regular_slotConj g hreg
  rw [← Fine.cmp_slotConj O.res g Mb]
  unfold Fine.FrameBank.cmp
  unfold Fine.FrameBank.Regular at hNr
  have hproj : (O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) * (O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) =
      (O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix W W ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hiso : (O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix W W ℂ)) =
      O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]
  calc (O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * Fine.slotConj g Mb * (O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) *
        ((O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * pointsBeside (pairPoint F O x) E)
      = (O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (Fine.slotConj g Mb * ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix W W ℂ))) *
          pointsBeside (pairPoint F O x) E := by
        rw [← hproj]; simp only [Matrix.mul_assoc]
    _ = (O.res.ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix W W ℂ)) *
          (Fine.slotConj g Mb * pointsBeside (pairPoint F O x) E) := by
        rw [hNr]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hiso, hN]

end Fix

section UnitCopy

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

include M in
/-- **With no pairs the merge is the identity of the coordinates.** -/
theorem mergeCoordOn_zero_adjoint_apply (c : Fin 0 → PositionPair F O) (b b' : Fin O.k)
    (g : Fin 0 → F.X false × F.X true) : (mergeCoordOn F O 0 c)ᴴ b (b', g) = if b = b' then 1 else 0 := by
  have hu := mergeCoordOn_adjoint_mulVec_unit F O 0 c g
  have h1 : (fun t : F.Tup (adjoinedSort F O 0) => if (adjoinedTupEquiv F O 0 t).2 = g then (1 : ℂ) else 0) =
      fun _ => 1 := by
    funext t
    rw [ite_eq_left (Subsingleton.elim _ _)]
  rw [h1, rawAdjoinedMergeOn_adjoint_mulVec_ones] at hu
  set U : Matrix (Fin O.k × (Fin 0 → F.X false × F.X true)) Unit ℂ := Matrix.of fun q _ => O.res.unitCol q.1 ()
    with hU
  have hMU : (mergeCoordOn F O 0 c)ᴴ * U = O.res.unitCol := by
    ext i u
    have e := congrFun hu i
    simp only [Matrix.mulVec, dotProduct, ite_eq_left (Subsingleton.elim _ g), mul_one] at e
    rw [Matrix.mul_apply]
    simpa [hU, CodeFamily.SlotResolution.unitCol, Matrix.mulVec, dotProduct, CodeFamily.frameUnit] using e
  have hLU : (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) (Fine.ptCol b') ⊗ₖ
      (1 : Matrix (Fin 0 → F.X false × F.X true) (Fin 0 → F.X false × F.X true) ℂ)) * U =
      Matrix.of fun q _ => (if q.1 = b' then 1 else 0 : ℂ) := by
    have hl := Fine.leftAction_unit O.res.specialDaggerFrobenius (Fine.ptCol b')
    ext ⟨a, g'⟩ u
    have e := congrFun (congrFun hl a) u
    rw [Matrix.mul_apply] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hU, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Subsingleton.elim _ g', ite_true,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    simpa [Fine.ptCol] using e
  have hL := mergeCoordOn_adjoint_leftAction F G M O 0 c (Fine.ptCol b')
  have key := congrArg (· * U) hL
  simp only [Matrix.mul_assoc, hLU, hMU, Fine.leftAction_unit O.res.specialDaggerFrobenius] at key
  have e := congrFun (congrFun key b) ()
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Fine.ptCol] at e
  have e2 : ∑ y : Fin O.k, ∑ y' : Fin 0 → F.X false × F.X true,
      (if y = b' then (mergeCoordOn F O 0 c)ᴴ b (y, y') else 0) = (mergeCoordOn F O 0 c)ᴴ b (b', g) := by
    rw [Finset.sum_eq_single b' (fun y _ hy => Finset.sum_eq_zero fun _ _ => by simp [hy]) (by simp)]
    simp only [ite_true]
    exact Finset.sum_eq_single g (fun g' _ hg' => absurd (Subsingleton.elim g' g) hg')
      (fun h => absurd (Finset.mem_univ _) h)
  exact e2.symm.trans e

include M in
/-- **The adjoint of the step merge at `x` on the unit beside the point `f₀` of the pair** is the compression of the
points of `f₀` at the slots of `x`. -/
theorem stepOne_adjoint_unit (x : PositionPair F O) (f₀ : F.X false × F.X true) (b : Fin O.k) :
    ∑ a, star (stepOne F O x (a, f₀) b) * O.res.unitCol a () = (O.res.ιᴴ *ᵥ pairPoint F O x f₀) b := by
  have hu := congrFun (mergeCoordOn_adjoint_mulVec_unit F O 1 (fun _ => x) (fun _ => f₀)) b
  rw [rawAdjoinedMergeOn_one_adjoint_ind] at hu
  rw [← hu]
  have hs : mergeCoordOn F O 1 (fun _ => x) = stepCoord F O 0 x * mergeCoordOn F O 0 (fun j => (fun _ => x) j.succ) :=
    mergeCoordOn_succ F O 0 (fun _ => x)
  have hM0 := mergeCoordOn_zero_adjoint_apply F G M O (fun j => (fun _ : Fin 1 => x) j.succ)
  have hq : ∀ q, mergeCoordOn F O 1 (fun _ => x) q b = stepCoord F O 0 x q (b, fun i => i.elim0) := by
    intro q
    rw [hs, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (fun i : Fin 0 => i.elim0) (fun g _ hg => absurd (Subsingleton.elim g _) hg)
        (fun h => absurd (Finset.mem_univ _) h)]
      have e := hM0 b b (fun i => i.elim0)
      rw [Matrix.conjTranspose_apply, ite_eq_left rfl] at e
      have e' : mergeCoordOn F O 0 (fun j => (fun _ : Fin 1 => x) j.succ) (b, fun i => i.elim0) b = 1 := by
        simpa using congrArg star e
      rw [e', mul_one]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun g _ => ?_
      have e := hM0 b b' g
      rw [Matrix.conjTranspose_apply, ite_eq_right (Ne.symm hb')] at e
      have e' : mergeCoordOn F O 0 (fun j => (fun _ : Fin 1 => x) j.succ) (b', g) b = 0 := by
        simpa using congrArg star e
      rw [e', mul_zero]
    · simp
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (fun _ => f₀) (fun g _ hg => by simp [hg]) (by simp), stepCoord_apply_zero]
  simp only [ite_true, mul_one, CodeFamily.SlotResolution.unitCol, Matrix.of_apply]
  rfl

include M in
/-- **The unit copy of a code at `x` is the compression of the points of the pair at `x` beside the isometry of the
code.** -/
theorem unitCopyOne_eq_pointsBeside (t : τ) (x : PositionPair F O) :
    unitCopyOne F G O emb lw eI t x = (O.res.ιᴴ ⊗ₖ (1 : Matrix (Fine.wordTy Yl (lw t)) (Fine.wordTy Yl (lw t)) ℂ)) *
      pointsBeside (pairPoint F O x) (ofEquiv (eI t) * emb t) := by
  ext ⟨b, w⟩ h
  rw [unitCopyOne_apply, kron_one_mul_pointsBeside]
  simp only [pointsBeside, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => ?_
  rw [← stepOne_adjoint_unit F G M O x f₀ b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

include M in
/-- **The slot conjugate of the compression of a regular matrix opened by the slots before the last two fixes the
unit copy of a code at `x`** (Lemma 15.17): when the slot permutation `g` moves the last two slots (the slots of
`x₀`) to the slots of `x`, the matrix commutes with the regular projection, and its matrix of the last two slots fixes
the reading there of the isometry of the code. -/
theorem kronConj_cmp_unitCopyOne (t : τ) (x x₀ : PositionPair F O)
    (h₀ : pairSlots F O x₀ = (Fin.castSucc (Fin.last O.n), Fin.last (O.n + 1)))
    (g : SlotPerm (F.slotCount O.sort)) (hg₁ : slotPerm O.sort g (pairSlots F O x₀).1 = (pairSlots F O x).1)
    (hg₂ : slotPerm O.sort g (pairSlots F O x₀).2 = (pairSlots F O x).2)
    (Mb : Matrix (F.Tup O.sort × Fine.wordTy Yl (lw t)) (F.Tup O.sort × Fine.wordTy Yl (lw t)) ℂ)
    (f : Matrix (F.Tup (Fine.lastTwo O.sort) × Fine.wordTy Yl (lw t))
      (F.Tup (Fine.lastTwo O.sort) × Fine.wordTy Yl (lw t)) ℂ)
    (hreg : Fine.FrameBank.Regular (R := O.res) Mb) (hop : Fine.PairOpened O.sort Mb f)
    (hf : f * cellPairRead F O (ofEquiv (eI t) * emb t) = cellPairRead F O (ofEquiv (eI t) * emb t)) :
    Fine.kronConj (O.res.α g) (Fine.FrameBank.cmp (R := O.res) Mb) * unitCopyOne F G O emb lw eI t x =
      unitCopyOne F G O emb lw eI t x := by
  rw [unitCopyOne_eq_pointsBeside F G M O emb lw eI t x]
  exact kronConj_cmp_points F O x x₀ h₀ g hg₁ hg₂ (ofEquiv (eI t) * emb t) Mb f hreg hop hf

end UnitCopy

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
