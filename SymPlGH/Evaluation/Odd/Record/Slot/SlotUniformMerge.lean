module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedNewWireReading
public import SymPlGH.Evaluation.Odd.Structure.SlotReadingAlgebra

/-!
# Families uniform in the readings of the slots of the pairs, merged over the position pairs (Lemmas 13.19 and 15.17)

Lemma 13.19 (the opened readers `Σ_x R(γ_j e_x) ⊗ ρ_x`; the merges copy slots into new wires),
Lemma 15.17,
Lemmas 15.17 and 13.19.

For an outer opening `O` and a finite type `J` of pairs, a family `c ↦ X_c` over the position pairs `c : J → pairs`
is *uniform* when it is a span of families `c ↦ p(ρ_c) ⊗ M`, one noncommutative polynomial `p` evaluated at the
readings `ρ_c` of the slots of the pairs `c j` (and their adjoints), the same for every `c`:

* `slotEval O J c`: the evaluation of the free algebra on the readings of the slots of `c`;
* `mergedEval O J e`: the evaluation at the merged readings, the right multiplications by the points at the new wires
  of the frame with the pairs, compressed;
* `sum_merge_slotEval`: **merged over `c`, the evaluation at the readings of the slots of `c` is the evaluation at the
  merged readings** (`sum_merge_mul_sum_merge`, `adjoinedIota_rightMulM_merges_dep`);
* `mergedEval_eq`: the evaluation at the merged readings is `1 ⊗ q` (`adjoinedIota_tailVec`): the merged readings do
  not read the old reference;
* `UniformSpan`, `sum_merge_uniform`: **a uniform family merged over the position pairs is `1 ⊗ D₀`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J]

/-- The generators: a pair, a point of a sort, and whether the reading is taken adjoint. -/
abbrev SlotGen := (J × Σ s : Bool, F.X s) × Bool

/-- The slot of sort `s` of a position pair. -/
def pairSlot (x : PositionPair F O) (s : Bool) : Fin (O.n + 2) :=
  cond s (pairSlots F O x).2 (pairSlots F O x).1

/-- The reading at the slot of sort `s` of a position pair, at the point `x`. -/
abbrev pairSlotReading (x : PositionPair F O) (s : Bool) (y : F.X s) : Matrix (Fin O.k) (Fin O.k) ℂ :=
  rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, y⟩ (pairSlot F O x s) t ())

/-- **The readings of the slots of the pairs at `c`** (and their adjoints). -/
def slotGenReading (c : J → PositionPair F O) (g : SlotGen F J) : Matrix (Fin O.k) (Fin O.k) ℂ :=
  cond g.2 (star (pairSlotReading F O (c g.1.1) g.1.2.1 g.1.2.2)) (pairSlotReading F O (c g.1.1) g.1.2.1 g.1.2.2)

/-- **The evaluation of the free algebra on the readings of the slots of the pairs at `c`.** -/
def slotEval (c : J → PositionPair F O) : FreeAlgebra ℂ (SlotGen F J) →ₐ[ℂ] Matrix (Fin O.k) (Fin O.k) ℂ :=
  FreeAlgebra.lift ℂ (slotGenReading F O J c)

variable (e : J ≃ Fin (Fintype.card J))

/-- The new wire of sort `s` of the pair `j`. -/
def newWire (j : J) (s : Bool) : Fin (O.n + 2 * Fintype.card J + 2) :=
  cond s (newWireSnd F O J e j) (newWireFst F O J e j)

/-- The merged reading at the new wire of sort `s` of the pair `j`, at the point `y`. -/
abbrev newWireReading (j : J) (s : Bool) (y : F.X s) :
    Matrix (Fin O.k × (J → F.X false × F.X true)) (Fin O.k × (J → F.X false × F.X true)) ℂ :=
  (adjoinedIota F O J e)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
    (tupSlotPoint F (adjoinedSort F O (Fintype.card J)) (newWire F O J e j s) ⟨s, y⟩) * adjoinedIota F O J e

/-- **The merged readings at the new wires** (and their adjoints). -/
def mergedGen (g : SlotGen F J) :
    Matrix (Fin O.k × (J → F.X false × F.X true)) (Fin O.k × (J → F.X false × F.X true)) ℂ :=
  cond g.2 (star (newWireReading F O J e g.1.1 g.1.2.1 g.1.2.2)) (newWireReading F O J e g.1.1 g.1.2.1 g.1.2.2)

/-- **The evaluation of the free algebra on the merged readings.** -/
def mergedEval : FreeAlgebra ℂ (SlotGen F J) →ₐ[ℂ]
    Matrix (Fin O.k × (J → F.X false × F.X true)) (Fin O.k × (J → F.X false × F.X true)) ℂ :=
  FreeAlgebra.lift ℂ (mergedGen F O J e)

/-- The merged reading of a pair of slots is the merged reading at the new wire. -/
theorem sum_merge_pairSlotReading (j : J) (s : Bool) (y : F.X s) :
    ∑ c, mergeCoord F O J e c * pairSlotReading F O (c j) s y * (mergeCoord F O J e c)ᴴ =
      newWireReading F O J e j s y := by
  have hw : ∀ c, (rawAdjoinedMerge F O J e c)ᴴ *ᵥ
      tupSlotPoint F (adjoinedSort F O (Fintype.card J)) (newWire F O J e j s) ⟨s, y⟩ =
      tupSlotPoint F O.sort (pairSlot F O (c j) s) ⟨s, y⟩ := by
    intro c
    cases s
    · exact rawAdjoinedMerge_adjoint_mulVec_newFst F O J e c j _
    · exact rawAdjoinedMerge_adjoint_mulVec_newSnd F O J e c j _
  unfold newWireReading
  rw [adjoinedIota_rightMulM_merges_dep F O J e _ _ hw]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold pairSlotReading
  rw [rightMulM_compSlotImage]

/-- **Merged over the position pairs, the evaluation at the readings of the slots of `c` is the evaluation at the
merged readings.** -/
theorem sum_merge_slotEval (p : FreeAlgebra ℂ (SlotGen F J)) :
    ∑ c, mergeCoord F O J e c * slotEval F O J c p * (mergeCoord F O J e c)ᴴ = mergedEval F O J e p := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    simp only [map_smul, map_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← Finset.smul_sum, mergeCoord_sum]
  | grade1 g =>
    simp only [slotEval, mergedEval, FreeAlgebra.lift_ι_apply, slotGenReading, mergedGen]
    obtain ⟨⟨j, s, y⟩, b⟩ := g
    cases b
    · exact sum_merge_pairSlotReading F O J e j s y
    · simp only [Bool.cond_true]
      rw [← sum_merge_pairSlotReading F O J e j s y, star_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  | mul a b ha hb =>
    simp only [map_mul]
    rw [← ha, ← hb, sum_merge_mul_sum_merge]
  | add a b ha hb =>
    simp only [map_add, Matrix.mul_add, Matrix.add_mul]
    rw [← ha, ← hb, ← Finset.sum_add_distrib]

/-- The coordinates of the frame of the pairs at the points of the pairs. -/
def pairsPointTup (f : J → F.X false × F.X true) : F.Tup (pairSorts (Fintype.card J)) :=
  (pairsTupEquiv F (Fintype.card J)).symm (fun j => f (e.symm j))

/-- The wire index of sort `s` of the pair `j` in the frame of the pairs. -/
def pairsWire (j : J) (s : Bool) : Fin (2 * Fintype.card J) :=
  ⟨2 * (e j).val + cond s 1 0, by have := (e j).isLt; cases s <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega⟩

/-- The reading of the frame of the pairs at the wire of sort `s` of the pair `j`, on the points of the pairs. -/
def pairsReading (j : J) (s : Bool) (y : F.X s) :
    Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ :=
  (rightMulM (F.frameMul (pairSorts (Fintype.card J)))
    (tupSlotPoint F (pairSorts (Fintype.card J)) (pairsWire J e j s) ⟨s, y⟩)).submatrix
    (pairsPointTup F J e) (pairsPointTup F J e)

/-- **The merged reading at a new wire does not read the old reference**: it is `1 ⊗ Q`. -/
theorem newWireReading_eq (j : J) (s : Bool) (y : F.X s) :
    newWireReading F O J e j s y = (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ pairsReading F J e j s y := by
  have hidx : newWire F O J e j s = ⟨O.n + 2 * 0 + 2 + (pairsWire J e j s).val, by
      have := (pairsWire J e j s).isLt; omega⟩ := by
    cases s
    · simp only [newWire, pairsWire, newWireFst, Bool.cond_false, Fin.mk.injEq]
      omega
    · simp only [newWire, pairsWire, newWireSnd, Bool.cond_true, Fin.mk.injEq]
      omega
  unfold newWireReading
  rw [hidx, tupSlotPoint_newWire]
  exact adjoinedIota_tailVec F O J e _

/-- The evaluation of the free algebra on the readings of the frame of the pairs. -/
def pairsEval : FreeAlgebra ℂ (SlotGen F J) →ₐ[ℂ]
    Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ :=
  FreeAlgebra.lift ℂ (fun g => cond g.2 (star (pairsReading F J e g.1.1 g.1.2.1 g.1.2.2))
    (pairsReading F J e g.1.1 g.1.2.1 g.1.2.2))

/-- **The evaluation at the merged readings is `1 ⊗ q`.** -/
theorem mergedEval_eq (p : FreeAlgebra ℂ (SlotGen F J)) :
    mergedEval F O J e p = (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ pairsEval F J e p := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one, kronecker_smul, one_kronecker_one]
  | grade1 g =>
    simp only [mergedEval, pairsEval, FreeAlgebra.lift_ι_apply, mergedGen]
    obtain ⟨⟨j, s, y⟩, b⟩ := g
    cases b
    · exact newWireReading_eq F O J e j s y
    · simp only [Bool.cond_true]
      rw [newWireReading_eq, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker,
        conjTranspose_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb, ← mul_kronecker_mul, Matrix.one_mul]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, kronecker_add]

variable {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

variable (Ya Yb) in
/-- **The uniform families**: the span of `c ↦ p(ρ_c) ⊗ M`, one polynomial for every `c`. -/
def UniformSpan : Submodule ℂ ((J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ) :=
  Submodule.span ℂ {X | ∃ (p : FreeAlgebra ℂ (SlotGen F J)) (M : Matrix Yb Ya ℂ),
    X = fun c => slotEval F O J c p ⊗ₖ M}

/-- **A uniform family merged over the position pairs is `1 ⊗ D₀`** (Lemma 15.17): the merged readings
do not read the old reference. -/
theorem sum_merge_uniform {X : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ}
    (hX : X ∈ UniformSpan F O J Ya Yb) :
    ∃ D₀ : Matrix ((J → F.X false × F.X true) × Yb) ((J → F.X false × F.X true) × Ya) ℂ,
      ∑ c, (mergeCoord F O J e c ⊗ₖ (1 : Matrix Yb Yb ℂ)) * X c * (mergeCoord F O J e c ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ =
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, M, rfl⟩ := hx
    refine ⟨pairsEval F J e p ⊗ₖ M, ?_⟩
    have term : ∀ c, (mergeCoord F O J e c ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (slotEval F O J c p ⊗ₖ M) *
        (mergeCoord F O J e c ⊗ₖ (1 : Matrix Ya Ya ℂ))ᴴ =
        (mergeCoord F O J e c * slotEval F O J c p * (mergeCoord F O J e c)ᴴ) ⊗ₖ M := by
      intro c
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
    simp only [term]
    have hsum : ∑ c, (mergeCoord F O J e c * slotEval F O J c p * (mergeCoord F O J e c)ᴴ) ⊗ₖ M =
        (∑ c, mergeCoord F O J e c * slotEval F O J c p * (mergeCoord F O J e c)ᴴ) ⊗ₖ M := by
      ext a b
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [hsum, sum_merge_slotEval, mergedEval_eq]
    ext ⟨⟨i, f⟩, y⟩ ⟨⟨i', f'⟩, y'⟩
    simp only [submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply]
    ring
  | zero =>
    refine ⟨0, ?_⟩
    simp only [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, kronecker_zero]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨Dx, hDx⟩ := hx
    obtain ⟨Dy, hDy⟩ := hy
    refine ⟨Dx + Dy, ?_⟩
    simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, hDx, hDy, kronecker_add]
    rfl
  | smul r x _ hx =>
    obtain ⟨Dx, hDx⟩ := hx
    refine ⟨r • Dx, ?_⟩
    simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hDx, kronecker_smul]
    rfl

end SymPlGH.Evaluation.Odd
