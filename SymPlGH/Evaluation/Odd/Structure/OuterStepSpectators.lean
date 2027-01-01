module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPassage

/-!
# The later pairs are spectators of the step merge (Lemmas 15.17 and 13.19)

Lemma 15.17 (with several independent pairs the merges are made one pair at a time; the
other slots are passed literally), Lemma 13.19.

The step merge `stepCoord O p x` of the first of `p + 1` pairs is the pair step beside `2 p` spectator wires, and the
coordinates of the frame with pairs are the old coordinates beside the indicator of the points of the pairs. So:

* `fusedAdjoinedIota_succ_split`: the coordinates of `p + 1` pairs are those of the old wires with the first pair
  (`onePairIota`) beside the points of the later pairs, through `succPairsEquiv`;
* `stepCoord_eq_spectators`: **the step merge is the copy `stepOne x` of the slots of `x` into the first pair beside
  the identity of the later pairs**; `stepCoord_apply_spectators`, `stepCoord_apply_zero`: entrywise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "PS" => pairStep (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural

/-- The points of the pairs on their wires are an isometry. -/
theorem adjPairsMat_adjoint_mul (p : ℕ) : (adjPairsMat F p)ᴴ * adjPairsMat F p = 1 := by
  ext f g
  simp only [adjPairsMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  by_cases h : f = g
  · subst h; simp
  · have h' : pairCable F p f ≠ pairCable F p g := fun e => h (pairCable_injective F p e)
    simp [h, h']

/-- The old wires, the first pair and the later pairs of the cable of `p + 1` pairs. -/
theorem splitCable_pairs_succ (p : ℕ) (u : Fin (O.n + 2 * (p + 1) + 2) → F.Pt) :
    (splitCable 2 (2 * p) (2 * (p + 1)) (by omega)
        (splitCable (O.n + 2) (2 * (p + 1)) (O.n + 2 * (p + 1) + 2) (by omega) u).2).2 =
      (splitCable (O.n + 4) (2 * p) (O.n + 2 * (p + 1) + 2) (by omega) u).2 := by
  funext j
  show u _ = u _
  exact congrArg u (Fin.ext (by simp only; omega))

/-- The coordinates of the old wires and one pair on the first `n + 4` wires. -/
abbrev onePairIota : Matrix (Fin (O.n + 4) → F.Pt) (Fin O.k × (F.X false × F.X true)) ℂ :=
  (fusedOldIota F O ⊗ₖ adjOnePairMat F).submatrix (splitCable (O.n + 2) 2 (O.n + 4) (by omega)) id

/-- The coordinates of `p + 1` pairs: the first pair, then the later ones. -/
abbrev succPairsEquiv (p : ℕ) :
    Fin O.k × (Fin (p + 1) → F.X false × F.X true) ≃
      (Fin O.k × (F.X false × F.X true)) × (Fin p → F.X false × F.X true) :=
  ((Equiv.refl (Fin O.k)).prodCongr (Fin.consEquiv fun _ : Fin (p + 1) => F.X false × F.X true).symm).trans
    (Equiv.prodAssoc _ _ _).symm

/-- **The coordinates of the frame with `p + 1` pairs are those of the old wires with the first pair beside the
points of the later pairs.** -/
theorem fusedAdjoinedIota_succ_split (p : ℕ) :
    fusedAdjoinedIota F O (p + 1) = (onePairIota F O ⊗ₖ adjPairsMat F p).submatrix
      (splitCable (O.n + 4) (2 * p) (O.n + 2 * (p + 1) + 2) (by omega)) (succPairsEquiv F O p) := by
  ext u ⟨a, f⟩
  rw [fusedAdjoinedIota_eq_split, adjPairsMat_succ]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.refl_apply, id, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.prodAssoc_symm_apply]
  rw [splitCable_pairs_succ, mul_assoc]
  rfl

section SplitAlgebra

variable {U U₁ V V₁ Wp G H K K' : Type} [Fintype U] [Fintype U₁] [Fintype V] [Fintype V₁] [Fintype Wp] [Fintype G]
  [DecidableEq Wp]

/-- A product of maps beside spectators, read through splittings of the cables. -/
theorem split_sandwich (s : U ≃ U₁ × Wp) (s' : V ≃ V₁ × Wp) (e : H ≃ K × G) (B : Matrix U₁ K ℂ)
    (A : Matrix Wp G ℂ) (Vm : Matrix U₁ V₁ ℂ) (C : Matrix V₁ K' ℂ) :
    ((B ⊗ₖ A).submatrix s e)ᴴ * (Vm ⊗ₖ (1 : Matrix Wp Wp ℂ)).submatrix s s' * (C ⊗ₖ A).submatrix s' id =
      ((Bᴴ * Vm * C) ⊗ₖ (Aᴴ * A)).submatrix e id := by
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]

end SplitAlgebra

/-- **The step merge of the first pair in the coordinates of the old wires and that pair**: the copy of the slots of
`x` into the first pair, read on the coordinates of the old frame with one pair. -/
abbrev stepOne (x : PositionPair F O) : Matrix (Fin O.k × (F.X false × F.X true)) (Fin O.k) ℂ :=
  (onePairIota F O)ᴴ * physicalRegularTwoSlotCopy (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural (pairSlots F O x).1 (pairSlots F O x).2 * fusedOldIota F O

/-- **The later pairs are spectators of the step merge** (Lemma 15.17: the merges are made one pair at a time):
the step merge of the first of `p + 1` pairs is the copy of the slots of `x` into the first pair beside the identity
of the later pairs. -/
theorem stepCoord_eq_spectators (p : ℕ) (x : PositionPair F O) :
    stepCoord F O p x = (stepOne F O x ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true)
      (Fin p → F.X false × F.X true) ℂ)).submatrix (succPairsEquiv F O p) id := by
  unfold stepCoord
  rw [fusedAdjoinedIota_succ_split, fusedAdjoinedIota_eq_split]
  have h := split_sandwich (splitCable (O.n + 4) (2 * p) (O.n + 2 * (p + 1) + 2) (by omega))
    (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega)) (succPairsEquiv F O p) (onePairIota F O)
    (adjPairsMat F p) (physicalRegularTwoSlotCopy (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
      F.fR_natural (pairSlots F O x).1 (pairSlots F O x).2) (fusedOldIota F O)
  rw [adjPairsMat_adjoint_mul] at h
  exact h

/-- **The step merge entrywise**: the copy of the slots of `x` into the first pair, the later pairs unchanged. -/
theorem stepCoord_apply_spectators (p : ℕ) (x : PositionPair F O) (a : Fin O.k)
    (f : Fin (p + 1) → F.X false × F.X true) (b : Fin O.k) (g : Fin p → F.X false × F.X true) :
    stepCoord F O p x (a, f) (b, g) = stepOne F O x (a, f 0) b * if Fin.tail f = g then 1 else 0 := by
  rw [stepCoord_eq_spectators]
  rfl

/-- **The step merges at different numbers of later pairs agree on the first pair.** -/
theorem stepCoord_apply_zero (x : PositionPair F O) (a : Fin O.k) (f : Fin 1 → F.X false × F.X true)
    (b : Fin O.k) (g : Fin 0 → F.X false × F.X true) :
    stepCoord F O 0 x (a, f) (b, g) = stepOne F O x (a, f 0) b := by
  rw [stepCoord_apply_spectators, Subsingleton.elim (Fin.tail f) g]
  simp

end SymPlGH.Evaluation.Odd
