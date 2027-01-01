module

public import SymPlGH.Evaluation.Frames.CentralSlots
public import SymPlGH.Core.Physical.PhysicalRegularOrderedUnit
public import SymPlGH.Core.Physical.PhysicalRegularGeneratorPassage
public import SymPlGH.Core.SupportedMatrixPassage
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# Adjoining a numbering: the restricted passage and maps of carriers

For a code `s` of a family with `n + 2` slots, the list wire is the cable of `n + 2` copies of the
code, `O` its regular projection (`CodeFamily.regularProjection`) and `m` the regular product
(`CodeFamily.regularMul`), the product of the algebra of numberings, supported on the range of `O`.
For a carrier `P` the list wire passes `P` one factor after the other
(`orderedCablePassage (P.pass s) (n + 2)`), and its restriction to the range of `O` is
`projectedMatrixPassage O c`.

* `numbering_passage`: the passage of the list wire commutes with `O`; its restriction is a unitary
  from the range of `O ⊗ 1` onto the range of `1 ⊗ O` that carries the unit of the algebra of
  numberings across and is natural for its product.
* `numbering_carrierMap`: a map `f` of carriers that commutes with the passages of the code
  commutes, tensored with the identity of the algebra of numberings, with its left action
  (multiplication on the first factor) and with its right action through the restricted passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.AdjoiningNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- **The passage of the list wire restricted to the numberings** (the first clause of adjoining a
numbering). For a carrier `P` of the family, the passage `c` of the list wire of `n + 2` slots of
the code `s` commutes with the regular projection `O`; the restricted passage `(1 ⊗ O) c` has the
initial projection `O ⊗ 1` and the final projection `1 ⊗ O`, so that it is a unitary between the
two ranges; it carries the unit of the algebra of numberings across; and it is natural for the
product of the algebra of numberings. -/
theorem numbering_passage {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    orderedCablePassage (P.pass s) (n + 2) * (F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.regularProjection s n) * orderedCablePassage (P.pass s) (n + 2) ∧
    (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))ᴴ *
        projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)) =
      F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ) ∧
    projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)) *
        (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))ᴴ =
      (1 : Matrix Y Y ℂ) ⊗ₖ F.regularProjection s n ∧
    MatrixPassNatural unitCarrierPassage
      (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))
      (physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s)
        (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)) ∧
    MatrixPassNatural
      (successiveCablePassage
        (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))
        (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2))))
      (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))
      (F.regularMul s n) := by
  have regular := F.cable_regular s P n
  have unitary := orderedCablePassage_unitary (P.pass s) (P.unitary s).1 (P.unitary s).2 (n + 2)
  have squares := (P.magic s).ordered_copy_squares
  refine ⟨regular, ?_, ?_, ?_, ?_⟩
  · exact (projectedMatrixPassage_projections _ _ regular (F.regularProjection_adjoint s n)
      (F.regularProjection_idem s n) unitary.1 unitary.2).1
  · exact (projectedMatrixPassage_projections _ _ regular (F.regularProjection_adjoint s n)
      (F.regularProjection_idem s n) unitary.1 unitary.2).2
  · have unit := physicalRegularProductUnit_passNatural_of_ordered (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
      (F.selfPorts_natural s) (P.pass s) (CodeFamily.Carrier.unitSquare F s P) regular
    have moved := unit.projected_passage (1 : Matrix Unit Unit ℂ) (F.regularProjection s n)
      (Matrix.mul_one _) (by
        have h := F.regularProjection_idem s n
        unfold CodeFamily.regularProjection at h
        unfold physicalRegularProductUnit
        rw [← Matrix.mul_assoc]
        congr 1)
    have trivial : projectedMatrixPassage (1 : Matrix Unit Unit ℂ)
        (unitCarrierPassage (H := Y)) = unitCarrierPassage := by
      unfold projectedMatrixPassage
      rw [Matrix.one_kronecker_one, Matrix.one_mul]
    rwa [trivial] at moved
  · exact physicalRegularProduct_generatorPassNatural (F.selfPorts s) (F.selfPorts_square s)
      (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
      (P.pass s) squares.1 squares.2 (P.braid s s).ordered_exchange_square

section RightAction

variable {G Y Y' : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- A map of carriers that intertwines two inverse passages commutes with the right actions. -/
theorem rightActM_carrierMap (m : Matrix G (G × G) ℂ) (cinv : Matrix (G × Y) (Y × G) ℂ)
    (cinv' : Matrix (G × Y') (Y' × G) ℂ) (f : Matrix Y' Y ℂ)
    (natural : ((1 : Matrix G G ℂ) ⊗ₖ f) * cinv = cinv' * (f ⊗ₖ (1 : Matrix G G ℂ))) (w : G → ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ f) * rightActM m cinv w = rightActM m cinv' w * ((1 : Matrix G G ℂ) ⊗ₖ f) := by
  have entry : ∀ s y' y b, ∑ y'', f y' y'' * cinv (s, y'') (y, b) =
      ∑ y''', cinv' (s, y') (y''', b) * f y''' y := by
    intro s y' y b
    have h := congrFun (congrFun natural (s, y')) (y, b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext ⟨k', y'⟩ ⟨k, y⟩
  simp only [rightActM, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  calc ∑ y'', f y' y'' * ∑ t, m k' (k, t) * ∑ b, cinv (t, y'') (y, b) * w b
      = ∑ t, m k' (k, t) * ∑ b, (∑ y'', f y' y'' * cinv (t, y'') (y, b)) * w b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y'' _ => by ring
    _ = ∑ t, m k' (k, t) * ∑ b, (∑ y''', cinv' (t, y') (y''', b) * f y''' y) * w b := by
        simp only [entry]
    _ = ∑ y''', (∑ t, m k' (k, t) * ∑ b, cinv' (t, y') (y''', b) * w b) * f y''' y := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y''' _ => by ring

/-- Left multiplication on the first factor commutes with a map of the second factor. -/
theorem leftAction_carrierMap (m : Matrix G (G × G) ℂ) (f : Matrix Y' Y ℂ) (w : G → ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ f) * (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulM m w ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ f) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

end RightAction

/-- **Maps of carriers commute with both actions of the algebra of numberings.** Let `f : Y → Y'`
be a map of carriers that commutes with the passages of the code `s`. Then `1 ⊗ f` on the list
wire tensor the carrier commutes with the left multiplication by every element of the algebra of
numberings, and with the right action of every element through the inverse of the restricted
passage of the list wire. -/
theorem numbering_carrierMap {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] (P : F.Carrier Y) (Q : F.Carrier Y') (f : Matrix Y' Y ℂ)
    (natural : Q.pass s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * P.pass s)
    (w : (Fin (n + 2) → F.X s) → ℂ) :
    ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) *
        (leftMulM (F.regularMul s n) w ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulM (F.regularMul s n) w ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) ∧
    ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) *
        rightActM (F.regularMul s n)
          (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))ᴴ w =
      rightActM (F.regularMul s n)
          (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (Q.pass s) (n + 2)))ᴴ w *
        ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) := by
  refine ⟨leftAction_carrierMap _ f w, rightActM_carrierMap _ _ _ f ?_ w⟩
  set O := F.regularProjection s n
  set c := orderedCablePassage (P.pass s) (n + 2)
  set c' := orderedCablePassage (Q.pass s) (n + 2)
  have cable : c' * ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ)) * c :=
    orderedCablePassage_carrierNaturality (P.pass s) (Q.pass s) f natural (n + 2)
  have uP := orderedCablePassage_unitary (P.pass s) (P.unitary s).1 (P.unitary s).2 (n + 2)
  have uQ := orderedCablePassage_unitary (Q.pass s) (Q.unitary s).1 (Q.unitary s).2 (n + 2)
  have inv : c'ᴴ * (f ⊗ₖ (1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ)) =
      ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) * cᴴ :=
    matrixCarrierNaturality_inverse c c' f cable uP.2 uQ.1
  have commO : ((1 : Matrix Y' Y' ℂ) ⊗ₖ O) * (f ⊗ₖ (1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ)) =
      (f ⊗ₖ (1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ O) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have adjO : ((1 : Matrix Y Y ℂ) ⊗ₖ O)ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, F.regularProjection_adjoint]
  have adjO' : ((1 : Matrix Y' Y' ℂ) ⊗ₖ O)ᴴ = (1 : Matrix Y' Y' ℂ) ⊗ₖ O := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, F.regularProjection_adjoint]
  unfold projectedMatrixPassage
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, adjO, adjO', ← Matrix.mul_assoc, ← inv,
    Matrix.mul_assoc, Matrix.mul_assoc, commO]

end SymPlGH.Paper.AdjoiningNumbering
