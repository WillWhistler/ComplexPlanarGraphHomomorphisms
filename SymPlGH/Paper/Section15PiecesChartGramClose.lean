module

public import SymPlGH.Paper.Section15PiecesChartGramPass
public import SymPlGH.Paper.Section15PiecesChartCupReindex

/-!
# Closing the doubled wire through the right action
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

private theorem chart_unit_reindex {X : Type} [DecidableEq X] (M : Matrix X X ℂ) :
    M.submatrix (Equiv.prodPUnit X) (Equiv.prodPUnit X) = M ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  change M i j = M i j * (1 : Matrix Unit Unit ℂ) () ()
  rw [Matrix.one_apply_eq, mul_one]

private theorem chart_reindex_intertwine {A B A' B' : Type}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (e : A' ≃ A) (f : B' ≃ B)
    {L : Matrix A A ℂ} {R : Matrix B B ℂ} {M : Matrix A B ℂ}
    (h : L * M = M * R) :
    L.submatrix e e * M.submatrix e f = M.submatrix e f * R.submatrix f f := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)
  {X : Type} [Fintype X] [DecidableEq X] {q : ℕ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable (V : F.Carrier X) (W : F.Carrier DW)

/-- The right action passes the partial trace even in the presence
of an extra carrier to the left of the doubled wire. -/
theorem chart_frameRight_ptr
    (hc : FrobCodeFamily.Carrier.Hom V ((V.tensor W).tensor W) (chartBesideCup X (cupDW (q := q))))
    (T : Matrix ((C.frameCode.H × X) × DW) ((C.frameCode.H × X) × DW) ℂ)
    (hT : ∀ z, let e := (Equiv.prodAssoc C.frameCode.H X DW).symm
      frameRight C (V.tensor W) z * T.submatrix e e = T.submatrix e e * frameRight C (V.tensor W) z)
    (z : C.frameCode.H → ℂ) :
    frameRight C V z * Codes.ptrR T = Codes.ptrR T * frameRight C V z := by
  let e := chartPairAssoc C.frameCode.H X DW
  let p := Equiv.prodPUnit (C.frameCode.H × X)
  let f := (Equiv.prodAssoc C.frameCode.H X DW).symm
  let Q := frameRight C ((V.tensor W).tensor W)
  have hm := kronOne_comm_frameRight_tensor C (V.tensor W) W (F' := T.submatrix f f) hT z
  have hq := chart_reindex_intertwine e e hm
  rw [show e = chartPairAssoc C.frameCode.H X DW from rfl, chartPairAssoc_kron T] at hq
  have hr := chart_reindex_intertwine e p (frameRight_hom C hc z)
  dsimp only [e,p] at hr
  rw [chartPairAssoc_cup, chart_unit_reindex] at hr
  have ht := congrArg Matrix.conjTranspose (frameRight_hom C hc (frameRightStar C z))
  rw [Matrix.conjTranspose_mul (Q (frameRightStar C z)),
    Matrix.conjTranspose_mul _ (frameRight C V (frameRightStar C z))] at ht
  dsimp only [Q] at ht
  rw [frameRight_conjTranspose, frameRight_conjTranspose] at ht
  have hl := chart_reindex_intertwine p e ht.symm
  dsimp only [e,p] at hl
  rw [← Matrix.conjTranspose_submatrix, chartPairAssoc_cup, chart_unit_reindex] at hl
  exact ptrR_comm_of_cup T (frameRight C V z) ((Q z).submatrix e e) hq hr hl.symm
end SymPlGH.Paper.Section15Steps

