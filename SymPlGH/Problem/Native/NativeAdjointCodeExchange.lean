module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Core.ProbeExchangeAdjointCopy
public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid

/-!
# Reverse the actual mixed code exchange

The adjoint paid placement keeps the two code charts and
their distinct original fine words. Its COPY laws are the
column projection laws of the original ordered probe.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.NativeProbeExchange

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I A B : Type} [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {emb : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  (X : NativeProbeExchange R emb u v J K)

/-- The atom passage already has the exact block resolution
that supplies both ordered generator COPY squares. -/
theorem block_projections : CheckerboardBlockProjections X.exchange := by
  apply checkerboardBlockProjections_of_copyNatural _ X.iso X.coiso X.copyLeft
  intro k
  ext i j
  simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply] using X.units.first i k j

/-- The marked adjoint is the genuine inverse exchange in the
reversed boundary order, with its original reflected payment. -/
def adjoint (control : CheckerboardEncoderControl R side colour emb) :
    NativeProbeExchange R emb v u K J := by
  let Y := secondProbeExchange X.exchange
  have other := reindexPassage_unitary (Equiv.prodComm A B) (Equiv.prodComm B A)
    X.exchange X.iso X.coiso
  have yIso : Yᴴ * Y = 1 := other.1
  have yCoiso : Y * Yᴴ = 1 := other.2
  have yUnit (j : B) : ∑ i, passageBlock Y j i = 1 := by
    ext w z
    simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply,Y,secondProbeExchange,
      Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk] using X.units.second j w z
  have natural := secondProbeExchange_adjoint_copyNatural Y yIso yCoiso X.copyRight yUnit
  change MatrixPassNatural (successiveCablePassage X.exchangeᴴ X.exchangeᴴ) X.exchangeᴴ
      (coordinateCopy (C := B))ᴴ at natural
  exact {
    exchange := X.exchangeᴴ
    iso := by simpa only [Matrix.conjTranspose_conjTranspose] using X.coiso
    coiso := by simpa only [Matrix.conjTranspose_conjTranspose] using X.iso
    copyLeft := natural
    copyRight := secondProbeExchange_adjoint_copyNatural X.exchange X.iso X.coiso X.copyLeft
      X.block_projections.rowSum
    units := X.units.adjoint (probeExchange_reflection X.exchange X.iso X.coiso X.copyLeft X.copyRight)
    placement := X.placement.adjoint control.mirror
    scale := control.conjugate X.scale
    scaleLive := (map_ne_zero control.conjugate).mpr X.scaleLive
    read := by
      rw [X.placement.table_map_adjoint control.mirror emb control.edge control.left control.right,
        X.read,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,control.compatible,Matrix.mul_assoc] }

/-- The adjoint of the native code exchange is the reversed exchange. -/
@[simp] theorem adjoint_exchange (control : CheckerboardEncoderControl R side colour emb) :
    (X.adjoint control).exchange = X.exchangeᴴ := rfl

end SymPlGH.TwoSorted.NativeProbeExchange
