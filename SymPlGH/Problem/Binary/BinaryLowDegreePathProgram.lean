module

public import SymPlGH.Problem.Binary.BinaryLowDegreeCycleProgram

/-!
# Paid endpoint-weighted two-colour path contraction

The two endpoint unary rows and ordered transfer list are physically
framed input. The matrix fold prices the variable-length part, while a
fixed four-term exact-field circuit contracts the endpoint colours.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- The physical word for two endpoint unary weights. -/
def binaryTransferVectorBits {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    BitEncoding (Fin 2 → P.K) :=
  homogeneousFinitePiEncoding P.bitEncoding 2

def binaryTransferContractTerm {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (i j : Fin 2) :
    Program
      (((Fin 2 → P.K) × Matrix (Fin 2) (Fin 2) P.K) ×
        (Fin 2 → P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding (binaryTransferVectorBits P)
          (binaryTransferMatrixBits P))
        (binaryTransferVectorBits P))
      P.bitEncoding := by
  let V := binaryTransferVectorBits P
  let M := binaryTransferMatrixBits P
  let VM := prodBitEncoding V M
  let Input := prodBitEncoding VM V
  let pair : Program _ _ Input VM := projectFirst VM V
  let firstVector : Program _ _ Input V :=
    (projectFirst V M).comp pair
  let matrix : Program _ _ Input M :=
    (projectSecond V M).comp pair
  let lastVector : Program _ _ Input V := projectSecond VM V
  let first : Program _ _ Input P.bitEncoding :=
    (finitePiGet (fun _ : Fin 2 => P.bitEncoding) i).comp firstVector
  let last : Program _ _ Input P.bitEncoding :=
    (finitePiGet (fun _ : Fin 2 => P.bitEncoding) j).comp lastVector
  let row : Program _ _ Input V :=
    (finitePiGet (fun _ : Fin 2 => V) i).comp matrix
  let cell : Program _ _ Input P.bitEncoding :=
    (finitePiGet (fun _ : Fin 2 => P.bitEncoding) j).comp row
  let firstProduct := P.multiplicationProgram.comp (first.fanout cell)
  exact P.multiplicationProgram.comp (firstProduct.fanout last)

@[simp] theorem binaryTransferContractTerm_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (i j : Fin 2) (first : Fin 2 → P.K)
    (M : Matrix (Fin 2) (Fin 2) P.K)
    (last : Fin 2 → P.K) :
    (binaryTransferContractTerm P i j).run ((first, M), last) =
      first i * M i j * last j := by
  rfl

/-- Four fixed exact-field terms contract both endpoint colours of one
already-computed two-colour transfer matrix. -/
def binaryTransferContractProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program
      (((Fin 2 → P.K) × Matrix (Fin 2) (Fin 2) P.K) ×
        (Fin 2 → P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding (binaryTransferVectorBits P)
          (binaryTransferMatrixBits P))
        (binaryTransferVectorBits P))
      P.bitEncoding := by
  let first := P.additionProgram.comp
    ((binaryTransferContractTerm P 0 0).fanout
      (binaryTransferContractTerm P 0 1))
  let second := P.additionProgram.comp
    ((binaryTransferContractTerm P 1 0).fanout
      (binaryTransferContractTerm P 1 1))
  exact P.additionProgram.comp (first.fanout second)

/-- Running `binaryTransferContractProgram` on `((first, M), last)` returns `∑ i : Fin 2, ∑ j : Fin
    2, first i * M i j * last j`. -/
@[simp] theorem binaryTransferContractProgram_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (first : Fin 2 → P.K)
    (M : Matrix (Fin 2) (Fin 2) P.K)
    (last : Fin 2 → P.K) :
    (binaryTransferContractProgram P).run ((first, M), last) =
      ∑ i : Fin 2, ∑ j : Fin 2, first i * M i j * last j := by
  change
    (first 0 * M 0 0 * last 0 +
      first 0 * M 0 1 * last 1) +
      (first 1 * M 1 0 * last 0 +
        first 1 * M 1 1 * last 1) = _
  simp only [Fin.sum_univ_two]

/-- A paid evaluator for an open ordered path with one unary weight at
each end. -/
def binaryTransferPathProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program
      (((Fin 2 → P.K) ×
        List (Matrix (Fin 2) (Fin 2) P.K)) ×
        (Fin 2 → P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding (binaryTransferVectorBits P)
          (listBitEncoding (binaryTransferMatrixBits P)))
        (binaryTransferVectorBits P))
      P.bitEncoding := by
  let V := binaryTransferVectorBits P
  let M := binaryTransferMatrixBits P
  let L := listBitEncoding M
  let VL := prodBitEncoding V L
  let Input := prodBitEncoding VL V
  let firstPair : Program _ _ Input VL := projectFirst VL V
  let first : Program _ _ Input V :=
    (projectFirst V L).comp firstPair
  let matrices : Program _ _ Input L :=
    (projectSecond V L).comp firstPair
  let last : Program _ _ Input V := projectSecond VL V
  let product : Program _ _ Input M :=
    (binaryTransferMatrixListProductProgram P).comp matrices
  let packed : Program _ _ Input
      (prodBitEncoding (prodBitEncoding V M) V) :=
    (first.fanout product).fanout last
  exact (binaryTransferContractProgram P).comp packed

/-- Running `binaryTransferPathProgram` on `((first, matrices), last)` returns `∑ i : Fin 2, ∑ j :
    Fin 2, first i * matrices.prod i j * last j`. -/
@[simp] theorem binaryTransferPathProgram_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (first : Fin 2 → P.K)
    (matrices : List (Matrix (Fin 2) (Fin 2) P.K))
    (last : Fin 2 → P.K) :
    (binaryTransferPathProgram P).run ((first, matrices), last) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        first i * matrices.prod i j * last j := by
  simp [binaryTransferPathProgram]

end SymPlGH.GHStatement
