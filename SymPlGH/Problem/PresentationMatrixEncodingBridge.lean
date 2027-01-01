module

public import SymPlGH.Problem.PresentationPfaffianStateSize
public import SymPlGH.Problem.DeterminantMatrixEncoding
public import SymPlGH.Problem.PfaffianMatrixEncoding

/-!
# Exact equality of finite matrix and physical row words

The earlier determinant and Pfaffian output bounds use a fixed finite-π
matrix encoding, while the standard TM2 elimination machine uses nested
framed lists. These are the same Boolean word on a finite matrix: each
finite-π layer frames the exact element words in index order. This
identity lets original-minor bounds apply to the physical evaluator
input without an additional representation-growth estimate.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement

/-- A finite function's framed table word is literally the framed word
of its ordered row list. -/
theorem finitePiBitEncoding_encode_eq_listOfFn
    {α : Type} {n : ℕ}
    (encoding : BitEncoding α)
    (values : Fin n → α) :
    (finitePiBitEncoding
      (fun _ : Fin n => encoding)).encode values =
      (listBitEncoding encoding).encode
        (List.ofFn values) := by
  change (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun i : Fin n =>
        encoding.encode (values i)) = _
  simpa only [List.map_ofFn, Function.comp_def] using
    (listBitEncoding_encode_map_of_encode_eq
      encoding bitstringEncoding encoding.encode
      (fun _ => rfl) (List.ofFn values))

/-- The determinant matrix encoder and the physical TM2 nested-list
encoder agree bit for bit on every finite matrix. -/
theorem presentationDeterminantMatrixEncoding_encode_eq_rows
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) P.K) :
    (presentationDeterminantMatrixEncoding P n).encode matrix =
      (presentationNumericMatrixEncoding P).encode
        (presentationMatrixRows matrix) := by
  change (finitePiBitEncoding
      (fun _ : Fin n =>
        finitePiBitEncoding
          (fun _ : Fin n => P.bitEncoding))).encode
        matrix =
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).encode
        (List.ofFn fun row : Fin n =>
          List.ofFn fun column : Fin n =>
            matrix row column)
  let inner := finitePiBitEncoding
    (fun _ : Fin n => P.bitEncoding)
  have houter := finitePiBitEncoding_encode_eq_listOfFn
    inner (fun row : Fin n => matrix row)
  have hinner := listBitEncoding_encode_map_of_encode_eq
    inner (listBitEncoding P.bitEncoding)
    (fun row : Fin n → P.K => List.ofFn row)
    (fun row =>
      (finitePiBitEncoding_encode_eq_listOfFn
        P.bitEncoding row).symm)
    (List.ofFn fun row : Fin n => matrix row)
  calc
    _ = (listBitEncoding inner).encode
        (List.ofFn fun row : Fin n => matrix row) :=
      houter
    _ = (listBitEncoding
          (listBitEncoding P.bitEncoding)).encode
          ((List.ofFn fun row : Fin n => matrix row).map
            fun row => List.ofFn row) := hinner.symm
    _ = _ := by
      simp only [List.map_ofFn, Function.comp_def]

/-- The determinant matrix encoding has the size of the row encoding. -/
theorem presentationDeterminantMatrixEncoding_size_eq_rows
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) P.K) :
    (presentationDeterminantMatrixEncoding P n).size matrix =
      (presentationNumericMatrixEncoding P).size
        (presentationMatrixRows matrix) := by
  exact congrArg List.length
    (presentationDeterminantMatrixEncoding_encode_eq_rows
      P matrix)

end SymPlGH.Problem
