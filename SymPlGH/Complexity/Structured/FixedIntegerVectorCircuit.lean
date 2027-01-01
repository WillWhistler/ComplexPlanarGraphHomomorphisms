module

public import SymPlGH.Complexity.Structured.FixedRationalCircuit
public import SymPlGH.Complexity.Structured.FramedListSelect
public import Mathlib.Tactic

/-! Fixed-width signed-integer coordinate circuits with literal framed
encodings and standard-TM2 composition. -/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The bit encoding of integer vectors of a fixed dimension. -/
abbrev integerVectorEncoding (dimension : ℕ) :=
  finitePiBitEncoding (fun _ : Fin dimension => intBitEncoding)

/-- The encoding of an integer vector of fixed dimension is the framed-list encoding of its list of
    coordinates. -/
theorem integerVector_encode_eq_list
    (dimension : ℕ) (vector : Fin dimension → ℤ) :
    (integerVectorEncoding dimension).encode vector =
      (listBitEncoding intBitEncoding).encode (List.ofFn vector) := by
  change
    (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun i => intBitEncoding.encode (vector i)) = _
  rw [show
      (List.ofFn fun i => intBitEncoding.encode (vector i)) =
      (List.ofFn vector).map intBitEncoding.encode by
        simp only [List.map_ofFn]
        rfl]
  exact listBitEncoding_encode_map_of_encode_eq
    intBitEncoding bitstringEncoding intBitEncoding.encode
    (by intro value; rfl) (List.ofFn vector)

/-- The polynomial-time program sending `vector` to `vector index`. -/
noncomputable def integerVectorGet
    (dimension : ℕ) (index : Fin dimension) :
    Program (Fin dimension → ℤ) ℤ
      (integerVectorEncoding dimension) intBitEncoding := by
  let E := listBitEncoding intBitEncoding
  let fixedIndex := constant E natBitEncoding index.val
  let raw :=
    (selectFramedListGetD intBitEncoding 0).comp
      (fixedIndex.fanout (Program.identity E))
  exact
    {
      run := fun vector => vector index
      outputSize :=
        PolynomialOutputSize.transport_encoding
          (List.ofFn :
            (Fin dimension → ℤ) → List ℤ)
          (fun vector => vector index)
          (by intro vector;
              exact (integerVector_encode_eq_list
                dimension vector).symm)
          (by intro vector; simp [raw, fixedIndex])
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          (List.ofFn :
            (Fin dimension → ℤ) → List ℤ)
          (fun vector => vector index)
          (by intro vector;
              exact (integerVector_encode_eq_list
                dimension vector).symm)
          (by intro vector; simp [raw, fixedIndex])
          raw.polytime
    }

/-- The program reads the coordinate at the fixed index. -/
@[simp] theorem integerVectorGet_run
    (dimension : ℕ) (index : Fin dimension)
    (vector : Fin dimension → ℤ) :
    (integerVectorGet dimension index).run vector =
      vector index := rfl

/-- The program printing the list of the values of a fixed list of integer programs. -/
noncomputable def listFixedIntegerPrograms
    {Input : Type} (inputEncoding : BitEncoding Input) :
    List (Program Input ℤ inputEncoding intBitEncoding) →
      Program Input (List ℤ) inputEncoding
        (listBitEncoding intBitEncoding)
  | [] => constant inputEncoding
      (listBitEncoding intBitEncoding) []
  | program :: programs =>
      (appendFramedList intBitEncoding).comp
        (((singletonFramedList intBitEncoding).comp
          program).fanout
            (listFixedIntegerPrograms inputEncoding programs))

/-- The program returns the list of outputs of the fixed integer programs. -/
@[simp] theorem listFixedIntegerPrograms_run
    {Input : Type} (inputEncoding : BitEncoding Input)
    (programs : List (Program Input ℤ
      inputEncoding intBitEncoding)) (input : Input) :
    (listFixedIntegerPrograms inputEncoding programs).run input =
      programs.map fun program => program.run input := by
  induction programs with
  | nil => rfl
  | cons program programs ih =>
      simp [listFixedIntegerPrograms, ih]

/-- The polynomial-time program sending `input` to the integer vector whose `index`-th coordinate
    is `(programs index).run input`. -/
noncomputable def vectorFixedIntegerPrograms
    {Input : Type} (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (programs : Fin dimension →
      Program Input ℤ inputEncoding intBitEncoding) :
    Program Input (Fin dimension → ℤ)
      inputEncoding (integerVectorEncoding dimension) := by
  let raw :=
    listFixedIntegerPrograms inputEncoding (List.ofFn programs)
  have houtput (input : Input) :
      (raw.run input) =
        List.ofFn (fun index => (programs index).run input) := by
    simp [raw, Function.comp_def]
  exact
    {
      run := fun input index => (programs index).run input
      outputSize :=
        PolynomialOutputSize.transport_encoding
          (id : Input → Input)
          (fun input index => (programs index).run input)
          (by intro input; rfl)
          (by intro input;
              rw [houtput]
              exact (integerVector_encode_eq_list
                dimension (fun index =>
                  (programs index).run input)).symm)
          raw.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          (id : Input → Input)
          (fun input index => (programs index).run input)
          (by intro input; rfl)
          (by intro input;
              rw [houtput]
              exact (integerVector_encode_eq_list
                dimension (fun index =>
                  (programs index).run input)).symm)
          raw.polytime
    }

/-- Coordinate `i` of the output vector is the output of the `i`-th integer program. -/
@[simp] theorem vectorFixedIntegerPrograms_run
    {Input : Type} (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (programs : Fin dimension →
      Program Input ℤ inputEncoding intBitEncoding)
    (input : Input) (index : Fin dimension) :
    (vectorFixedIntegerPrograms
      inputEncoding dimension programs).run input index =
        (programs index).run input := rfl

end SymPlGH.Complexity.Structured
