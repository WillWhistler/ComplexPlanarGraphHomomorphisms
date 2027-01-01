module

public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Encoding.FinitePi

/-! Print the outputs of fixed programs in the finite table encoding. -/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Each cell is computed from the same input by its fixed program. -/
noncomputable def tableFixedPrograms {Input Output : Type} {n : ℕ}
    (inputEncoding : BitEncoding Input) (cell : BitEncoding Output)
    (programs : Fin n → Program Input Output inputEncoding cell) :
    Program Input (Fin n → Output) inputEncoding (finitePiBitEncoding fun _ => cell) := by
  let raw := listFixedPrograms inputEncoding cell (List.ofFn programs)
  let read (input : Input) (i : Fin n) := (programs i).run input
  have writes (input : Input) :
      (listBitEncoding cell).encode (raw.run input) =
        (finitePiBitEncoding fun _ : Fin n => cell).encode (read input) := by
    symm
    change (listBitEncoding bitstringEncoding).encode (List.ofFn (cell.encode ∘ read input)) = _
    rw [listFixedPrograms_run, List.map_ofFn]
    change _ = (listBitEncoding cell).encode (List.ofFn (read input))
    rw [← List.map_ofFn]
    exact (listBitEncoding_encode_map_of_encode_eq cell bitstringEncoding cell.encode
      (by intro value; rfl) (List.ofFn (read input)))
  exact ⟨read,
    PolynomialOutputSize.transport_encoding id read (fun _ => rfl) writes raw.outputSize,
    PolytimeComputable.transport_encoding id read (fun _ => rfl) writes raw.polytime⟩

/-- Entry `i` of the output table is the output of the `i`-th fixed program on the input. -/
@[simp] theorem tableFixedPrograms_run {Input Output : Type} {n : ℕ}
    (inputEncoding : BitEncoding Input) (cell : BitEncoding Output)
    (programs : Fin n → Program Input Output inputEncoding cell)
    (input : Input) (i : Fin n) :
    (tableFixedPrograms inputEncoding cell programs).run input i = (programs i).run input := rfl

end SymPlGH.Complexity.Structured
